// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
// Imports: public import Init.Simproc public import Lean.Meta.Tactic.Simp.Simproc import Lean.Meta.CtorRecognizer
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* lean_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqFalse_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_constructorApp_x27_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_addSimprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinSimproc(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
static const lean_ctor_object l_reduceIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_reduceIte___closed__0 = (const lean_object*)&l_reduceIte___closed__0_value;
static const lean_string_object l_reduceIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_reduceIte___closed__1 = (const lean_object*)&l_reduceIte___closed__1_value;
static const lean_ctor_object l_reduceIte___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceIte___closed__1_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_reduceIte___closed__2 = (const lean_object*)&l_reduceIte___closed__2_value;
static const lean_string_object l_reduceIte___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "ite_eq_right_of_eq_false"};
static const lean_object* l_reduceIte___closed__3 = (const lean_object*)&l_reduceIte___closed__3_value;
static const lean_ctor_object l_reduceIte___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceIte___closed__3_value),LEAN_SCALAR_PTR_LITERAL(85, 26, 223, 35, 242, 130, 83, 13)}};
static const lean_object* l_reduceIte___closed__4 = (const lean_object*)&l_reduceIte___closed__4_value;
static const lean_string_object l_reduceIte___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ite_eq_left_of_eq_true"};
static const lean_object* l_reduceIte___closed__5 = (const lean_object*)&l_reduceIte___closed__5_value;
static const lean_ctor_object l_reduceIte___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceIte___closed__5_value),LEAN_SCALAR_PTR_LITERAL(73, 84, 15, 184, 226, 12, 142, 9)}};
static const lean_object* l_reduceIte___closed__6 = (const lean_object*)&l_reduceIte___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_reduceIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceIte"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value),LEAN_SCALAR_PTR_LITERAL(1, 182, 106, 10, 77, 189, 166, 185)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_reduceIte___closed__2_value),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_26_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_26____boxed(lean_object*);
static const lean_string_object l_reduceDIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_reduceDIte___closed__0 = (const lean_object*)&l_reduceDIte___closed__0_value;
static const lean_ctor_object l_reduceDIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceDIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_reduceDIte___closed__1 = (const lean_object*)&l_reduceDIte___closed__1_value;
static const lean_string_object l_reduceDIte___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "of_eq_false"};
static const lean_object* l_reduceDIte___closed__2 = (const lean_object*)&l_reduceDIte___closed__2_value;
static const lean_ctor_object l_reduceDIte___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceDIte___closed__2_value),LEAN_SCALAR_PTR_LITERAL(182, 110, 142, 77, 120, 210, 227, 9)}};
static const lean_object* l_reduceDIte___closed__3 = (const lean_object*)&l_reduceDIte___closed__3_value;
static lean_once_cell_t l_reduceDIte___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_reduceDIte___closed__4;
static const lean_string_object l_reduceDIte___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "dite_eq_right_of_eq_false"};
static const lean_object* l_reduceDIte___closed__5 = (const lean_object*)&l_reduceDIte___closed__5_value;
static const lean_ctor_object l_reduceDIte___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceDIte___closed__5_value),LEAN_SCALAR_PTR_LITERAL(181, 72, 248, 145, 136, 9, 228, 221)}};
static const lean_object* l_reduceDIte___closed__6 = (const lean_object*)&l_reduceDIte___closed__6_value;
static const lean_string_object l_reduceDIte___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "of_eq_true"};
static const lean_object* l_reduceDIte___closed__7 = (const lean_object*)&l_reduceDIte___closed__7_value;
static const lean_ctor_object l_reduceDIte___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceDIte___closed__7_value),LEAN_SCALAR_PTR_LITERAL(180, 216, 190, 52, 49, 30, 207, 178)}};
static const lean_object* l_reduceDIte___closed__8 = (const lean_object*)&l_reduceDIte___closed__8_value;
static lean_once_cell_t l_reduceDIte___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_reduceDIte___closed__9;
static const lean_string_object l_reduceDIte___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "dite_eq_left_of_eq_true"};
static const lean_object* l_reduceDIte___closed__10 = (const lean_object*)&l_reduceDIte___closed__10_value;
static const lean_ctor_object l_reduceDIte___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceDIte___closed__10_value),LEAN_SCALAR_PTR_LITERAL(36, 253, 19, 136, 170, 78, 36, 13)}};
static const lean_object* l_reduceDIte___closed__11 = (const lean_object*)&l_reduceDIte___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_reduceDIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceDIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reduceDIte"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value),LEAN_SCALAR_PTR_LITERAL(30, 101, 22, 109, 248, 175, 82, 75)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_reduceDIte___closed__1_value),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_26_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_26____boxed(lean_object*);
static const lean_ctor_object l_dreduceIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_dreduceIte___closed__0 = (const lean_object*)&l_dreduceIte___closed__0_value;
static const lean_string_object l_dreduceIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_dreduceIte___closed__1 = (const lean_object*)&l_dreduceIte___closed__1_value;
static const lean_ctor_object l_dreduceIte___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_dreduceIte___closed__1_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l_dreduceIte___closed__2 = (const lean_object*)&l_dreduceIte___closed__2_value;
static const lean_string_object l_dreduceIte___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_dreduceIte___closed__3 = (const lean_object*)&l_dreduceIte___closed__3_value;
static const lean_string_object l_dreduceIte___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_dreduceIte___closed__4 = (const lean_object*)&l_dreduceIte___closed__4_value;
static const lean_ctor_object l_dreduceIte___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_dreduceIte___closed__3_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_dreduceIte___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_dreduceIte___closed__5_value_aux_0),((lean_object*)&l_dreduceIte___closed__4_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_dreduceIte___closed__5 = (const lean_object*)&l_dreduceIte___closed__5_value;
static const lean_string_object l_dreduceIte___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_dreduceIte___closed__6 = (const lean_object*)&l_dreduceIte___closed__6_value;
static const lean_ctor_object l_dreduceIte___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_dreduceIte___closed__3_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_dreduceIte___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_dreduceIte___closed__7_value_aux_0),((lean_object*)&l_dreduceIte___closed__6_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_dreduceIte___closed__7 = (const lean_object*)&l_dreduceIte___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_dreduceIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dreduceIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "dreduceIte"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22__value),LEAN_SCALAR_PTR_LITERAL(20, 216, 99, 140, 103, 209, 78, 255)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_26_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_26____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_dreduceDIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dreduceDIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "dreduceDIte"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22__value),LEAN_SCALAR_PTR_LITERAL(222, 220, 170, 50, 32, 2, 19, 55)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_26_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_26____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceCtorEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceCtorEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_reduceCtorEq___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_reduceCtorEq___lam__2___closed__0 = (const lean_object*)&l_reduceCtorEq___lam__2___closed__0_value;
static const lean_ctor_object l_reduceCtorEq___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceCtorEq___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_reduceCtorEq___lam__2___closed__1 = (const lean_object*)&l_reduceCtorEq___lam__2___closed__1_value;
static lean_once_cell_t l_reduceCtorEq___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_reduceCtorEq___lam__2___closed__2;
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq___lam__2(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceCtorEq___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00reduceCtorEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00reduceCtorEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_reduceCtorEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_reduceCtorEq___closed__0 = (const lean_object*)&l_reduceCtorEq___closed__0_value;
static const lean_ctor_object l_reduceCtorEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceCtorEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_reduceCtorEq___closed__1 = (const lean_object*)&l_reduceCtorEq___closed__1_value;
static const lean_string_object l_reduceCtorEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l_reduceCtorEq___closed__2 = (const lean_object*)&l_reduceCtorEq___closed__2_value;
static const lean_ctor_object l_reduceCtorEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_reduceCtorEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l_reduceCtorEq___closed__3 = (const lean_object*)&l_reduceCtorEq___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_reduceCtorEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceCtorEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value),LEAN_SCALAR_PTR_LITERAL(241, 230, 128, 19, 70, 224, 61, 3)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_reduceCtorEq___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_27____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_reduceIte(lean_object* v_e_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v___y_24_; uint8_t v___y_25_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_12_, v_a_17_);
v___y_24_ = _res.v0;
v___y_25_ = _res.v1;
}
if (v___y_25_ == 0)
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = l_Lean_Expr_cleanupAnnotations(v___y_24_);
lean_dec(v___y_24_);
v___x_27_ = l_Lean_Expr_isApp(v___x_26_);
if (v___x_27_ == 0)
{
lean_dec_ref(v___x_26_);
goto v___jp_21_;
}
else
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = l_Lean_Expr_appFnCleanup___redArg(v___x_26_);
v___x_29_ = l_Lean_Expr_isApp(v___x_28_);
if (v___x_29_ == 0)
{
lean_dec_ref(v___x_28_);
lean_dec_ref(v___x_26_);
goto v___jp_21_;
}
else
{
lean_object* v___x_30_; uint8_t v___x_31_; 
v___x_30_ = l_Lean_Expr_appFnCleanup___redArg(v___x_28_);
v___x_31_ = l_Lean_Expr_isApp(v___x_30_);
if (v___x_31_ == 0)
{
lean_dec_ref(v___x_30_);
lean_dec_ref(v___x_28_);
lean_dec_ref(v___x_26_);
goto v___jp_21_;
}
else
{
lean_object* v___x_32_; uint8_t v___x_33_; 
v___x_32_ = l_Lean_Expr_appFnCleanup___redArg(v___x_30_);
v___x_33_ = l_Lean_Expr_isApp(v___x_32_);
if (v___x_33_ == 0)
{
lean_dec_ref(v___x_32_);
lean_dec_ref(v___x_30_);
lean_dec_ref(v___x_28_);
lean_dec_ref(v___x_26_);
goto v___jp_21_;
}
else
{
lean_object* v___x_34_; uint8_t v___x_35_; 
v___x_34_ = l_Lean_Expr_appFnCleanup___redArg(v___x_32_);
v___x_35_ = l_Lean_Expr_isApp(v___x_34_);
if (v___x_35_ == 0)
{
lean_dec_ref(v___x_34_);
lean_dec_ref(v___x_32_);
lean_dec_ref(v___x_30_);
lean_dec_ref(v___x_28_);
lean_dec_ref(v___x_26_);
goto v___jp_21_;
}
else
{
lean_object* v___x_36_; lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_36_ = l_Lean_Expr_appFnCleanup___redArg(v___x_34_);
v___x_37_ = ((lean_object*)(l_reduceIte___closed__2));
v___x_38_ = l_Lean_Expr_isConstOf(v___x_36_, v___x_37_);
if (v___x_38_ == 0)
{
lean_dec_ref(v___x_36_);
lean_dec_ref(v___x_34_);
lean_dec_ref(v___x_32_);
lean_dec_ref(v___x_30_);
lean_dec_ref(v___x_28_);
lean_dec_ref(v___x_26_);
goto v___jp_21_;
}
else
{
lean_object* v_arg_39_; lean_object* v_arg_40_; lean_object* v_arg_41_; lean_object* v_arg_42_; lean_object* v_arg_43_; lean_object* v___x_44_; 
v_arg_39_ = lean_ctor_get(v___x_26_, 1);
lean_inc_ref(v_arg_39_);
lean_dec_ref(v___x_26_);
v_arg_40_ = lean_ctor_get(v___x_28_, 1);
lean_inc_ref(v_arg_40_);
lean_dec_ref(v___x_28_);
v_arg_41_ = lean_ctor_get(v___x_30_, 1);
lean_inc_ref(v_arg_41_);
lean_dec_ref(v___x_30_);
v_arg_42_ = lean_ctor_get(v___x_32_, 1);
lean_inc_ref_n(v_arg_42_, 2);
lean_dec_ref(v___x_32_);
v_arg_43_ = lean_ctor_get(v___x_34_, 1);
lean_inc_ref(v_arg_43_);
lean_dec_ref(v___x_34_);
v___x_44_ = lean_simp(v_arg_42_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
if (lean_ptr_tag(v___x_44_) == 0)
{
lean_object* v_a_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_82_; 
v_a_45_ = lean_ctor_get(v___x_44_, 0);
v_isSharedCheck_82_ = !lean_is_exclusive(v___x_44_);
if (v_isSharedCheck_82_ == 0)
{
v___x_47_ = v___x_44_;
v_isShared_48_ = v_isSharedCheck_82_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_a_45_);
lean_dec(v___x_44_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_82_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v_expr_49_; uint8_t v___x_50_; 
v_expr_49_ = lean_ctor_get(v_a_45_, 0);
v___x_50_ = l_Lean_Expr_isTrue(v_expr_49_);
if (v___x_50_ == 0)
{
uint8_t v___x_51_; 
v___x_51_ = l_Lean_Expr_isFalse(v_expr_49_);
if (v___x_51_ == 0)
{
lean_object* v___x_52_; uint8_t v_tag_53_; 
lean_del_object(v___x_47_);
lean_dec(v_a_45_);
lean_dec_ref(v_arg_43_);
lean_dec_ref(v_arg_42_);
lean_dec_ref(v_arg_41_);
lean_dec_ref(v_arg_40_);
lean_dec_ref(v_arg_39_);
lean_dec_ref(v___x_36_);
v___x_52_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_53_ = 0;
struct lean_results_1 _res = {v___x_52_, v_tag_53_};
return _res;
}
else
{
lean_object* v___y_54_; uint8_t v___y_55_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_45_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
v___y_54_ = _res.v0;
v___y_55_ = _res.v1;
}
if (v___y_55_ == 0)
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_62_; 
v___x_56_ = ((lean_object*)(l_reduceIte___closed__4));
v___x_57_ = l_Lean_Expr_constLevels_x21(v___x_36_);
lean_dec_ref(v___x_36_);
v___x_58_ = l_Lean_mkConst(v___x_56_, v___x_57_);
lean_inc_ref(v_arg_39_);
v___x_59_ = l_Lean_mkApp5(v___x_58_, v_arg_43_, v_arg_42_, v_arg_41_, v_arg_40_, v_arg_39_);
v___x_60_ = l_Lean_Expr_app___override(v___x_59_, v___y_54_);
if (v_isShared_48_ == 0)
{
lean_ctor_set_tag(v___x_47_, 1);
lean_ctor_set(v___x_47_, 0, v___x_60_);
v___x_62_ = v___x_47_;
goto v_reusejp_61_;
}
else
{
lean_object* v_reuseFailAlloc_66_; 
v_reuseFailAlloc_66_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_66_, 0, v___x_60_);
v___x_62_ = v_reuseFailAlloc_66_;
goto v_reusejp_61_;
}
v_reusejp_61_:
{
lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v_tag_65_; 
v___x_63_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_63_, 0, v_arg_39_);
lean_ctor_set(v___x_63_, 1, v___x_62_);
lean_ctor_set_uint8(v___x_63_, sizeof(void*)*2, v___x_38_);
v___x_64_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
v_tag_65_ = 0;
struct lean_results_1 _res = {v___x_64_, v_tag_65_};
return _res;
}
}
else
{
uint8_t v_tag_67_; 
lean_del_object(v___x_47_);
lean_dec_ref(v_arg_43_);
lean_dec_ref(v_arg_42_);
lean_dec_ref(v_arg_41_);
lean_dec_ref(v_arg_40_);
lean_dec_ref(v_arg_39_);
lean_dec_ref(v___x_36_);
v_tag_67_ = 1;
struct lean_results_1 _res = {v___y_54_, v_tag_67_};
return _res;
}
}
}
else
{
lean_object* v___y_68_; uint8_t v___y_69_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_45_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
if (v___y_69_ == 0)
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_76_; 
v___x_70_ = ((lean_object*)(l_reduceIte___closed__6));
v___x_71_ = l_Lean_Expr_constLevels_x21(v___x_36_);
lean_dec_ref(v___x_36_);
v___x_72_ = l_Lean_mkConst(v___x_70_, v___x_71_);
lean_inc_ref(v_arg_40_);
v___x_73_ = l_Lean_mkApp5(v___x_72_, v_arg_43_, v_arg_42_, v_arg_41_, v_arg_40_, v_arg_39_);
v___x_74_ = l_Lean_Expr_app___override(v___x_73_, v___y_68_);
if (v_isShared_48_ == 0)
{
lean_ctor_set_tag(v___x_47_, 1);
lean_ctor_set(v___x_47_, 0, v___x_74_);
v___x_76_ = v___x_47_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_74_);
v___x_76_ = v_reuseFailAlloc_80_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
v___x_77_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_77_, 0, v_arg_40_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
lean_ctor_set_uint8(v___x_77_, sizeof(void*)*2, v___x_38_);
v___x_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
else
{
uint8_t v_tag_81_; 
lean_del_object(v___x_47_);
lean_dec_ref(v_arg_43_);
lean_dec_ref(v_arg_42_);
lean_dec_ref(v_arg_41_);
lean_dec_ref(v_arg_40_);
lean_dec_ref(v_arg_39_);
lean_dec_ref(v___x_36_);
v_tag_81_ = 1;
struct lean_results_1 _res = {v___y_68_, v_tag_81_};
return _res;
}
}
}
}
else
{
lean_object* v_a_83_; uint8_t v_tag_84_; 
lean_dec_ref(v_arg_43_);
lean_dec_ref(v_arg_42_);
lean_dec_ref(v_arg_41_);
lean_dec_ref(v_arg_40_);
lean_dec_ref(v_arg_39_);
lean_dec_ref(v___x_36_);
v_a_83_ = lean_ctor_get(v___x_44_, 0);
lean_inc(v_a_83_);
lean_dec_ref_known(v___x_44_, 1);
v_tag_84_ = 1;
struct lean_results_1 _res = {v_a_83_, v_tag_84_};
return _res;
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
uint8_t v_tag_85_; 
v_tag_85_ = 1;
struct lean_results_1 _res = {v___y_24_, v_tag_85_};
return _res;
}
v___jp_21_:
{
lean_object* v___x_22_; uint8_t v_tag_23_; 
v___x_22_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_23_ = 0;
struct lean_results_1 _res = {v___x_22_, v_tag_23_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_reduceIte___boxed(lean_object* v_e_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l_reduceIte(v_e_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
lean_dec(v_a_87_);
return v_res_95_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_113_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_));
v___x_114_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_));
v___x_115_ = lean_alloc_closure((void*)(l_reduceIte___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_113_, v___x_114_, v___x_115_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22____boxed(lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_();
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
return v_res_119_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_(void){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = lean_alloc_closure((void*)(l_reduceIte___boxed), 9, 0);
v___x_121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
return v___x_121_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_123_; uint8_t v___x_124_; lean_object* v___x_125_; 
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_));
v___x_124_ = 0;
v___x_125_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_123_, v___x_124_, v___x_125_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24____boxed(lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_();
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
return v_res_129_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_26_(){
_start:
{
lean_object* v___x_131_; uint8_t v___x_132_; lean_object* v___x_133_; 
v___x_131_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_));
v___x_132_ = 0;
v___x_133_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_131_, v___x_132_, v___x_133_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_26____boxed(lean_object* v_a_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_26_();
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
return v_res_137_;
}
}
static lean_object* _init_l_reduceDIte___closed__4(void){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_144_ = lean_box(0);
v___x_145_ = ((lean_object*)(l_reduceDIte___closed__3));
v___x_146_ = l_Lean_mkConst(v___x_145_, v___x_144_);
return v___x_146_;
}
}
static lean_object* _init_l_reduceDIte___closed__9(void){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_153_ = lean_box(0);
v___x_154_ = ((lean_object*)(l_reduceDIte___closed__8));
v___x_155_ = l_Lean_mkConst(v___x_154_, v___x_153_);
return v___x_155_;
}
}
LEAN_EXPORT struct lean_results_1 l_reduceDIte(lean_object* v_e_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v___y_171_; uint8_t v___y_172_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_159_, v_a_164_);
v___y_171_ = _res.v0;
v___y_172_ = _res.v1;
}
if (v___y_172_ == 0)
{
lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_173_ = l_Lean_Expr_cleanupAnnotations(v___y_171_);
lean_dec(v___y_171_);
v___x_174_ = l_Lean_Expr_isApp(v___x_173_);
if (v___x_174_ == 0)
{
lean_dec_ref(v___x_173_);
goto v___jp_168_;
}
else
{
lean_object* v___x_175_; uint8_t v___x_176_; 
v___x_175_ = l_Lean_Expr_appFnCleanup___redArg(v___x_173_);
v___x_176_ = l_Lean_Expr_isApp(v___x_175_);
if (v___x_176_ == 0)
{
lean_dec_ref(v___x_175_);
lean_dec_ref(v___x_173_);
goto v___jp_168_;
}
else
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = l_Lean_Expr_appFnCleanup___redArg(v___x_175_);
v___x_178_ = l_Lean_Expr_isApp(v___x_177_);
if (v___x_178_ == 0)
{
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v___x_173_);
goto v___jp_168_;
}
else
{
lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_179_ = l_Lean_Expr_appFnCleanup___redArg(v___x_177_);
v___x_180_ = l_Lean_Expr_isApp(v___x_179_);
if (v___x_180_ == 0)
{
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v___x_173_);
goto v___jp_168_;
}
else
{
lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_181_ = l_Lean_Expr_appFnCleanup___redArg(v___x_179_);
v___x_182_ = l_Lean_Expr_isApp(v___x_181_);
if (v___x_182_ == 0)
{
lean_dec_ref(v___x_181_);
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v___x_173_);
goto v___jp_168_;
}
else
{
lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_183_ = l_Lean_Expr_appFnCleanup___redArg(v___x_181_);
v___x_184_ = ((lean_object*)(l_reduceDIte___closed__1));
v___x_185_ = l_Lean_Expr_isConstOf(v___x_183_, v___x_184_);
if (v___x_185_ == 0)
{
lean_dec_ref(v___x_183_);
lean_dec_ref(v___x_181_);
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v___x_173_);
goto v___jp_168_;
}
else
{
lean_object* v_arg_186_; lean_object* v_arg_187_; lean_object* v_arg_188_; lean_object* v_arg_189_; lean_object* v_arg_190_; lean_object* v___x_191_; 
v_arg_186_ = lean_ctor_get(v___x_173_, 1);
lean_inc_ref(v_arg_186_);
lean_dec_ref(v___x_173_);
v_arg_187_ = lean_ctor_get(v___x_175_, 1);
lean_inc_ref(v_arg_187_);
lean_dec_ref(v___x_175_);
v_arg_188_ = lean_ctor_get(v___x_177_, 1);
lean_inc_ref(v_arg_188_);
lean_dec_ref(v___x_177_);
v_arg_189_ = lean_ctor_get(v___x_179_, 1);
lean_inc_ref_n(v_arg_189_, 2);
lean_dec_ref(v___x_179_);
v_arg_190_ = lean_ctor_get(v___x_181_, 1);
lean_inc_ref(v_arg_190_);
lean_dec_ref(v___x_181_);
v___x_191_ = lean_simp(v_arg_189_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
if (lean_ptr_tag(v___x_191_) == 0)
{
lean_object* v_a_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_237_; 
v_a_192_ = lean_ctor_get(v___x_191_, 0);
v_isSharedCheck_237_ = !lean_is_exclusive(v___x_191_);
if (v_isSharedCheck_237_ == 0)
{
v___x_194_ = v___x_191_;
v_isShared_195_ = v_isSharedCheck_237_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_a_192_);
lean_dec(v___x_191_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_237_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v_expr_196_; uint8_t v___x_197_; 
v_expr_196_ = lean_ctor_get(v_a_192_, 0);
v___x_197_ = l_Lean_Expr_isTrue(v_expr_196_);
if (v___x_197_ == 0)
{
uint8_t v___x_198_; 
v___x_198_ = l_Lean_Expr_isFalse(v_expr_196_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; uint8_t v_tag_200_; 
lean_del_object(v___x_194_);
lean_dec(v_a_192_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_arg_187_);
lean_dec_ref(v_arg_186_);
lean_dec_ref(v___x_183_);
v___x_199_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_200_ = 0;
struct lean_results_1 _res = {v___x_199_, v_tag_200_};
return _res;
}
else
{
lean_object* v___y_201_; uint8_t v___y_202_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_192_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
if (v___y_202_ == 0)
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_203_ = lean_obj_once(&l_reduceDIte___closed__4, &l_reduceDIte___closed__4_once, _init_l_reduceDIte___closed__4);
lean_inc(v___y_201_);
lean_inc_ref(v_arg_189_);
v___x_204_ = l_Lean_mkAppB(v___x_203_, v_arg_189_, v___y_201_);
lean_inc_ref(v_arg_186_);
v___x_205_ = l_Lean_Expr_app___override(v_arg_186_, v___x_204_);
v___x_206_ = l_Lean_Expr_headBeta(v___x_205_);
lean_dec_ref(v___x_205_);
v___x_207_ = ((lean_object*)(l_reduceDIte___closed__6));
v___x_208_ = l_Lean_Expr_constLevels_x21(v___x_183_);
lean_dec_ref(v___x_183_);
v___x_209_ = l_Lean_mkConst(v___x_207_, v___x_208_);
v___x_210_ = l_Lean_mkApp5(v___x_209_, v_arg_190_, v_arg_189_, v_arg_188_, v_arg_187_, v_arg_186_);
v___x_211_ = l_Lean_Expr_app___override(v___x_210_, v___y_201_);
if (v_isShared_195_ == 0)
{
lean_ctor_set_tag(v___x_194_, 1);
lean_ctor_set(v___x_194_, 0, v___x_211_);
v___x_213_ = v___x_194_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_211_);
v___x_213_ = v_reuseFailAlloc_217_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v_tag_216_; 
v___x_214_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_214_, 0, v___x_206_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
lean_ctor_set_uint8(v___x_214_, sizeof(void*)*2, v___x_185_);
v___x_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
v_tag_216_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_216_};
return _res;
}
}
else
{
uint8_t v_tag_218_; 
lean_del_object(v___x_194_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_arg_187_);
lean_dec_ref(v_arg_186_);
lean_dec_ref(v___x_183_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_201_, v_tag_218_};
return _res;
}
}
}
else
{
lean_object* v___y_219_; uint8_t v___y_220_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_192_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
v___y_219_ = _res.v0;
v___y_220_ = _res.v1;
}
if (v___y_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_231_; 
v___x_221_ = lean_obj_once(&l_reduceDIte___closed__9, &l_reduceDIte___closed__9_once, _init_l_reduceDIte___closed__9);
lean_inc(v___y_219_);
lean_inc_ref(v_arg_189_);
v___x_222_ = l_Lean_mkAppB(v___x_221_, v_arg_189_, v___y_219_);
lean_inc_ref(v_arg_187_);
v___x_223_ = l_Lean_Expr_app___override(v_arg_187_, v___x_222_);
v___x_224_ = l_Lean_Expr_headBeta(v___x_223_);
lean_dec_ref(v___x_223_);
v___x_225_ = ((lean_object*)(l_reduceDIte___closed__11));
v___x_226_ = l_Lean_Expr_constLevels_x21(v___x_183_);
lean_dec_ref(v___x_183_);
v___x_227_ = l_Lean_mkConst(v___x_225_, v___x_226_);
v___x_228_ = l_Lean_mkApp5(v___x_227_, v_arg_190_, v_arg_189_, v_arg_188_, v_arg_187_, v_arg_186_);
v___x_229_ = l_Lean_Expr_app___override(v___x_228_, v___y_219_);
if (v_isShared_195_ == 0)
{
lean_ctor_set_tag(v___x_194_, 1);
lean_ctor_set(v___x_194_, 0, v___x_229_);
v___x_231_ = v___x_194_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_229_);
v___x_231_ = v_reuseFailAlloc_235_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v_tag_234_; 
v___x_232_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_232_, 0, v___x_224_);
lean_ctor_set(v___x_232_, 1, v___x_231_);
lean_ctor_set_uint8(v___x_232_, sizeof(void*)*2, v___x_185_);
v___x_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
else
{
uint8_t v_tag_236_; 
lean_del_object(v___x_194_);
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_arg_187_);
lean_dec_ref(v_arg_186_);
lean_dec_ref(v___x_183_);
v_tag_236_ = 1;
struct lean_results_1 _res = {v___y_219_, v_tag_236_};
return _res;
}
}
}
}
else
{
lean_object* v_a_238_; uint8_t v_tag_239_; 
lean_dec_ref(v_arg_190_);
lean_dec_ref(v_arg_189_);
lean_dec_ref(v_arg_188_);
lean_dec_ref(v_arg_187_);
lean_dec_ref(v_arg_186_);
lean_dec_ref(v___x_183_);
v_a_238_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_a_238_);
lean_dec_ref_known(v___x_191_, 1);
v_tag_239_ = 1;
struct lean_results_1 _res = {v_a_238_, v_tag_239_};
return _res;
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
uint8_t v_tag_240_; 
v_tag_240_ = 1;
struct lean_results_1 _res = {v___y_171_, v_tag_240_};
return _res;
}
v___jp_168_:
{
lean_object* v___x_169_; uint8_t v_tag_170_; 
v___x_169_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_169_, v_tag_170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_reduceDIte___boxed(lean_object* v_e_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l_reduceDIte(v_e_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
lean_dec(v_a_248_);
lean_dec_ref(v_a_247_);
lean_dec(v_a_246_);
lean_dec_ref(v_a_245_);
lean_dec(v_a_244_);
lean_dec_ref(v_a_243_);
lean_dec(v_a_242_);
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_268_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_));
v___x_269_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_));
v___x_270_ = lean_alloc_closure((void*)(l_reduceDIte___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_268_, v___x_269_, v___x_270_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22____boxed(lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_();
v_res_274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_274_, 0, _res.v0);
}
return v_res_274_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_275_ = lean_alloc_closure((void*)(l_reduceDIte___boxed), 9, 0);
v___x_276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_276_, 0, v___x_275_);
return v___x_276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_278_; uint8_t v___x_279_; lean_object* v___x_280_; 
v___x_278_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_));
v___x_279_ = 0;
v___x_280_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_278_, v___x_279_, v___x_280_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24____boxed(lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_();
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_26_(){
_start:
{
lean_object* v___x_286_; uint8_t v___x_287_; lean_object* v___x_288_; 
v___x_286_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_));
v___x_287_ = 0;
v___x_288_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_286_, v___x_287_, v___x_288_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_26____boxed(lean_object* v_a_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_26_();
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_dreduceIte(lean_object* v_e_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
uint8_t v_inDSimp_319_; 
v_inDSimp_319_ = lean_ctor_get_uint8(v_a_309_, sizeof(void*)*10 + 9);
if (v_inDSimp_319_ == 0)
{
lean_object* v___x_320_; uint8_t v_tag_321_; 
lean_dec_ref(v_e_307_);
v___x_320_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_321_ = 0;
struct lean_results_1 _res = {v___x_320_, v_tag_321_};
return _res;
}
else
{
lean_object* v___y_322_; uint8_t v___y_323_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_307_, v_a_312_);
v___y_322_ = _res.v0;
v___y_323_ = _res.v1;
}
if (v___y_323_ == 0)
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = l_Lean_Expr_cleanupAnnotations(v___y_322_);
lean_dec(v___y_322_);
v___x_325_ = l_Lean_Expr_isApp(v___x_324_);
if (v___x_325_ == 0)
{
lean_dec_ref(v___x_324_);
goto v___jp_316_;
}
else
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = l_Lean_Expr_appFnCleanup___redArg(v___x_324_);
v___x_327_ = l_Lean_Expr_isApp(v___x_326_);
if (v___x_327_ == 0)
{
lean_dec_ref(v___x_326_);
lean_dec_ref(v___x_324_);
goto v___jp_316_;
}
else
{
lean_object* v___x_328_; uint8_t v___x_329_; 
v___x_328_ = l_Lean_Expr_appFnCleanup___redArg(v___x_326_);
v___x_329_ = l_Lean_Expr_isApp(v___x_328_);
if (v___x_329_ == 0)
{
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_326_);
lean_dec_ref(v___x_324_);
goto v___jp_316_;
}
else
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = l_Lean_Expr_appFnCleanup___redArg(v___x_328_);
v___x_331_ = l_Lean_Expr_isApp(v___x_330_);
if (v___x_331_ == 0)
{
lean_dec_ref(v___x_330_);
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_326_);
lean_dec_ref(v___x_324_);
goto v___jp_316_;
}
else
{
lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_332_ = l_Lean_Expr_appFnCleanup___redArg(v___x_330_);
v___x_333_ = l_Lean_Expr_isApp(v___x_332_);
if (v___x_333_ == 0)
{
lean_dec_ref(v___x_332_);
lean_dec_ref(v___x_330_);
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_326_);
lean_dec_ref(v___x_324_);
goto v___jp_316_;
}
else
{
lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_334_ = l_Lean_Expr_appFnCleanup___redArg(v___x_332_);
lean_dec_ref(v___x_332_);
v___x_335_ = ((lean_object*)(l_reduceIte___closed__2));
v___x_336_ = l_Lean_Expr_isConstOf(v___x_334_, v___x_335_);
lean_dec_ref(v___x_334_);
if (v___x_336_ == 0)
{
lean_dec_ref(v___x_330_);
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_326_);
lean_dec_ref(v___x_324_);
goto v___jp_316_;
}
else
{
lean_object* v_arg_337_; lean_object* v_arg_338_; lean_object* v_arg_339_; lean_object* v_arg_340_; lean_object* v___x_341_; 
v_arg_337_ = lean_ctor_get(v___x_324_, 1);
lean_inc_ref(v_arg_337_);
lean_dec_ref(v___x_324_);
v_arg_338_ = lean_ctor_get(v___x_326_, 1);
lean_inc_ref(v_arg_338_);
lean_dec_ref(v___x_326_);
v_arg_339_ = lean_ctor_get(v___x_328_, 1);
lean_inc_ref(v_arg_339_);
lean_dec_ref(v___x_328_);
v_arg_340_ = lean_ctor_get(v___x_330_, 1);
lean_inc_ref(v_arg_340_);
lean_dec_ref(v___x_330_);
v___x_341_ = lean_simp(v_arg_340_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_);
if (lean_ptr_tag(v___x_341_) == 0)
{
lean_object* v_a_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_376_; 
v_a_342_ = lean_ctor_get(v___x_341_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_341_);
if (v_isSharedCheck_376_ == 0)
{
v___x_344_ = v___x_341_;
v_isShared_345_ = v_isSharedCheck_376_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_a_342_);
lean_dec(v___x_341_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_376_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v_expr_371_; uint8_t v___x_372_; 
v_expr_371_ = lean_ctor_get(v_a_342_, 0);
lean_inc_ref(v_expr_371_);
lean_dec(v_a_342_);
v___x_372_ = l_Lean_Expr_isTrue(v_expr_371_);
if (v___x_372_ == 0)
{
uint8_t v___x_373_; 
v___x_373_ = l_Lean_Expr_isFalse(v_expr_371_);
lean_dec_ref(v_expr_371_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; uint8_t v_tag_375_; 
lean_del_object(v___x_344_);
lean_dec_ref(v_arg_339_);
lean_dec_ref(v_arg_338_);
lean_dec_ref(v_arg_337_);
v___x_374_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_375_ = 0;
struct lean_results_1 _res = {v___x_374_, v_tag_375_};
return _res;
}
else
{
goto v___jp_346_;
}
}
else
{
lean_dec_ref(v_expr_371_);
goto v___jp_346_;
}
v___jp_346_:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___y_350_; uint8_t v___y_351_; 
v___x_347_ = ((lean_object*)(l_dreduceIte___closed__2));
v___x_348_ = lean_unsigned_to_nat(0u);
v___x_349_ = l_Lean_Expr_proj___override(v___x_347_, v___x_348_, v_arg_339_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_349_, v_a_311_, v_a_312_, v_a_313_, v_a_314_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
lean_object* v___y_352_; uint8_t v___y_353_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___y_350_, v_a_312_);
v___y_352_ = _res.v0;
v___y_353_ = _res.v1;
}
if (v___y_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_354_ = l_Lean_Expr_cleanupAnnotations(v___y_352_);
lean_dec(v___y_352_);
v___x_355_ = ((lean_object*)(l_dreduceIte___closed__5));
v___x_356_ = l_Lean_Expr_isConstOf(v___x_354_, v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; uint8_t v___x_358_; 
lean_dec_ref(v_arg_337_);
v___x_357_ = ((lean_object*)(l_dreduceIte___closed__7));
v___x_358_ = l_Lean_Expr_isConstOf(v___x_354_, v___x_357_);
lean_dec_ref(v___x_354_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; uint8_t v_tag_360_; 
lean_del_object(v___x_344_);
lean_dec_ref(v_arg_338_);
v___x_359_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_360_ = 0;
struct lean_results_1 _res = {v___x_359_, v_tag_360_};
return _res;
}
else
{
lean_object* v___x_362_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set_tag(v___x_344_, 1);
lean_ctor_set(v___x_344_, 0, v_arg_338_);
v___x_362_ = v___x_344_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_arg_338_);
v___x_362_ = v_reuseFailAlloc_364_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
uint8_t v_tag_363_; 
v_tag_363_ = 0;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
}
}
else
{
lean_object* v___x_366_; 
lean_dec_ref(v___x_354_);
lean_dec_ref(v_arg_338_);
if (v_isShared_345_ == 0)
{
lean_ctor_set_tag(v___x_344_, 1);
lean_ctor_set(v___x_344_, 0, v_arg_337_);
v___x_366_ = v___x_344_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_arg_337_);
v___x_366_ = v_reuseFailAlloc_368_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
uint8_t v_tag_367_; 
v_tag_367_ = 0;
struct lean_results_1 _res = {v___x_366_, v_tag_367_};
return _res;
}
}
}
else
{
uint8_t v_tag_369_; 
lean_del_object(v___x_344_);
lean_dec_ref(v_arg_338_);
lean_dec_ref(v_arg_337_);
v_tag_369_ = 1;
struct lean_results_1 _res = {v___y_352_, v_tag_369_};
return _res;
}
}
else
{
uint8_t v_tag_370_; 
lean_del_object(v___x_344_);
lean_dec_ref(v_arg_338_);
lean_dec_ref(v_arg_337_);
v_tag_370_ = 1;
struct lean_results_1 _res = {v___y_350_, v_tag_370_};
return _res;
}
}
}
}
else
{
lean_object* v_a_377_; uint8_t v_tag_378_; 
lean_dec_ref(v_arg_339_);
lean_dec_ref(v_arg_338_);
lean_dec_ref(v_arg_337_);
v_a_377_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_a_377_);
lean_dec_ref_known(v___x_341_, 1);
v_tag_378_ = 1;
struct lean_results_1 _res = {v_a_377_, v_tag_378_};
return _res;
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
uint8_t v_tag_379_; 
v_tag_379_ = 1;
struct lean_results_1 _res = {v___y_322_, v_tag_379_};
return _res;
}
}
v___jp_316_:
{
lean_object* v___x_317_; uint8_t v_tag_318_; 
v___x_317_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_318_ = 0;
struct lean_results_1 _res = {v___x_317_, v_tag_318_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_dreduceIte___boxed(lean_object* v_e_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l_dreduceIte(v_e_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
lean_dec(v_a_383_);
lean_dec_ref(v_a_382_);
lean_dec(v_a_381_);
return v_res_389_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_394_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_));
v___x_395_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22_));
v___x_396_ = lean_alloc_closure((void*)(l_dreduceIte___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_394_, v___x_395_, v___x_396_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22____boxed(lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_();
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
return v_res_400_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_alloc_closure((void*)(l_dreduceIte___boxed), 9, 0);
v___x_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_404_; uint8_t v___x_405_; lean_object* v___x_406_; 
v___x_404_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_));
v___x_405_ = 0;
v___x_406_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_404_, v___x_405_, v___x_406_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24____boxed(lean_object* v_a_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_();
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
return v_res_410_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_26_(){
_start:
{
lean_object* v___x_412_; uint8_t v___x_413_; lean_object* v___x_414_; 
v___x_412_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22_));
v___x_413_ = 0;
v___x_414_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_412_, v___x_413_, v___x_414_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_26____boxed(lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_26_();
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
return v_res_418_;
}
}
LEAN_EXPORT struct lean_results_1 l_dreduceDIte(lean_object* v_e_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_){
_start:
{
uint8_t v_inDSimp_431_; 
v_inDSimp_431_ = lean_ctor_get_uint8(v_a_421_, sizeof(void*)*10 + 9);
if (v_inDSimp_431_ == 0)
{
lean_object* v___x_432_; uint8_t v_tag_433_; 
lean_dec_ref(v_e_419_);
v___x_432_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_433_ = 0;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
else
{
lean_object* v___y_434_; uint8_t v___y_435_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_419_, v_a_424_);
v___y_434_ = _res.v0;
v___y_435_ = _res.v1;
}
if (v___y_435_ == 0)
{
lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_436_ = l_Lean_Expr_cleanupAnnotations(v___y_434_);
lean_dec(v___y_434_);
v___x_437_ = l_Lean_Expr_isApp(v___x_436_);
if (v___x_437_ == 0)
{
lean_dec_ref(v___x_436_);
goto v___jp_428_;
}
else
{
lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_438_ = l_Lean_Expr_appFnCleanup___redArg(v___x_436_);
v___x_439_ = l_Lean_Expr_isApp(v___x_438_);
if (v___x_439_ == 0)
{
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_436_);
goto v___jp_428_;
}
else
{
lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_440_ = l_Lean_Expr_appFnCleanup___redArg(v___x_438_);
v___x_441_ = l_Lean_Expr_isApp(v___x_440_);
if (v___x_441_ == 0)
{
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_436_);
goto v___jp_428_;
}
else
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = l_Lean_Expr_appFnCleanup___redArg(v___x_440_);
v___x_443_ = l_Lean_Expr_isApp(v___x_442_);
if (v___x_443_ == 0)
{
lean_dec_ref(v___x_442_);
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_436_);
goto v___jp_428_;
}
else
{
lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_444_ = l_Lean_Expr_appFnCleanup___redArg(v___x_442_);
v___x_445_ = l_Lean_Expr_isApp(v___x_444_);
if (v___x_445_ == 0)
{
lean_dec_ref(v___x_444_);
lean_dec_ref(v___x_442_);
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_436_);
goto v___jp_428_;
}
else
{
lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_446_ = l_Lean_Expr_appFnCleanup___redArg(v___x_444_);
lean_dec_ref(v___x_444_);
v___x_447_ = ((lean_object*)(l_reduceDIte___closed__1));
v___x_448_ = l_Lean_Expr_isConstOf(v___x_446_, v___x_447_);
lean_dec_ref(v___x_446_);
if (v___x_448_ == 0)
{
lean_dec_ref(v___x_442_);
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v___x_436_);
goto v___jp_428_;
}
else
{
lean_object* v_arg_449_; lean_object* v_arg_450_; lean_object* v_arg_451_; lean_object* v_arg_452_; lean_object* v___x_453_; 
v_arg_449_ = lean_ctor_get(v___x_436_, 1);
lean_inc_ref(v_arg_449_);
lean_dec_ref(v___x_436_);
v_arg_450_ = lean_ctor_get(v___x_438_, 1);
lean_inc_ref(v_arg_450_);
lean_dec_ref(v___x_438_);
v_arg_451_ = lean_ctor_get(v___x_440_, 1);
lean_inc_ref(v_arg_451_);
lean_dec_ref(v___x_440_);
v_arg_452_ = lean_ctor_get(v___x_442_, 1);
lean_inc_ref_n(v_arg_452_, 2);
lean_dec_ref(v___x_442_);
v___x_453_ = lean_simp(v_arg_452_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
if (lean_ptr_tag(v___x_453_) == 0)
{
lean_object* v_a_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_499_; 
v_a_454_ = lean_ctor_get(v___x_453_, 0);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_453_);
if (v_isSharedCheck_499_ == 0)
{
v___x_456_ = v___x_453_;
v_isShared_457_ = v_isSharedCheck_499_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_a_454_);
lean_dec(v___x_453_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_499_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v_expr_494_; uint8_t v___x_495_; 
v_expr_494_ = lean_ctor_get(v_a_454_, 0);
lean_inc_ref(v_expr_494_);
lean_dec(v_a_454_);
v___x_495_ = l_Lean_Expr_isTrue(v_expr_494_);
if (v___x_495_ == 0)
{
uint8_t v___x_496_; 
v___x_496_ = l_Lean_Expr_isFalse(v_expr_494_);
lean_dec_ref(v_expr_494_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; uint8_t v_tag_498_; 
lean_del_object(v___x_456_);
lean_dec_ref(v_arg_452_);
lean_dec_ref(v_arg_451_);
lean_dec_ref(v_arg_450_);
lean_dec_ref(v_arg_449_);
v___x_497_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_498_ = 0;
struct lean_results_1 _res = {v___x_497_, v_tag_498_};
return _res;
}
else
{
goto v___jp_458_;
}
}
else
{
lean_dec_ref(v_expr_494_);
goto v___jp_458_;
}
v___jp_458_:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___y_462_; uint8_t v___y_463_; 
v___x_459_ = ((lean_object*)(l_dreduceIte___closed__2));
v___x_460_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_arg_451_);
v___x_461_ = l_Lean_Expr_proj___override(v___x_459_, v___x_460_, v_arg_451_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_461_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
if (v___y_463_ == 0)
{
lean_object* v___y_464_; uint8_t v___y_465_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___y_462_, v_a_424_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
if (v___y_465_ == 0)
{
lean_object* v___x_466_; lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_466_ = l_Lean_Expr_cleanupAnnotations(v___y_464_);
lean_dec(v___y_464_);
v___x_467_ = ((lean_object*)(l_dreduceIte___closed__5));
v___x_468_ = l_Lean_Expr_isConstOf(v___x_466_, v___x_467_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; uint8_t v___x_470_; 
lean_dec_ref(v_arg_449_);
v___x_469_ = ((lean_object*)(l_dreduceIte___closed__7));
v___x_470_ = l_Lean_Expr_isConstOf(v___x_466_, v___x_469_);
lean_dec_ref(v___x_466_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; uint8_t v_tag_472_; 
lean_del_object(v___x_456_);
lean_dec_ref(v_arg_452_);
lean_dec_ref(v_arg_451_);
lean_dec_ref(v_arg_450_);
v___x_471_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_472_ = 0;
struct lean_results_1 _res = {v___x_471_, v_tag_472_};
return _res;
}
else
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_479_; 
v___x_473_ = lean_unsigned_to_nat(1u);
v___x_474_ = l_Lean_Expr_proj___override(v___x_459_, v___x_473_, v_arg_451_);
v___x_475_ = l_Lean_Meta_mkExpectedPropHint(v___x_474_, v_arg_452_);
v___x_476_ = l_Lean_Expr_app___override(v_arg_450_, v___x_475_);
v___x_477_ = l_Lean_Expr_headBeta(v___x_476_);
lean_dec_ref(v___x_476_);
if (v_isShared_457_ == 0)
{
lean_ctor_set_tag(v___x_456_, 1);
lean_ctor_set(v___x_456_, 0, v___x_477_);
v___x_479_ = v___x_456_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v___x_477_);
v___x_479_ = v_reuseFailAlloc_481_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
uint8_t v_tag_480_; 
v_tag_480_ = 0;
struct lean_results_1 _res = {v___x_479_, v_tag_480_};
return _res;
}
}
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_489_; 
lean_dec_ref(v___x_466_);
lean_dec_ref(v_arg_450_);
v___x_482_ = lean_unsigned_to_nat(1u);
v___x_483_ = l_Lean_Expr_proj___override(v___x_459_, v___x_482_, v_arg_451_);
v___x_484_ = l_Lean_mkNot(v_arg_452_);
v___x_485_ = l_Lean_Meta_mkExpectedPropHint(v___x_483_, v___x_484_);
v___x_486_ = l_Lean_Expr_app___override(v_arg_449_, v___x_485_);
v___x_487_ = l_Lean_Expr_headBeta(v___x_486_);
lean_dec_ref(v___x_486_);
if (v_isShared_457_ == 0)
{
lean_ctor_set_tag(v___x_456_, 1);
lean_ctor_set(v___x_456_, 0, v___x_487_);
v___x_489_ = v___x_456_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_491_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
uint8_t v_tag_490_; 
v_tag_490_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_490_};
return _res;
}
}
}
else
{
uint8_t v_tag_492_; 
lean_del_object(v___x_456_);
lean_dec_ref(v_arg_452_);
lean_dec_ref(v_arg_451_);
lean_dec_ref(v_arg_450_);
lean_dec_ref(v_arg_449_);
v_tag_492_ = 1;
struct lean_results_1 _res = {v___y_464_, v_tag_492_};
return _res;
}
}
else
{
uint8_t v_tag_493_; 
lean_del_object(v___x_456_);
lean_dec_ref(v_arg_452_);
lean_dec_ref(v_arg_451_);
lean_dec_ref(v_arg_450_);
lean_dec_ref(v_arg_449_);
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_462_, v_tag_493_};
return _res;
}
}
}
}
else
{
lean_object* v_a_500_; uint8_t v_tag_501_; 
lean_dec_ref(v_arg_452_);
lean_dec_ref(v_arg_451_);
lean_dec_ref(v_arg_450_);
lean_dec_ref(v_arg_449_);
v_a_500_ = lean_ctor_get(v___x_453_, 0);
lean_inc(v_a_500_);
lean_dec_ref_known(v___x_453_, 1);
v_tag_501_ = 1;
struct lean_results_1 _res = {v_a_500_, v_tag_501_};
return _res;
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
uint8_t v_tag_502_; 
v_tag_502_ = 1;
struct lean_results_1 _res = {v___y_434_, v_tag_502_};
return _res;
}
}
v___jp_428_:
{
lean_object* v___x_429_; uint8_t v_tag_430_; 
v___x_429_ = ((lean_object*)(l_dreduceIte___closed__0));
v_tag_430_ = 0;
struct lean_results_1 _res = {v___x_429_, v_tag_430_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_dreduceDIte___boxed(lean_object* v_e_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v_res_512_; 
{
struct lean_results_1 _res = l_dreduceDIte(v_e_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_);
v_res_512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_512_, 0, _res.v0);
}
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
lean_dec(v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
lean_dec(v_a_504_);
return v_res_512_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_517_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_));
v___x_518_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22_));
v___x_519_ = lean_alloc_closure((void*)(l_dreduceDIte___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_517_, v___x_518_, v___x_519_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22____boxed(lean_object* v_a_522_){
_start:
{
lean_object* v_res_523_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_();
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
return v_res_523_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_(void){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_alloc_closure((void*)(l_dreduceDIte___boxed), 9, 0);
v___x_525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_525_, 0, v___x_524_);
return v___x_525_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_527_; uint8_t v___x_528_; lean_object* v___x_529_; 
v___x_527_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_));
v___x_528_ = 0;
v___x_529_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_527_, v___x_528_, v___x_529_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24____boxed(lean_object* v_a_532_){
_start:
{
lean_object* v_res_533_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_();
v_res_533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_533_, 0, _res.v0);
}
return v_res_533_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_26_(){
_start:
{
lean_object* v___x_535_; uint8_t v___x_536_; lean_object* v___x_537_; 
v___x_535_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22_));
v___x_536_ = 0;
v___x_537_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_535_, v___x_536_, v___x_537_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_26____boxed(lean_object* v_a_540_){
_start:
{
lean_object* v_res_541_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_26_();
v_res_541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_541_, 0, _res.v0);
}
return v_res_541_;
}
}
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq___lam__0(lean_object* v_x_542_, lean_object* v_x_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_){
_start:
{
lean_object* v___x_552_; uint8_t v_tag_553_; 
v___x_552_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_553_ = 0;
struct lean_results_1 _res = {v___x_552_, v_tag_553_};
return _res;
}
}
LEAN_EXPORT lean_object* l_reduceCtorEq___lam__0___boxed(lean_object* v_x_554_, lean_object* v_x_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
lean_object* v_res_564_; 
{
struct lean_results_1 _res = l_reduceCtorEq___lam__0(v_x_554_, v_x_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v_res_564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_564_, 0, _res.v0);
}
lean_dec(v___y_562_);
lean_dec_ref(v___y_561_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
lean_dec(v___y_556_);
lean_dec(v_x_555_);
lean_dec(v_x_554_);
return v_res_564_;
}
}
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq___lam__1(lean_object* v_x_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_){
_start:
{
lean_object* v___x_574_; uint8_t v_tag_575_; 
v___x_574_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_575_ = 0;
struct lean_results_1 _res = {v___x_574_, v_tag_575_};
return _res;
}
}
LEAN_EXPORT lean_object* l_reduceCtorEq___lam__1___boxed(lean_object* v_x_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_res_585_; 
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v_x_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
v_res_585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_585_, 0, _res.v0);
}
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
lean_dec(v___y_577_);
return v_res_585_;
}
}
static lean_object* _init_l_reduceCtorEq___lam__2___closed__2(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = lean_box(0);
v___x_590_ = ((lean_object*)(l_reduceCtorEq___lam__2___closed__1));
v___x_591_ = l_Lean_mkConst(v___x_590_, v___x_589_);
return v___x_591_;
}
}
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq___lam__2(uint8_t v___x_592_, uint8_t v___x_593_, lean_object* v_h_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_){
_start:
{
lean_object* v___x_603_; lean_object* v___y_605_; lean_object* v___y_619_; uint8_t v___y_620_; 
v___x_603_ = lean_obj_once(&l_reduceCtorEq___lam__2___closed__2, &l_reduceCtorEq___lam__2___closed__2_once, _init_l_reduceCtorEq___lam__2___closed__2);
lean_inc_ref(v_h_594_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___x_603_, v_h_594_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
v___y_619_ = _res.v0;
v___y_620_ = _res.v1;
}
if (v___y_620_ == 0)
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; uint8_t v___x_624_; lean_object* v___y_625_; uint8_t v___y_626_; 
v___x_621_ = lean_unsigned_to_nat(1u);
v___x_622_ = lean_mk_empty_array_with_capacity(v___x_621_);
v___x_623_ = lean_array_push(v___x_622_, v_h_594_);
v___x_624_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_623_, v___y_619_, v___x_593_, v___x_592_, v___x_593_, v___x_592_, v___x_624_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
lean_dec_ref(v___x_623_);
if (v___y_626_ == 0)
{
lean_object* v___x_627_; uint8_t v_transparency_628_; uint8_t v___x_629_; uint8_t v___x_630_; 
v___x_627_ = l_Lean_Meta_Context_config(v___y_598_);
v_transparency_628_ = lean_ctor_get_uint8(v___x_627_, 9);
lean_dec_ref(v___x_627_);
v___x_629_ = 1;
v___x_630_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_628_, v___x_629_);
if (v___x_630_ == 0)
{
lean_object* v_keyedConfig_631_; uint8_t v_trackZetaDelta_632_; lean_object* v_zetaDeltaSet_633_; lean_object* v_lctx_634_; lean_object* v_localInstances_635_; lean_object* v_defEqCtx_x3f_636_; lean_object* v_synthPendingDepth_637_; lean_object* v_customCanUnfoldPredicate_x3f_638_; uint8_t v_univApprox_639_; uint8_t v_inTypeClassResolution_640_; uint8_t v_cacheInferType_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
v_keyedConfig_631_ = lean_ctor_get(v___y_598_, 0);
v_trackZetaDelta_632_ = lean_ctor_get_uint8(v___y_598_, sizeof(void*)*7);
v_zetaDeltaSet_633_ = lean_ctor_get(v___y_598_, 1);
v_lctx_634_ = lean_ctor_get(v___y_598_, 2);
v_localInstances_635_ = lean_ctor_get(v___y_598_, 3);
v_defEqCtx_x3f_636_ = lean_ctor_get(v___y_598_, 4);
v_synthPendingDepth_637_ = lean_ctor_get(v___y_598_, 5);
v_customCanUnfoldPredicate_x3f_638_ = lean_ctor_get(v___y_598_, 6);
v_univApprox_639_ = lean_ctor_get_uint8(v___y_598_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_640_ = lean_ctor_get_uint8(v___y_598_, sizeof(void*)*7 + 2);
v_cacheInferType_641_ = lean_ctor_get_uint8(v___y_598_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_631_);
v___x_642_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_629_, v_keyedConfig_631_);
lean_inc(v_customCanUnfoldPredicate_x3f_638_);
lean_inc(v_synthPendingDepth_637_);
lean_inc(v_defEqCtx_x3f_636_);
lean_inc_ref(v_localInstances_635_);
lean_inc_ref(v_lctx_634_);
lean_inc(v_zetaDeltaSet_633_);
v___x_643_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_643_, 0, v___x_642_);
lean_ctor_set(v___x_643_, 1, v_zetaDeltaSet_633_);
lean_ctor_set(v___x_643_, 2, v_lctx_634_);
lean_ctor_set(v___x_643_, 3, v_localInstances_635_);
lean_ctor_set(v___x_643_, 4, v_defEqCtx_x3f_636_);
lean_ctor_set(v___x_643_, 5, v_synthPendingDepth_637_);
lean_ctor_set(v___x_643_, 6, v_customCanUnfoldPredicate_x3f_638_);
lean_ctor_set_uint8(v___x_643_, sizeof(void*)*7, v_trackZetaDelta_632_);
lean_ctor_set_uint8(v___x_643_, sizeof(void*)*7 + 1, v_univApprox_639_);
lean_ctor_set_uint8(v___x_643_, sizeof(void*)*7 + 2, v_inTypeClassResolution_640_);
lean_ctor_set_uint8(v___x_643_, sizeof(void*)*7 + 3, v_cacheInferType_641_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse_x27(v___y_625_, v___x_643_, v___y_599_, v___y_600_, v___y_601_);
v___x_644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_644_, 0, _res.v0);
}
lean_dec_ref_known(v___x_643_, 7);
v___y_605_ = v___x_644_;
goto v___jp_604_;
}
else
{
lean_object* v___x_645_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse_x27(v___y_625_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
v___x_645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_645_, 0, _res.v0);
}
v___y_605_ = v___x_645_;
goto v___jp_604_;
}
}
else
{
uint8_t v_tag_646_; 
v_tag_646_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_646_};
return _res;
}
}
else
{
uint8_t v_tag_647_; 
lean_dec_ref(v_h_594_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___y_619_, v_tag_647_};
return _res;
}
v___jp_604_:
{
if (lean_ptr_tag(v___y_605_) == 0)
{
lean_object* v_a_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_616_; 
v_a_606_ = lean_ctor_get(v___y_605_, 0);
v_isSharedCheck_616_ = !lean_is_exclusive(v___y_605_);
if (v_isSharedCheck_616_ == 0)
{
v___x_608_ = v___y_605_;
v_isShared_609_ = v_isSharedCheck_616_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_a_606_);
lean_dec(v___y_605_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_616_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v___x_611_; 
if (v_isShared_609_ == 0)
{
lean_ctor_set_tag(v___x_608_, 1);
v___x_611_ = v___x_608_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v_a_606_);
v___x_611_ = v_reuseFailAlloc_615_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_612_; lean_object* v___x_613_; uint8_t v_tag_614_; 
v___x_612_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_612_, 0, v___x_603_);
lean_ctor_set(v___x_612_, 1, v___x_611_);
lean_ctor_set_uint8(v___x_612_, sizeof(void*)*2, v___x_592_);
v___x_613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
v_tag_614_ = 0;
struct lean_results_1 _res = {v___x_613_, v_tag_614_};
return _res;
}
}
}
else
{
lean_object* v_a_617_; uint8_t v_tag_618_; 
v_a_617_ = lean_ctor_get(v___y_605_, 0);
lean_inc(v_a_617_);
lean_dec_ref_known(v___y_605_, 1);
v_tag_618_ = 1;
struct lean_results_1 _res = {v_a_617_, v_tag_618_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_reduceCtorEq___lam__2___boxed(lean_object* v___x_648_, lean_object* v___x_649_, lean_object* v_h_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
uint8_t v___x_25371__boxed_659_; uint8_t v___x_25372__boxed_660_; lean_object* v_res_661_; 
v___x_25371__boxed_659_ = lean_unbox(v___x_648_);
v___x_25372__boxed_660_ = lean_unbox(v___x_649_);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__2(v___x_25371__boxed_659_, v___x_25372__boxed_660_, v_h_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
return v_res_661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___lam__0(lean_object* v_k_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v_b_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
lean_object* v___x_672_; 
lean_inc(v___y_670_);
lean_inc_ref(v___y_669_);
lean_inc(v___y_668_);
lean_inc_ref(v___y_667_);
lean_inc(v___y_665_);
lean_inc_ref(v___y_664_);
lean_inc(v___y_663_);
v___x_672_ = lean_apply_9(v_k_662_, v_b_666_, v___y_663_, v___y_664_, v___y_665_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_672_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_672_);
lean_dec_ref(v___x_672_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_k_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v_b_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
lean_object* v_res_683_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___lam__0(v_k_673_, v___y_674_, v___y_675_, v___y_676_, v_b_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
v_res_683_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_683_, 0, _res.v0);
}
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
return v_res_683_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg(lean_object* v_name_684_, uint8_t v_bi_685_, lean_object* v_type_686_, lean_object* v_k_687_, uint8_t v_kind_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v___f_697_; lean_object* v___y_698_; uint8_t v___y_699_; 
lean_inc(v___y_691_);
lean_inc_ref(v___y_690_);
lean_inc(v___y_689_);
v___f_697_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_697_, 0, v_k_687_);
lean_closure_set(v___f_697_, 1, v___y_689_);
lean_closure_set(v___f_697_, 2, v___y_690_);
lean_closure_set(v___f_697_, 3, v___y_691_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_684_, v_bi_685_, v_type_686_, v___f_697_, v_kind_688_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
v___y_698_ = _res.v0;
v___y_699_ = _res.v1;
}
if (v___y_699_ == 0)
{
struct lean_results_1 _res = {v___y_698_, v___y_699_};
return _res;
}
else
{
uint8_t v_tag_700_; 
v_tag_700_ = 1;
struct lean_results_1 _res = {v___y_698_, v_tag_700_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg___boxed(lean_object* v_name_701_, lean_object* v_bi_702_, lean_object* v_type_703_, lean_object* v_k_704_, lean_object* v_kind_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_){
_start:
{
uint8_t v_bi_boxed_714_; uint8_t v_kind_boxed_715_; lean_object* v_res_716_; 
v_bi_boxed_714_ = lean_unbox(v_bi_702_);
v_kind_boxed_715_ = lean_unbox(v_kind_705_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg(v_name_701_, v_bi_boxed_714_, v_type_703_, v_k_704_, v_kind_boxed_715_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
v_res_716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_716_, 0, _res.v0);
}
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec(v___y_706_);
return v_res_716_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg(lean_object* v_name_717_, lean_object* v_type_718_, lean_object* v_k_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
uint8_t v___x_728_; uint8_t v___x_729_; 
v___x_728_ = 0;
v___x_729_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg(v_name_717_, v___x_728_, v_type_718_, v_k_719_, v___x_729_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg___boxed(lean_object* v_name_732_, lean_object* v_type_733_, lean_object* v_k_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v_res_743_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg(v_name_732_, v_type_733_, v_k_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v_res_743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_743_, 0, _res.v0);
}
lean_dec(v___y_741_);
lean_dec_ref(v___y_740_);
lean_dec(v___y_739_);
lean_dec_ref(v___y_738_);
lean_dec(v___y_737_);
lean_dec_ref(v___y_736_);
lean_dec(v___y_735_);
return v_res_743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(lean_object* v_msgData_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v___x_750_; lean_object* v_env_751_; uint8_t v___x_752_; lean_object* v_env_753_; lean_object* v___x_754_; lean_object* v_toCold_755_; lean_object* v_mctx_756_; lean_object* v_lctx_757_; lean_object* v_options_758_; lean_object* v___x_759_; lean_object* v___x_760_; uint8_t v_tag_761_; 
v___x_750_ = lean_st_ref_get(v___y_748_);
v_env_751_ = lean_ctor_get(v___x_750_, 0);
lean_inc_ref(v_env_751_);
lean_dec(v___x_750_);
v___x_752_ = 0;
v_env_753_ = l_Lean_Environment_setRecordingDeps(v_env_751_, v___x_752_);
v___x_754_ = lean_st_ref_get(v___y_746_);
v_toCold_755_ = lean_ctor_get(v___y_747_, 0);
v_mctx_756_ = lean_ctor_get(v___x_754_, 0);
lean_inc_ref(v_mctx_756_);
lean_dec(v___x_754_);
v_lctx_757_ = lean_ctor_get(v___y_745_, 2);
v_options_758_ = lean_ctor_get(v_toCold_755_, 2);
lean_inc_ref(v_options_758_);
lean_inc_ref(v_lctx_757_);
v___x_759_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_759_, 0, v_env_753_);
lean_ctor_set(v___x_759_, 1, v_mctx_756_);
lean_ctor_set(v___x_759_, 2, v_lctx_757_);
lean_ctor_set(v___x_759_, 3, v_options_758_);
v___x_760_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_759_);
lean_ctor_set(v___x_760_, 1, v_msgData_744_);
v_tag_761_ = 0;
struct lean_results_1 _res = {v___x_760_, v_tag_761_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10___boxed(lean_object* v_msgData_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(v_msgData_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
return v_res_768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(lean_object* v_msg_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
lean_object* v_ref_775_; lean_object* v___y_776_; uint8_t v___y_777_; lean_object* v___x_778_; uint8_t v_tag_779_; 
v_ref_775_ = lean_ctor_get(v___y_772_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9_spec__10(v_msg_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
lean_inc(v_ref_775_);
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v_ref_775_);
lean_ctor_set(v___x_778_, 1, v___y_776_);
v_tag_779_ = 1;
struct lean_results_1 _res = {v___x_778_, v_tag_779_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg___boxed(lean_object* v_msg_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
lean_object* v_res_786_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
v_res_786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_786_, 0, _res.v0);
}
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
return v_res_786_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(lean_object* v_ref_787_, lean_object* v_msg_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_toCold_797_; lean_object* v_currRecDepth_798_; lean_object* v_ref_799_; uint16_t v_optionFlags_800_; uint8_t v_suppressElabErrors_801_; uint8_t v_checkDeprecated_802_; uint8_t v_isRecordingDeps_803_; lean_object* v_ref_804_; lean_object* v___x_805_; lean_object* v___y_806_; uint8_t v___y_807_; 
v_toCold_797_ = lean_ctor_get(v___y_794_, 0);
v_currRecDepth_798_ = lean_ctor_get(v___y_794_, 1);
v_ref_799_ = lean_ctor_get(v___y_794_, 2);
v_optionFlags_800_ = lean_ctor_get_uint16(v___y_794_, sizeof(void*)*3);
v_suppressElabErrors_801_ = lean_ctor_get_uint8(v___y_794_, sizeof(void*)*3 + 2);
v_checkDeprecated_802_ = lean_ctor_get_uint8(v___y_794_, sizeof(void*)*3 + 3);
v_isRecordingDeps_803_ = lean_ctor_get_uint8(v___y_794_, sizeof(void*)*3 + 4);
v_ref_804_ = l_Lean_replaceRef(v_ref_787_, v_ref_799_);
lean_inc(v_currRecDepth_798_);
lean_inc_ref(v_toCold_797_);
v___x_805_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_805_, 0, v_toCold_797_);
lean_ctor_set(v___x_805_, 1, v_currRecDepth_798_);
lean_ctor_set(v___x_805_, 2, v_ref_804_);
lean_ctor_set_uint16(v___x_805_, sizeof(void*)*3, v_optionFlags_800_);
lean_ctor_set_uint8(v___x_805_, sizeof(void*)*3 + 2, v_suppressElabErrors_801_);
lean_ctor_set_uint8(v___x_805_, sizeof(void*)*3 + 3, v_checkDeprecated_802_);
lean_ctor_set_uint8(v___x_805_, sizeof(void*)*3 + 4, v_isRecordingDeps_803_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_788_, v___y_792_, v___y_793_, v___x_805_, v___y_795_);
v___y_806_ = _res.v0;
v___y_807_ = _res.v1;
}
lean_dec_ref_known(v___x_805_, 3);
struct lean_results_1 _res = {v___y_806_, v___y_807_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_ref_808_, lean_object* v_msg_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_){
_start:
{
lean_object* v_res_818_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(v_ref_808_, v_msg_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_);
v_res_818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_818_, 0, _res.v0);
}
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec(v_ref_808_);
return v_res_818_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_819_; 
v___x_819_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_819_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_820_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__0);
v___x_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_821_, 0, v___x_820_);
return v___x_821_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2(void){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
v___x_822_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_823_ = lean_unsigned_to_nat(0u);
v___x_824_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v___x_823_);
lean_ctor_set(v___x_824_, 2, v___x_823_);
lean_ctor_set(v___x_824_, 3, v___x_823_);
lean_ctor_set(v___x_824_, 4, v___x_822_);
lean_ctor_set(v___x_824_, 5, v___x_822_);
lean_ctor_set(v___x_824_, 6, v___x_822_);
lean_ctor_set(v___x_824_, 7, v___x_822_);
lean_ctor_set(v___x_824_, 8, v___x_822_);
lean_ctor_set(v___x_824_, 9, v___x_822_);
lean_ctor_set(v___x_824_, 10, v___x_822_);
return v___x_824_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_825_ = lean_unsigned_to_nat(32u);
v___x_826_ = lean_mk_empty_array_with_capacity(v___x_825_);
v___x_827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
return v___x_827_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4(void){
_start:
{
size_t v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_828_ = ((size_t)5ULL);
v___x_829_ = lean_unsigned_to_nat(0u);
v___x_830_ = lean_unsigned_to_nat(32u);
v___x_831_ = lean_mk_empty_array_with_capacity(v___x_830_);
v___x_832_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__3);
v___x_833_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v___x_831_);
lean_ctor_set(v___x_833_, 2, v___x_829_);
lean_ctor_set(v___x_833_, 3, v___x_829_);
lean_ctor_set_usize(v___x_833_, 4, v___x_828_);
return v___x_833_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_834_ = lean_box(1);
v___x_835_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__4);
v___x_836_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_837_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
lean_ctor_set(v___x_837_, 1, v___x_835_);
lean_ctor_set(v___x_837_, 2, v___x_834_);
return v___x_837_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_839_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__6));
v___x_840_ = l_Lean_stringToMessageData(v___x_839_);
return v___x_840_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9(void){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_842_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__8));
v___x_843_ = l_Lean_stringToMessageData(v___x_842_);
return v___x_843_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11(void){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_845_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__10));
v___x_846_ = l_Lean_stringToMessageData(v___x_845_);
return v___x_846_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13(void){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_848_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__12));
v___x_849_ = l_Lean_stringToMessageData(v___x_848_);
return v___x_849_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15(void){
_start:
{
lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_851_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__14));
v___x_852_ = l_Lean_stringToMessageData(v___x_851_);
return v___x_852_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17(void){
_start:
{
lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_854_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__16));
v___x_855_ = l_Lean_stringToMessageData(v___x_854_);
return v___x_855_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19(void){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_857_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__18));
v___x_858_ = l_Lean_stringToMessageData(v___x_857_);
return v___x_858_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21(void){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_860_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__20));
v___x_861_ = l_Lean_stringToMessageData(v___x_860_);
return v___x_861_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23(void){
_start:
{
lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_863_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__22));
v___x_864_ = l_Lean_stringToMessageData(v___x_863_);
return v___x_864_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__24));
v___x_867_ = l_Lean_stringToMessageData(v___x_866_);
return v___x_867_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27(void){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__26));
v___x_870_ = l_Lean_stringToMessageData(v___x_869_);
return v___x_870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_msg_871_, lean_object* v_declHint_872_, lean_object* v___y_873_){
_start:
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v_env_877_; uint8_t v___x_878_; 
v___x_875_ = lean_box(0);
v___x_876_ = lean_st_ref_get(v___y_873_);
v_env_877_ = lean_ctor_get(v___x_876_, 0);
lean_inc_ref(v_env_877_);
lean_dec(v___x_876_);
v___x_878_ = l_Lean_Name_isAnonymous(v_declHint_872_);
if (v___x_878_ == 0)
{
uint8_t v_isExporting_879_; 
v_isExporting_879_ = lean_ctor_get_uint8(v_env_877_, sizeof(void*)*13);
if (v_isExporting_879_ == 0)
{
uint8_t v_tag_880_; 
lean_dec_ref(v_env_877_);
lean_dec(v_declHint_872_);
v_tag_880_ = 0;
struct lean_results_1 _res = {v_msg_871_, v_tag_880_};
return _res;
}
else
{
lean_object* v___x_881_; uint8_t v___x_882_; 
lean_inc_ref(v_env_877_);
v___x_881_ = l_Lean_Environment_setExporting(v_env_877_, v___x_878_);
v___x_882_ = l_Lean_Environment_contains(v___x_881_, v_declHint_872_, v_isExporting_879_);
if (v___x_882_ == 0)
{
uint8_t v_tag_883_; 
lean_dec_ref(v___x_881_);
lean_dec_ref(v_env_877_);
lean_dec(v_declHint_872_);
v_tag_883_ = 0;
struct lean_results_1 _res = {v_msg_871_, v_tag_883_};
return _res;
}
else
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v_c_889_; lean_object* v___x_890_; 
v___x_884_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__2);
v___x_885_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__5);
v___x_886_ = l_Lean_Options_empty;
lean_inc_ref(v___x_881_);
v___x_887_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_887_, 0, v___x_881_);
lean_ctor_set(v___x_887_, 1, v___x_884_);
lean_ctor_set(v___x_887_, 2, v___x_885_);
lean_ctor_set(v___x_887_, 3, v___x_886_);
lean_inc(v_declHint_872_);
v___x_888_ = l_Lean_MessageData_ofConstName(v_declHint_872_, v___x_878_);
v_c_889_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_889_, 0, v___x_887_);
lean_ctor_set(v_c_889_, 1, v___x_888_);
v___x_890_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_881_, v_declHint_872_);
lean_dec_ref(v___x_881_);
if (!lean_is_scalar(v___x_890_))
{
lean_object* v_val_898_; lean_object* v___x_899_; lean_object* v_modules_900_; lean_object* v_moduleNames_901_; lean_object* v_mod_902_; uint8_t v___x_915_; 
v_val_898_ = lean_ctor_get(v___x_890_, 0);
lean_inc(v_val_898_);
lean_dec_ref_known(v___x_890_, 1);
v___x_899_ = l_Lean_Environment_header(v_env_877_);
lean_dec_ref(v_env_877_);
v_modules_900_ = lean_ctor_get(v___x_899_, 3);
lean_inc_ref(v_modules_900_);
v_moduleNames_901_ = lean_ctor_get(v___x_899_, 4);
lean_inc_ref(v_moduleNames_901_);
lean_dec_ref(v___x_899_);
v_mod_902_ = lean_array_get(v___x_875_, v_moduleNames_901_, v_val_898_);
lean_dec_ref(v_moduleNames_901_);
v___x_915_ = l_Lean_isPrivateName(v_declHint_872_);
lean_dec(v_declHint_872_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; uint8_t v___x_917_; 
v___x_916_ = lean_array_get_size(v_modules_900_);
v___x_917_ = lean_nat_dec_lt(v_val_898_, v___x_916_);
if (v___x_917_ == 0)
{
lean_dec_ref(v_modules_900_);
lean_dec(v_val_898_);
goto v___jp_903_;
}
else
{
lean_object* v___x_918_; lean_object* v_toImport_919_; uint8_t v_isExported_920_; 
v___x_918_ = lean_array_fget(v_modules_900_, v_val_898_);
lean_dec(v_val_898_);
lean_dec_ref(v_modules_900_);
v_toImport_919_ = lean_ctor_get(v___x_918_, 0);
lean_inc_ref(v_toImport_919_);
lean_dec(v___x_918_);
v_isExported_920_ = lean_ctor_get_uint8(v_toImport_919_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_919_);
if (v_isExported_920_ == 0)
{
goto v___jp_903_;
}
else
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; uint8_t v_tag_934_; 
v___x_921_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__17);
v___x_922_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_922_, 0, v___x_921_);
lean_ctor_set(v___x_922_, 1, v_c_889_);
v___x_923_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__19);
v___x_924_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_924_, 0, v___x_922_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
v___x_925_ = l_Lean_MessageData_ofName(v_mod_902_);
lean_inc_ref(v___x_925_);
v___x_926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_924_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v___x_927_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__21);
v___x_928_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_926_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v___x_929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
lean_ctor_set(v___x_929_, 1, v___x_925_);
v___x_930_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__23);
v___x_931_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_929_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
v___x_932_ = l_Lean_MessageData_note(v___x_931_);
v___x_933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_933_, 0, v_msg_871_);
lean_ctor_set(v___x_933_, 1, v___x_932_);
v_tag_934_ = 0;
struct lean_results_1 _res = {v___x_933_, v_tag_934_};
return _res;
}
}
}
else
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; uint8_t v_tag_945_; 
lean_dec_ref(v_modules_900_);
lean_dec(v_val_898_);
v___x_935_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
lean_ctor_set(v___x_936_, 1, v_c_889_);
v___x_937_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__25);
v___x_938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_936_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
v___x_939_ = l_Lean_MessageData_ofName(v_mod_902_);
v___x_940_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_940_, 0, v___x_938_);
lean_ctor_set(v___x_940_, 1, v___x_939_);
v___x_941_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__27);
v___x_942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_942_, 0, v___x_940_);
lean_ctor_set(v___x_942_, 1, v___x_941_);
v___x_943_ = l_Lean_MessageData_note(v___x_942_);
v___x_944_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_944_, 0, v_msg_871_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
v_tag_945_ = 0;
struct lean_results_1 _res = {v___x_944_, v_tag_945_};
return _res;
}
v___jp_903_:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v_tag_914_; 
v___x_904_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__11);
v___x_905_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
lean_ctor_set(v___x_905_, 1, v_c_889_);
v___x_906_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__13);
v___x_907_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_905_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___x_908_ = l_Lean_MessageData_ofName(v_mod_902_);
v___x_909_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_907_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__15);
v___x_911_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_911_, 0, v___x_909_);
lean_ctor_set(v___x_911_, 1, v___x_910_);
v___x_912_ = l_Lean_MessageData_note(v___x_911_);
v___x_913_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_913_, 0, v_msg_871_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
v_tag_914_ = 0;
struct lean_results_1 _res = {v___x_913_, v_tag_914_};
return _res;
}
}
else
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; uint8_t v_tag_897_; 
lean_dec_ref(v_env_877_);
lean_dec(v_declHint_872_);
v___x_891_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_891_);
lean_ctor_set(v___x_892_, 1, v_c_889_);
v___x_893_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___closed__9);
v___x_894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_892_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = l_Lean_MessageData_note(v___x_894_);
v___x_896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_896_, 0, v_msg_871_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v_tag_897_ = 0;
struct lean_results_1 _res = {v___x_896_, v_tag_897_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_946_; 
lean_dec_ref(v_env_877_);
lean_dec(v_declHint_872_);
v_tag_946_ = 0;
struct lean_results_1 _res = {v_msg_871_, v_tag_946_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_msg_947_, lean_object* v_declHint_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v_res_951_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_947_, v_declHint_948_, v___y_949_);
v_res_951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_951_, 0, _res.v0);
}
lean_dec(v___y_949_);
return v_res_951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object* v_msg_952_, lean_object* v_declHint_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v___y_962_; uint8_t v___y_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v_tag_966_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_952_, v_declHint_953_, v___y_960_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
v___x_964_ = l_Lean_unknownIdentifierMessageTag;
v___x_965_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_965_, 0, v___x_964_);
lean_ctor_set(v___x_965_, 1, v___y_962_);
v_tag_966_ = 0;
struct lean_results_1 _res = {v___x_965_, v_tag_966_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_967_, lean_object* v_declHint_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_res_977_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(v_msg_967_, v_declHint_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
v_res_977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_977_, 0, _res.v0);
}
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
return v_res_977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(lean_object* v_ref_978_, lean_object* v_msg_979_, lean_object* v_declHint_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
lean_object* v___y_989_; uint8_t v___y_990_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(v_msg_979_, v_declHint_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(v_ref_978_, v___y_989_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg___boxed(lean_object* v_ref_993_, lean_object* v_msg_994_, lean_object* v_declHint_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_){
_start:
{
lean_object* v_res_1004_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(v_ref_993_, v_msg_994_, v_declHint_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_);
v_res_1004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1004_, 0, _res.v0);
}
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec(v_ref_993_);
return v_res_1004_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_1007_ = l_Lean_stringToMessageData(v___x_1006_);
return v___x_1007_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__2));
v___x_1010_ = l_Lean_stringToMessageData(v___x_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_ref_1011_, lean_object* v_constName_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v___x_1021_; uint8_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1021_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__1);
v___x_1022_ = 0;
lean_inc(v_constName_1012_);
v___x_1023_ = l_Lean_MessageData_ofConstName(v_constName_1012_, v___x_1022_);
v___x_1024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1021_);
lean_ctor_set(v___x_1024_, 1, v___x_1023_);
v___x_1025_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___closed__3);
v___x_1026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(v_ref_1011_, v___x_1026_, v_constName_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_ref_1029_, lean_object* v_constName_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v_res_1039_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1029_, v_constName_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec(v_ref_1029_);
return v_res_1039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v_ref_1049_; 
v_ref_1049_ = lean_ctor_get(v___y_1046_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1049_, v_constName_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v_res_1061_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___redArg(v_constName_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
v_res_1061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1061_, 0, _res.v0);
}
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1053_);
return v_res_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0(lean_object* v_constName_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___x_1071_; lean_object* v_env_1072_; uint8_t v___x_1073_; lean_object* v___x_1074_; 
v___x_1071_ = lean_st_ref_get(v___y_1069_);
v_env_1072_ = lean_ctor_get(v___x_1071_, 0);
lean_inc_ref(v_env_1072_);
lean_dec(v___x_1071_);
v___x_1073_ = 0;
v___x_1074_ = l_Lean_Environment_find_x3f(v_env_1072_, v_constName_1062_, v___x_1073_);
lean_dec_ref(v_env_1072_);
if (!lean_is_scalar(v___x_1074_))
{
lean_object* v_val_1077_; uint8_t v_tag_1078_; 
lean_dec(v_constName_1062_);
v_val_1077_ = lean_ctor_get(v___x_1074_, 0);
lean_inc(v_val_1077_);
lean_dec_ref_known(v___x_1074_, 1);
v_tag_1078_ = 0;
struct lean_results_1 _res = {v_val_1077_, v_tag_1078_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___redArg(v_constName_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0___boxed(lean_object* v_constName_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v_res_1088_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0(v_constName_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec(v___y_1080_);
return v_res_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00reduceCtorEq_spec__0(lean_object* v_declName_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v___y_1098_; uint8_t v___y_1099_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0(v_declName_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_);
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
if (v___y_1099_ == 0)
{
if (lean_obj_tag(v___y_1098_) == 5)
{
lean_object* v_val_1100_; uint8_t v_hasLargeElim_1101_; uint8_t v_tag_1102_; lean_object* v___x_1103_; 
v_val_1100_ = lean_ctor_get(v___y_1098_, 0);
lean_inc_ref(v_val_1100_);
lean_dec_ref_known(v___y_1098_, 1);
v_hasLargeElim_1101_ = lean_ctor_get_uint8(v_val_1100_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1100_);
v_tag_1102_ = 0;
v___x_1103_ = lean_box(v_hasLargeElim_1101_);
struct lean_results_1 _res = {v___x_1103_, v_tag_1102_};
return _res;
}
else
{
uint8_t v___x_1104_; uint8_t v_tag_1105_; lean_object* v___x_1106_; 
lean_dec(v___y_1098_);
v___x_1104_ = 0;
v_tag_1105_ = 0;
v___x_1106_ = lean_box(v___x_1104_);
struct lean_results_1 _res = {v___x_1106_, v_tag_1105_};
return _res;
}
}
else
{
uint8_t v_tag_1107_; 
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___y_1098_, v_tag_1107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00reduceCtorEq_spec__0___boxed(lean_object* v_declName_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v_res_1117_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00reduceCtorEq_spec__0(v_declName_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1117_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
lean_dec(v___y_1109_);
return v_res_1117_;
}
}
LEAN_EXPORT struct lean_results_1 l_reduceCtorEq(lean_object* v_e_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v___y_1134_; lean_object* v___x_1137_; uint8_t v_transparency_1138_; uint8_t v___x_1139_; uint8_t v___x_1140_; 
v___x_1137_ = l_Lean_Meta_Context_config(v_a_1128_);
v_transparency_1138_ = lean_ctor_get_uint8(v___x_1137_, 9);
lean_dec_ref(v___x_1137_);
v___x_1139_ = 3;
v___x_1140_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1138_, v___x_1139_);
if (v___x_1140_ == 0)
{
lean_object* v_keyedConfig_1141_; uint8_t v_trackZetaDelta_1142_; lean_object* v_zetaDeltaSet_1143_; lean_object* v_lctx_1144_; lean_object* v_localInstances_1145_; lean_object* v_defEqCtx_x3f_1146_; lean_object* v_synthPendingDepth_1147_; lean_object* v_customCanUnfoldPredicate_x3f_1148_; uint8_t v_univApprox_1149_; uint8_t v_inTypeClassResolution_1150_; uint8_t v_cacheInferType_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___y_1154_; uint8_t v___y_1155_; 
v_keyedConfig_1141_ = lean_ctor_get(v_a_1128_, 0);
v_trackZetaDelta_1142_ = lean_ctor_get_uint8(v_a_1128_, sizeof(void*)*7);
v_zetaDeltaSet_1143_ = lean_ctor_get(v_a_1128_, 1);
v_lctx_1144_ = lean_ctor_get(v_a_1128_, 2);
v_localInstances_1145_ = lean_ctor_get(v_a_1128_, 3);
v_defEqCtx_x3f_1146_ = lean_ctor_get(v_a_1128_, 4);
v_synthPendingDepth_1147_ = lean_ctor_get(v_a_1128_, 5);
v_customCanUnfoldPredicate_x3f_1148_ = lean_ctor_get(v_a_1128_, 6);
v_univApprox_1149_ = lean_ctor_get_uint8(v_a_1128_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1150_ = lean_ctor_get_uint8(v_a_1128_, sizeof(void*)*7 + 2);
v_cacheInferType_1151_ = lean_ctor_get_uint8(v_a_1128_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1141_);
v___x_1152_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1139_, v_keyedConfig_1141_);
lean_inc(v_customCanUnfoldPredicate_x3f_1148_);
lean_inc(v_synthPendingDepth_1147_);
lean_inc(v_defEqCtx_x3f_1146_);
lean_inc_ref(v_localInstances_1145_);
lean_inc_ref(v_lctx_1144_);
lean_inc(v_zetaDeltaSet_1143_);
v___x_1153_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1153_, 0, v___x_1152_);
lean_ctor_set(v___x_1153_, 1, v_zetaDeltaSet_1143_);
lean_ctor_set(v___x_1153_, 2, v_lctx_1144_);
lean_ctor_set(v___x_1153_, 3, v_localInstances_1145_);
lean_ctor_set(v___x_1153_, 4, v_defEqCtx_x3f_1146_);
lean_ctor_set(v___x_1153_, 5, v_synthPendingDepth_1147_);
lean_ctor_set(v___x_1153_, 6, v_customCanUnfoldPredicate_x3f_1148_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*7, v_trackZetaDelta_1142_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*7 + 1, v_univApprox_1149_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1150_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*7 + 3, v_cacheInferType_1151_);
lean_inc_ref(v_e_1124_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1124_, v_a_1129_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
if (v___y_1155_ == 0)
{
lean_object* v___x_1156_; uint8_t v___x_1157_; 
v___x_1156_ = l_Lean_Expr_cleanupAnnotations(v___y_1154_);
lean_dec(v___y_1154_);
v___x_1157_ = l_Lean_Expr_isApp(v___x_1156_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
lean_dec_ref(v___x_1156_);
lean_dec_ref(v_e_1124_);
v___x_1158_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1158_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1159_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1153_, 7);
v___y_1134_ = v___x_1159_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1160_; uint8_t v___x_1161_; 
v___x_1160_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1156_);
v___x_1161_ = l_Lean_Expr_isApp(v___x_1160_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v_e_1124_);
v___x_1162_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1162_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1163_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1153_, 7);
v___y_1134_ = v___x_1163_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1164_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1160_);
v___x_1165_ = l_Lean_Expr_isApp(v___x_1164_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
lean_dec_ref(v___x_1164_);
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v_e_1124_);
v___x_1166_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1166_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1167_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1153_, 7);
v___y_1134_ = v___x_1167_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; 
v___x_1168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1164_);
lean_dec_ref(v___x_1164_);
v___x_1169_ = ((lean_object*)(l_reduceCtorEq___closed__1));
v___x_1170_ = l_Lean_Expr_isConstOf(v___x_1168_, v___x_1169_);
lean_dec_ref(v___x_1168_);
if (v___x_1170_ == 0)
{
lean_object* v___x_1171_; lean_object* v___x_1172_; 
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1156_);
lean_dec_ref(v_e_1124_);
v___x_1171_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1171_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1172_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1153_, 7);
v___y_1134_ = v___x_1172_;
goto v___jp_1133_;
}
else
{
lean_object* v_arg_1173_; lean_object* v_arg_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___f_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
v_arg_1173_ = lean_ctor_get(v___x_1156_, 1);
lean_inc_ref(v_arg_1173_);
lean_dec_ref(v___x_1156_);
v_arg_1174_ = lean_ctor_get(v___x_1160_, 1);
lean_inc_ref(v_arg_1174_);
lean_dec_ref(v___x_1160_);
v___x_1175_ = lean_box(v___x_1170_);
v___x_1176_ = lean_box(v___x_1140_);
v___f_1177_ = lean_alloc_closure((void*)(l_reduceCtorEq___lam__2___boxed), 11, 2);
lean_closure_set(v___f_1177_, 0, v___x_1175_);
lean_closure_set(v___f_1177_, 1, v___x_1176_);
{
struct lean_results_1 _res = l_Lean_Meta_constructorApp_x27_x3f(v_arg_1174_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
if (v___y_1179_ == 0)
{
lean_object* v___y_1180_; uint8_t v___y_1181_; 
{
struct lean_results_1 _res = l_Lean_Meta_constructorApp_x27_x3f(v_arg_1173_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1180_ = _res.v0;
v___y_1181_ = _res.v1;
}
if (v___y_1181_ == 0)
{
if (lean_obj_tag(v___y_1178_) == 1)
{
if (lean_obj_tag(v___y_1180_) == 1)
{
lean_object* v_val_1182_; lean_object* v_val_1183_; lean_object* v_fst_1184_; lean_object* v_fst_1185_; lean_object* v_toConstantVal_1186_; lean_object* v_induct_1187_; lean_object* v___y_1188_; uint8_t v___y_1189_; 
v_val_1182_ = lean_ctor_get(v___y_1178_, 0);
lean_inc(v_val_1182_);
lean_dec_ref_known(v___y_1178_, 1);
v_val_1183_ = lean_ctor_get(v___y_1180_, 0);
lean_inc(v_val_1183_);
lean_dec_ref_known(v___y_1180_, 1);
v_fst_1184_ = lean_ctor_get(v_val_1182_, 0);
lean_inc(v_fst_1184_);
lean_dec(v_val_1182_);
v_fst_1185_ = lean_ctor_get(v_val_1183_, 0);
lean_inc(v_fst_1185_);
lean_dec(v_val_1183_);
v_toConstantVal_1186_ = lean_ctor_get(v_fst_1184_, 0);
lean_inc_ref(v_toConstantVal_1186_);
v_induct_1187_ = lean_ctor_get(v_fst_1184_, 1);
lean_inc(v_induct_1187_);
lean_dec(v_fst_1184_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00reduceCtorEq_spec__0(v_induct_1187_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1188_ = _res.v0;
v___y_1189_ = _res.v1;
}
if (v___y_1189_ == 0)
{
lean_object* v_toConstantVal_1193_; lean_object* v_name_1194_; lean_object* v_name_1195_; uint8_t v___x_1196_; 
v_toConstantVal_1193_ = lean_ctor_get(v_fst_1185_, 0);
lean_inc_ref(v_toConstantVal_1193_);
lean_dec(v_fst_1185_);
v_name_1194_ = lean_ctor_get(v_toConstantVal_1186_, 0);
lean_inc(v_name_1194_);
lean_dec_ref(v_toConstantVal_1186_);
v_name_1195_ = lean_ctor_get(v_toConstantVal_1193_, 0);
lean_inc(v_name_1195_);
lean_dec_ref(v_toConstantVal_1193_);
v___x_1196_ = lean_name_eq(v_name_1194_, v_name_1195_);
lean_dec(v_name_1195_);
lean_dec(v_name_1194_);
if (v___x_1196_ == 0)
{
uint8_t v___x_1197_; 
v___x_1197_ = lean_unbox(v___y_1188_);
lean_dec(v___y_1188_);
if (v___x_1197_ == 0)
{
lean_dec_ref(v___f_1177_);
lean_dec_ref_known(v___x_1153_, 7);
lean_dec_ref(v_e_1124_);
goto v___jp_1190_;
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1198_ = ((lean_object*)(l_reduceCtorEq___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg(v___x_1198_, v_e_1124_, v___f_1177_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1199_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1153_, 7);
v___y_1134_ = v___x_1199_;
goto v___jp_1133_;
}
}
else
{
lean_dec(v___y_1188_);
lean_dec_ref(v___f_1177_);
lean_dec_ref_known(v___x_1153_, 7);
lean_dec_ref(v_e_1124_);
goto v___jp_1190_;
}
v___jp_1190_:
{
lean_object* v___x_1191_; uint8_t v_tag_1192_; 
v___x_1191_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_1192_ = 0;
struct lean_results_1 _res = {v___x_1191_, v_tag_1192_};
return _res;
}
}
else
{
uint8_t v_tag_1200_; 
lean_dec_ref(v_toConstantVal_1186_);
lean_dec(v_fst_1185_);
lean_dec_ref(v___f_1177_);
lean_dec_ref_known(v___x_1153_, 7);
lean_dec_ref(v_e_1124_);
v_tag_1200_ = 1;
struct lean_results_1 _res = {v___y_1188_, v_tag_1200_};
return _res;
}
}
else
{
lean_object* v___x_1201_; 
lean_dec_ref(v___f_1177_);
lean_dec_ref(v_e_1124_);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__0(v___y_1178_, v___y_1180_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1201_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1153_, 7);
lean_dec(v___y_1180_);
lean_dec_ref_known(v___y_1178_, 1);
v___y_1134_ = v___x_1201_;
goto v___jp_1133_;
}
}
else
{
lean_object* v___x_1202_; 
lean_dec_ref(v___f_1177_);
lean_dec_ref(v_e_1124_);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__0(v___y_1178_, v___y_1180_, v_a_1125_, v_a_1126_, v_a_1127_, v___x_1153_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1202_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1153_, 7);
lean_dec(v___y_1180_);
lean_dec(v___y_1178_);
v___y_1134_ = v___x_1202_;
goto v___jp_1133_;
}
}
else
{
uint8_t v_tag_1203_; 
lean_dec(v___y_1178_);
lean_dec_ref(v___f_1177_);
lean_dec_ref_known(v___x_1153_, 7);
lean_dec_ref(v_e_1124_);
v_tag_1203_ = 1;
struct lean_results_1 _res = {v___y_1180_, v_tag_1203_};
return _res;
}
}
else
{
uint8_t v_tag_1204_; 
lean_dec_ref(v___f_1177_);
lean_dec_ref(v_arg_1173_);
lean_dec_ref_known(v___x_1153_, 7);
lean_dec_ref(v_e_1124_);
v_tag_1204_ = 1;
struct lean_results_1 _res = {v___y_1178_, v_tag_1204_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1205_; 
lean_dec_ref_known(v___x_1153_, 7);
lean_dec_ref(v_e_1124_);
v_tag_1205_ = 1;
struct lean_results_1 _res = {v___y_1154_, v_tag_1205_};
return _res;
}
}
else
{
lean_object* v___y_1206_; uint8_t v___y_1207_; 
lean_inc_ref(v_e_1124_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1124_, v_a_1129_);
v___y_1206_ = _res.v0;
v___y_1207_ = _res.v1;
}
if (v___y_1207_ == 0)
{
lean_object* v___x_1208_; uint8_t v___x_1209_; 
v___x_1208_ = l_Lean_Expr_cleanupAnnotations(v___y_1206_);
lean_dec(v___y_1206_);
v___x_1209_ = l_Lean_Expr_isApp(v___x_1208_);
if (v___x_1209_ == 0)
{
lean_object* v___x_1210_; lean_object* v___x_1211_; 
lean_dec_ref(v___x_1208_);
lean_dec_ref(v_e_1124_);
v___x_1210_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1210_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1211_, 0, _res.v0);
}
v___y_1134_ = v___x_1211_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1212_; uint8_t v___x_1213_; 
v___x_1212_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1208_);
v___x_1213_ = l_Lean_Expr_isApp(v___x_1212_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_dec_ref(v___x_1212_);
lean_dec_ref(v___x_1208_);
lean_dec_ref(v_e_1124_);
v___x_1214_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1214_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1215_, 0, _res.v0);
}
v___y_1134_ = v___x_1215_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1216_; uint8_t v___x_1217_; 
v___x_1216_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1212_);
v___x_1217_ = l_Lean_Expr_isApp(v___x_1216_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
lean_dec_ref(v___x_1216_);
lean_dec_ref(v___x_1212_);
lean_dec_ref(v___x_1208_);
lean_dec_ref(v_e_1124_);
v___x_1218_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1218_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1219_, 0, _res.v0);
}
v___y_1134_ = v___x_1219_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1220_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1216_);
lean_dec_ref(v___x_1216_);
v___x_1221_ = ((lean_object*)(l_reduceCtorEq___closed__1));
v___x_1222_ = l_Lean_Expr_isConstOf(v___x_1220_, v___x_1221_);
lean_dec_ref(v___x_1220_);
if (v___x_1222_ == 0)
{
lean_object* v___x_1223_; lean_object* v___x_1224_; 
lean_dec_ref(v___x_1212_);
lean_dec_ref(v___x_1208_);
lean_dec_ref(v_e_1124_);
v___x_1223_ = lean_box(0);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__1(v___x_1223_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1224_, 0, _res.v0);
}
v___y_1134_ = v___x_1224_;
goto v___jp_1133_;
}
else
{
lean_object* v_arg_1225_; lean_object* v_arg_1226_; lean_object* v___y_1227_; uint8_t v___y_1228_; 
v_arg_1225_ = lean_ctor_get(v___x_1208_, 1);
lean_inc_ref(v_arg_1225_);
lean_dec_ref(v___x_1208_);
v_arg_1226_ = lean_ctor_get(v___x_1212_, 1);
lean_inc_ref(v_arg_1226_);
lean_dec_ref(v___x_1212_);
{
struct lean_results_1 _res = l_Lean_Meta_constructorApp_x27_x3f(v_arg_1226_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
if (v___y_1228_ == 0)
{
lean_object* v___y_1229_; uint8_t v___y_1230_; 
{
struct lean_results_1 _res = l_Lean_Meta_constructorApp_x27_x3f(v_arg_1225_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1229_ = _res.v0;
v___y_1230_ = _res.v1;
}
if (v___y_1230_ == 0)
{
if (lean_obj_tag(v___y_1227_) == 1)
{
if (lean_obj_tag(v___y_1229_) == 1)
{
lean_object* v_val_1231_; lean_object* v_val_1232_; lean_object* v_fst_1233_; lean_object* v_fst_1234_; lean_object* v_toConstantVal_1235_; lean_object* v_induct_1236_; lean_object* v___y_1237_; uint8_t v___y_1238_; 
v_val_1231_ = lean_ctor_get(v___y_1227_, 0);
lean_inc(v_val_1231_);
lean_dec_ref_known(v___y_1227_, 1);
v_val_1232_ = lean_ctor_get(v___y_1229_, 0);
lean_inc(v_val_1232_);
lean_dec_ref_known(v___y_1229_, 1);
v_fst_1233_ = lean_ctor_get(v_val_1231_, 0);
lean_inc(v_fst_1233_);
lean_dec(v_val_1231_);
v_fst_1234_ = lean_ctor_get(v_val_1232_, 0);
lean_inc(v_fst_1234_);
lean_dec(v_val_1232_);
v_toConstantVal_1235_ = lean_ctor_get(v_fst_1233_, 0);
lean_inc_ref(v_toConstantVal_1235_);
v_induct_1236_ = lean_ctor_get(v_fst_1233_, 1);
lean_inc(v_induct_1236_);
lean_dec(v_fst_1233_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00reduceCtorEq_spec__0(v_induct_1236_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1237_ = _res.v0;
v___y_1238_ = _res.v1;
}
if (v___y_1238_ == 0)
{
lean_object* v_toConstantVal_1242_; lean_object* v_name_1243_; lean_object* v_name_1244_; uint8_t v___x_1245_; 
v_toConstantVal_1242_ = lean_ctor_get(v_fst_1234_, 0);
lean_inc_ref(v_toConstantVal_1242_);
lean_dec(v_fst_1234_);
v_name_1243_ = lean_ctor_get(v_toConstantVal_1235_, 0);
lean_inc(v_name_1243_);
lean_dec_ref(v_toConstantVal_1235_);
v_name_1244_ = lean_ctor_get(v_toConstantVal_1242_, 0);
lean_inc(v_name_1244_);
lean_dec_ref(v_toConstantVal_1242_);
v___x_1245_ = lean_name_eq(v_name_1243_, v_name_1244_);
lean_dec(v_name_1244_);
lean_dec(v_name_1243_);
if (v___x_1245_ == 0)
{
uint8_t v___x_1246_; 
v___x_1246_ = lean_unbox(v___y_1237_);
lean_dec(v___y_1237_);
if (v___x_1246_ == 0)
{
lean_dec_ref(v_e_1124_);
goto v___jp_1239_;
}
else
{
lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___f_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v___x_1247_ = lean_box(v___x_1222_);
v___x_1248_ = lean_box(v___x_1245_);
v___f_1249_ = lean_alloc_closure((void*)(l_reduceCtorEq___lam__2___boxed), 11, 2);
lean_closure_set(v___f_1249_, 0, v___x_1247_);
lean_closure_set(v___f_1249_, 1, v___x_1248_);
v___x_1250_ = ((lean_object*)(l_reduceCtorEq___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg(v___x_1250_, v_e_1124_, v___f_1249_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1251_, 0, _res.v0);
}
v___y_1134_ = v___x_1251_;
goto v___jp_1133_;
}
}
else
{
lean_dec(v___y_1237_);
lean_dec_ref(v_e_1124_);
goto v___jp_1239_;
}
v___jp_1239_:
{
lean_object* v___x_1240_; uint8_t v_tag_1241_; 
v___x_1240_ = ((lean_object*)(l_reduceIte___closed__0));
v_tag_1241_ = 0;
struct lean_results_1 _res = {v___x_1240_, v_tag_1241_};
return _res;
}
}
else
{
uint8_t v_tag_1252_; 
lean_dec_ref(v_toConstantVal_1235_);
lean_dec(v_fst_1234_);
lean_dec_ref(v_e_1124_);
v_tag_1252_ = 1;
struct lean_results_1 _res = {v___y_1237_, v_tag_1252_};
return _res;
}
}
else
{
lean_object* v___x_1253_; 
lean_dec_ref(v_e_1124_);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__0(v___y_1227_, v___y_1229_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1253_, 0, _res.v0);
}
lean_dec(v___y_1229_);
lean_dec_ref_known(v___y_1227_, 1);
v___y_1134_ = v___x_1253_;
goto v___jp_1133_;
}
}
else
{
lean_object* v___x_1254_; 
lean_dec_ref(v_e_1124_);
{
struct lean_results_1 _res = l_reduceCtorEq___lam__0(v___y_1227_, v___y_1229_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___x_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1254_, 0, _res.v0);
}
lean_dec(v___y_1229_);
lean_dec(v___y_1227_);
v___y_1134_ = v___x_1254_;
goto v___jp_1133_;
}
}
else
{
uint8_t v_tag_1255_; 
lean_dec(v___y_1227_);
lean_dec_ref(v_e_1124_);
v_tag_1255_ = 1;
struct lean_results_1 _res = {v___y_1229_, v_tag_1255_};
return _res;
}
}
else
{
uint8_t v_tag_1256_; 
lean_dec_ref(v_arg_1225_);
lean_dec_ref(v_e_1124_);
v_tag_1256_ = 1;
struct lean_results_1 _res = {v___y_1227_, v_tag_1256_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1257_; 
lean_dec_ref(v_e_1124_);
v_tag_1257_ = 1;
struct lean_results_1 _res = {v___y_1206_, v_tag_1257_};
return _res;
}
}
v___jp_1133_:
{
if (lean_ptr_tag(v___y_1134_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1134_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1134_);
lean_dec_ref(v___y_1134_);
return _res;
}
else
{
lean_object* v_a_1135_; uint8_t v_tag_1136_; 
v_a_1135_ = lean_ctor_get(v___y_1134_, 0);
lean_inc(v_a_1135_);
lean_dec_ref_known(v___y_1134_, 1);
v_tag_1136_ = 1;
struct lean_results_1 _res = {v_a_1135_, v_tag_1136_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_reduceCtorEq___boxed(lean_object* v_e_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_){
_start:
{
lean_object* v_res_1267_; 
{
struct lean_results_1 _res = l_reduceCtorEq(v_e_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_);
v_res_1267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1267_, 0, _res.v0);
}
lean_dec(v_a_1265_);
lean_dec_ref(v_a_1264_);
lean_dec(v_a_1263_);
lean_dec_ref(v_a_1262_);
lean_dec(v_a_1261_);
lean_dec_ref(v_a_1260_);
lean_dec(v_a_1259_);
return v_res_1267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2(lean_object* v_00_u03b1_1268_, lean_object* v_name_1269_, uint8_t v_bi_1270_, lean_object* v_type_1271_, lean_object* v_k_1272_, uint8_t v_kind_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___redArg(v_name_1269_, v_bi_1270_, v_type_1271_, v_k_1272_, v_kind_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1284_, lean_object* v_name_1285_, lean_object* v_bi_1286_, lean_object* v_type_1287_, lean_object* v_k_1288_, lean_object* v_kind_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
uint8_t v_bi_boxed_1298_; uint8_t v_kind_boxed_1299_; lean_object* v_res_1300_; 
v_bi_boxed_1298_ = lean_unbox(v_bi_1286_);
v_kind_boxed_1299_ = lean_unbox(v_kind_1289_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1_spec__2(v_00_u03b1_1284_, v_name_1285_, v_bi_boxed_1298_, v_type_1287_, v_k_1288_, v_kind_boxed_1299_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
lean_dec(v___y_1290_);
return v_res_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1(lean_object* v_00_u03b1_1301_, lean_object* v_name_1302_, lean_object* v_type_1303_, lean_object* v_k_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___redArg(v_name_1302_, v_type_1303_, v_k_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1___boxed(lean_object* v_00_u03b1_1315_, lean_object* v_name_1316_, lean_object* v_type_1317_, lean_object* v_k_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00reduceCtorEq_spec__1(v_00_u03b1_1315_, v_name_1316_, v_type_1317_, v_k_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1328_, lean_object* v_constName_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___redArg(v_constName_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1340_, lean_object* v_constName_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v_res_1350_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1(v_00_u03b1_1340_, v_constName_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_);
v_res_1350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1350_, 0, _res.v0);
}
lean_dec(v___y_1348_);
lean_dec_ref(v___y_1347_);
lean_dec(v___y_1346_);
lean_dec_ref(v___y_1345_);
lean_dec(v___y_1344_);
lean_dec_ref(v___y_1343_);
lean_dec(v___y_1342_);
return v_res_1350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_1351_, lean_object* v_ref_1352_, lean_object* v_constName_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1352_, v_constName_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1364_, lean_object* v_ref_1365_, lean_object* v_constName_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_1364_, v_ref_1365_, v_constName_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec(v___y_1371_);
lean_dec_ref(v___y_1370_);
lean_dec(v___y_1369_);
lean_dec_ref(v___y_1368_);
lean_dec(v___y_1367_);
lean_dec(v_ref_1365_);
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5(lean_object* v_00_u03b1_1376_, lean_object* v_ref_1377_, lean_object* v_msg_1378_, lean_object* v_declHint_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___redArg(v_ref_1377_, v_msg_1378_, v_declHint_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5___boxed(lean_object* v_00_u03b1_1390_, lean_object* v_ref_1391_, lean_object* v_msg_1392_, lean_object* v_declHint_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v_res_1402_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5(v_00_u03b1_1390_, v_ref_1391_, v_msg_1392_, v_declHint_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
v_res_1402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1402_, 0, _res.v0);
}
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec(v_ref_1391_);
return v_res_1402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7(lean_object* v_msg_1403_, lean_object* v_declHint_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1403_, v_declHint_1404_, v___y_1411_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7___boxed(lean_object* v_msg_1415_, lean_object* v_declHint_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v_res_1425_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6_spec__7(v_msg_1415_, v_declHint_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v_res_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1425_, 0, _res.v0);
}
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
return v_res_1425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7(lean_object* v_00_u03b1_1426_, lean_object* v_ref_1427_, lean_object* v_msg_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___redArg(v_ref_1427_, v_msg_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1439_, lean_object* v_ref_1440_, lean_object* v_msg_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7(v_00_u03b1_1439_, v_ref_1440_, v_msg_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
v_res_1450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1450_, 0, _res.v0);
}
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec(v_ref_1440_);
return v_res_1450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9(lean_object* v_00_u03b1_1451_, lean_object* v_msg_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_1452_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1463_, lean_object* v_msg_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
lean_object* v_res_1473_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00reduceCtorEq_spec__0_spec__0_spec__1_spec__4_spec__5_spec__7_spec__9(v_00_u03b1_1463_, v_msg_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
v_res_1473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1473_, 0, _res.v0);
}
lean_dec(v___y_1471_);
lean_dec_ref(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
lean_dec(v___y_1465_);
return v_res_1473_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1489_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_));
v___x_1490_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_));
v___x_1491_ = lean_alloc_closure((void*)(l_reduceCtorEq___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_1489_, v___x_1490_, v___x_1491_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23____boxed(lean_object* v_a_1494_){
_start:
{
lean_object* v_res_1495_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_();
v_res_1495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1495_, 0, _res.v0);
}
return v_res_1495_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_(void){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1496_ = lean_alloc_closure((void*)(l_reduceCtorEq___boxed), 9, 0);
v___x_1497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; 
v___x_1499_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_));
v___x_1500_ = 1;
v___x_1501_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1499_, v___x_1500_, v___x_1501_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25____boxed(lean_object* v_a_1504_){
_start:
{
lean_object* v_res_1505_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_();
v_res_1505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1505_, 0, _res.v0);
}
return v_res_1505_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_1507_; uint8_t v___x_1508_; lean_object* v___x_1509_; 
v___x_1507_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23_));
v___x_1508_ = 1;
v___x_1509_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1507_, v___x_1508_, v___x_1509_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_27____boxed(lean_object* v_a_1512_){
_start:
{
lean_object* v_res_1513_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_27_();
v_res_1513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1513_, 0, _res.v0);
}
return v_res_1513_;
}
}
lean_object* runtime_initialize_Init_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceIte_declare__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceIte___regBuiltin_reduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3740862664____hygCtx___hyg_26____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceDIte_declare__10_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceDIte___regBuiltin_reduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_3607572908____hygCtx___hyg_26____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceIte_declare__15_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceIte___regBuiltin_dreduceIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_4172960257____hygCtx___hyg_26____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_dreduceDIte_declare__20_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__dreduceDIte___regBuiltin_dreduceDIte_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_2523473668____hygCtx___hyg_26____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0____regBuiltin_reduceCtorEq_declare__25_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_0__reduceCtorEq___regBuiltin_reduceCtorEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core_38867666____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Core(builtin);
}
#ifdef __cplusplus
}
#endif
