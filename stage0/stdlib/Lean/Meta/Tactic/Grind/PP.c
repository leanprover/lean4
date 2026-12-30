// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.PP
// Imports: public import Lean.Meta.Tactic.Grind.Types public import Lean.Meta.Sym.Arith.Types import Init.Grind.Util import Init.Grind.Injective import Init.Grind.PP import Lean.Meta.Tactic.Grind.Arith.CommRing.PP import Lean.Meta.Tactic.Grind.Arith.Linear.PP import Lean.Meta.Tactic.Grind.AC.PP import Lean.Meta.Tactic.Grind.CastLike import Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Meta_Grind_Goal_getENode_x3f(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_ringStepsReached(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Meta_Grind_SplitSource_toMessageData(lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isCastLikeApp(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Meta_Grind_isCastLikeDeclName(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Meta_isMatcherCore(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_Grind_grind_debug;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getTarget_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getEqcs(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_ppPattern(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Meta_Grind_Origin_pp(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_quoteIfArithTerm(lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_pp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_pp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_AC_pp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "node_def"};
static const lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__2_value),LEAN_SCALAR_PTR_LITERAL(187, 136, 159, 149, 215, 39, 162, 121)}};
static const lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__4_value)}};
static const lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_Goal_ppENodeRef___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__5_value)}};
static const lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_ppENodeRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppENodeRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppENodeRef___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppENodeRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppENodeRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__1_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ↝ "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ", [ctor]"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__5_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", [val]"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__8_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ↦ "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__0_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__1_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__3_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__3_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__4_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__4_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__5_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__6 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__6_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__6_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__7 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__7_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__7_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__8 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__8_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__9 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__9_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__9_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__10 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__10_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__10_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__11 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Goal_ppState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Goal:"};
static const lean_object* l_Lean_Meta_Grind_Goal_ppState___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Goal_ppState___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Goal_ppState___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Goal_ppState___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_ppState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_ppState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_ppGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_Grind_ppGoals___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_ppGoals___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_ppGoals___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0 = (const lean_object*)&l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_ppExprArray_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_ppExprArray_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppExprArray(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppExprArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "nestedDecidable"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 76, 105, 85, 179, 183, 200, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "leftInv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Goal_ppENodeRef___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__2_value),LEAN_SCALAR_PTR_LITERAL(125, 193, 128, 144, 122, 197, 27, 63)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__4_value),LEAN_SCALAR_PTR_LITERAL(179, 194, 82, 68, 109, 146, 236, 67)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__5_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_instInhabitedResult_default;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_instInhabitedResult;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__7_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__9_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__10_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__12_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__13_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__15_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__16_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__18_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__19_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__21_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__23_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__22_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__23_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isSupportApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isSupportApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ppEqc_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_ppEqc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "eqc"};
static const lean_object* l_Lean_Meta_Grind_ppEqc___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEqc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 40, 20, 175, 160, 100, 35, 190)}};
static const lean_object* l_Lean_Meta_Grind_ppEqc___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEqc___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Grind_ppEqc___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_ppEqc___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Meta_Grind_ppEqc___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEqc___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__3_value)}};
static const lean_object* l_Lean_Meta_Grind_ppEqc___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEqc___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__4_value)}};
static const lean_object* l_Lean_Meta_Grind_ppEqc___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEqc___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 8}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__5_value),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_Grind_ppEqc___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppEqc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__4(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "False propositions"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "prop"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(56, 247, 67, 203, 121, 106, 5, 21)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "True propositions"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_ppEqc___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Equivalence classes"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0_value),((lean_object*)&l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__5_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "others"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__8_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "thm"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(144, 106, 229, 125, 19, 158, 75, 156)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_ppEMatchTheorems___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ematch"};
static const lean_object* l_Lean_Meta_Grind_ppEMatchTheorems___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEMatchTheorems___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 93, 194, 130, 184, 168, 50, 248)}};
static const lean_object* l_Lean_Meta_Grind_ppEMatchTheorems___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_ppEMatchTheorems___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "E-matching patterns"};
static const lean_object* l_Lean_Meta_Grind_ppEMatchTheorems___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEMatchTheorems___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__2_value)}};
static const lean_object* l_Lean_Meta_Grind_ppEMatchTheorems___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_ppEMatchTheorems___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__3_value)}};
static const lean_object* l_Lean_Meta_Grind_ppEMatchTheorems___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_ppEMatchTheorems___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppEMatchTheorems(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppEMatchTheorems___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assign"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 147, 101, 187, 172, 93, 80, 64)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cutsat"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(113, 214, 139, 23, 110, 35, 174, 214)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Assignment satisfying linear constraints"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__3_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__4_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCutsat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCutsat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppLinarith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppLinarith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppAC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppAC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`("};
static const lean_object* l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__1;
static const lean_string_object l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ")`"};
static const lean_object* l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ThresholdReached_toConfigItem(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "liaSteps"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "number of steps performed by the `lia` solver"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ringSteps"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "number of ring steps"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "gen"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "term generation"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "branches"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "number of branches created by case-splits"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__7_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "number of E-matching rounds"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extInstances"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__9_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "number of extensionality theorem instances"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__10_value;
static const lean_array_object l_Lean_Meta_Grind_getThresholdsReached___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__11_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instances"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__12_value;
static const lean_string_object l_Lean_Meta_Grind_getThresholdsReached___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "number of instances generated by E-matching"};
static const lean_object* l_Lean_Meta_Grind_getThresholdsReached___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_getThresholdsReached___closed__13_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getThresholdsReached(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getThresholdsReached___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "limit"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(202, 254, 210, 223, 64, 235, 83, 93)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "maximum "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = " has been reached, threshold: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__5;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "limits"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 8, 45, 24, 251, 175, 249, 106)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Thresholds reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__3_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cases"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 93, 203, 178, 149, 199, 118, 190)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__3_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__4;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__5;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "]: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__6 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__7;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "source: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__8 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__8_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__9;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Case analyses"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "facts"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 104, 51, 228, 98, 188, 251, 80)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Asserted facts"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "skipped"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(42, 251, 151, 189, 86, 223, 90, 137)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "Irrelevant facts skipped, use `-filterFacts` to process them"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_goalDiagToMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_goalDiagToMessageData___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_goalDiagToMessageData___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_goalDiagToMessageData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_goalDiagToMessageData___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_object* l_Lean_Meta_Grind_goalDiagToMessageData___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_goalDiagToMessageData___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_goalDiagToMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 24, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_goalDiagToMessageData___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_ppGoals___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Grind_goalDiagToMessageData___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_goalDiagToMessageData___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_goalDiagToMessageData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_goalDiagToMessageData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Meta_Grind_goalToMessageData_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Meta_Grind_goalToMessageData_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Goal diagnostics"};
static const lean_object* l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_goalToMessageData___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_goalToMessageData___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_goalToMessageData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_goalToMessageData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_ppENodeRef(lean_object* v_goal_13_, lean_object* v_e_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = l_Lean_Meta_Grind_Goal_getENode_x3f(v_goal_13_, v_e_14_);
if (lean_obj_tag(v___x_20_) == 1)
{
lean_object* v_val_21_; lean_object* v___x_22_; 
v_val_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_val_21_);
lean_dec_ref_known(v___x_20_, 1);
lean_inc_ref(v_e_14_);
v___x_22_ = lean_infer_type(v_e_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v___y_24_; uint8_t v___y_25_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc_n(v_a_23_, 2);
lean_dec_ref_known(v___x_22_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_23_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
v___y_24_ = _res.v0;
v___y_25_ = _res.v1;
}
if (v___y_25_ == 0)
{
lean_object* v_idx_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v_tag_34_; 
v_idx_26_ = lean_ctor_get(v_val_21_, 7);
lean_inc(v_idx_26_);
lean_dec(v_val_21_);
v___x_27_ = ((lean_object*)(l_Lean_Meta_Grind_Goal_ppENodeRef___closed__3));
v___x_28_ = lean_box(0);
v___x_29_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_29_, 0, v___y_24_);
lean_ctor_set(v___x_29_, 1, v___x_28_);
v___x_30_ = l_Lean_mkConst(v___x_27_, v___x_29_);
v___x_31_ = l_Lean_mkNatLit(v_idx_26_);
v___x_32_ = l_Lean_mkApp3(v___x_30_, v___x_31_, v_a_23_, v_e_14_);
v___x_33_ = l_Lean_MessageData_ofExpr(v___x_32_);
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
else
{
uint8_t v_tag_35_; 
lean_dec(v_a_23_);
lean_dec(v_val_21_);
lean_dec_ref(v_e_14_);
v_tag_35_ = 1;
struct lean_results_1 _res = {v___y_24_, v_tag_35_};
return _res;
}
}
else
{
lean_object* v_a_36_; uint8_t v_tag_37_; 
lean_dec(v_val_21_);
lean_dec_ref(v_e_14_);
v_a_36_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_36_);
lean_dec_ref_known(v___x_22_, 1);
v_tag_37_ = 1;
struct lean_results_1 _res = {v_a_36_, v_tag_37_};
return _res;
}
}
else
{
lean_object* v___x_38_; uint8_t v_tag_39_; 
lean_dec(v___x_20_);
lean_dec_ref(v_e_14_);
v___x_38_ = ((lean_object*)(l_Lean_Meta_Grind_Goal_ppENodeRef___closed__6));
v_tag_39_ = 0;
struct lean_results_1 _res = {v___x_38_, v_tag_39_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_ppENodeRef___boxed(lean_object* v_goal_40_, lean_object* v_e_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v_goal_40_, v_e_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec_ref(v_goal_40_);
return v_res_47_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppENodeRef___redArg(lean_object* v_e_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
lean_object* v___x_55_; lean_object* v___y_56_; uint8_t v___y_57_; 
v___x_55_ = lean_st_ref_get(v_a_49_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v___x_55_, v_e_48_, v_a_50_, v_a_51_, v_a_52_, v_a_53_);
v___y_56_ = _res.v0;
v___y_57_ = _res.v1;
}
lean_dec(v___x_55_);
struct lean_results_1 _res = {v___y_56_, v___y_57_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppENodeRef___redArg___boxed(lean_object* v_e_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v_e_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppENodeRef(lean_object* v_e_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
return l_Lean_Meta_Grind_ppENodeRef___redArg(v_e_66_, v_a_67_, v_a_73_, v_a_74_, v_a_75_, v_a_76_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppENodeRef___boxed(lean_object* v_e_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef(v_e_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec(v_a_81_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0(lean_object* v_goal_98_, lean_object* v_as_99_, size_t v_sz_100_, size_t v_i_101_, lean_object* v_b_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
uint8_t v___x_108_; 
v___x_108_ = lean_usize_dec_lt(v_i_101_, v_sz_100_);
if (v___x_108_ == 0)
{
uint8_t v_tag_109_; 
v_tag_109_ = 0;
struct lean_results_1 _res = {v_b_102_, v_tag_109_};
return _res;
}
else
{
lean_object* v_a_110_; lean_object* v___y_111_; uint8_t v___y_112_; 
v_a_110_ = lean_array_uget_borrowed(v_as_99_, v_i_101_);
lean_inc(v_a_110_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v_goal_98_, v_a_110_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; size_t v___x_116_; size_t v___x_117_; 
v___x_113_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__2));
v___x_114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_114_, 0, v_b_102_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
v___x_115_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v___y_111_);
v___x_116_ = ((size_t)1ULL);
v___x_117_ = lean_usize_add(v_i_101_, v___x_116_);
v_i_101_ = v___x_117_;
v_b_102_ = v___x_115_;
goto _start;
}
else
{
lean_dec_ref(v_b_102_);
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___boxed(lean_object* v_goal_120_, lean_object* v_as_121_, lean_object* v_sz_122_, lean_object* v_i_123_, lean_object* v_b_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
size_t v_sz_boxed_130_; size_t v_i_boxed_131_; lean_object* v_res_132_; 
v_sz_boxed_130_ = lean_unbox_usize(v_sz_122_);
lean_dec(v_sz_122_);
v_i_boxed_131_ = lean_unbox_usize(v_i_123_);
lean_dec(v_i_123_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0(v_goal_120_, v_as_121_, v_sz_boxed_130_, v_i_boxed_131_, v_b_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_);
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec_ref(v_as_121_);
lean_dec_ref(v_goal_120_);
return v_res_132_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue(lean_object* v_goal_133_, lean_object* v_e_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
lean_object* v___y_140_; uint8_t v___y_141_; 
lean_inc_ref(v_e_134_);
{
struct lean_results_1 _res = l_Lean_Meta_isLitValue(v_e_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
uint8_t v___x_148_; 
v___x_148_ = l_Lean_Expr_isApp(v_e_134_);
if (v___x_148_ == 0)
{
lean_dec(v___y_140_);
goto v___jp_142_;
}
else
{
uint8_t v___x_149_; 
v___x_149_ = lean_unbox(v___y_140_);
lean_dec(v___y_140_);
if (v___x_149_ == 0)
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v_r_154_; lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v___y_157_; lean_object* v___y_158_; uint8_t v___x_163_; 
v___x_150_ = l_Lean_Expr_getAppFn(v_e_134_);
v___x_151_ = l_Lean_Expr_getAppNumArgs(v_e_134_);
v___x_152_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_151_, v_e_134_);
lean_dec_ref(v_e_134_);
lean_dec(v___x_151_);
v___x_163_ = l_Lean_Expr_isConst(v___x_150_);
if (v___x_163_ == 0)
{
lean_object* v___y_164_; uint8_t v___y_165_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v_goal_133_, v___x_150_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
v___y_164_ = _res.v0;
v___y_165_ = _res.v1;
}
if (v___y_165_ == 0)
{
v_r_154_ = v___y_164_;
v___y_155_ = v_a_135_;
v___y_156_ = v_a_136_;
v___y_157_ = v_a_137_;
v___y_158_ = v_a_138_;
goto v___jp_153_;
}
else
{
lean_dec_ref(v___x_152_);
struct lean_results_1 _res = {v___y_164_, v___y_165_};
return _res;
}
}
else
{
lean_object* v___x_166_; 
v___x_166_ = l_Lean_MessageData_ofExpr(v___x_150_);
v_r_154_ = v___x_166_;
v___y_155_ = v_a_135_;
v___y_156_ = v_a_136_;
v___y_157_ = v_a_137_;
v___y_158_ = v_a_138_;
goto v___jp_153_;
}
v___jp_153_:
{
size_t v_sz_159_; size_t v___x_160_; lean_object* v___y_161_; uint8_t v___y_162_; 
v_sz_159_ = lean_array_size(v___x_152_);
v___x_160_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0(v_goal_133_, v___x_152_, v_sz_159_, v___x_160_, v_r_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v___y_161_ = _res.v0;
v___y_162_ = _res.v1;
}
lean_dec_ref(v___x_152_);
struct lean_results_1 _res = {v___y_161_, v___y_162_};
return _res;
}
}
else
{
goto v___jp_142_;
}
}
v___jp_142_:
{
lean_object* v___y_143_; uint8_t v___y_144_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_e_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
lean_object* v___x_145_; uint8_t v_tag_146_; 
v___x_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_145_, 0, v___y_143_);
v_tag_146_ = 0;
struct lean_results_1 _res = {v___x_145_, v_tag_146_};
return _res;
}
else
{
uint8_t v_tag_147_; 
v_tag_147_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_147_};
return _res;
}
}
}
else
{
uint8_t v_tag_167_; 
lean_dec_ref(v_e_134_);
v_tag_167_ = 1;
struct lean_results_1 _res = {v___y_140_, v_tag_167_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue___boxed(lean_object* v_goal_168_, lean_object* v_e_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
lean_object* v_res_175_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue(v_goal_168_, v_e_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec_ref(v_goal_168_);
return v_res_175_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl_spec__0(lean_object* v_opts_176_, lean_object* v_opt_177_){
_start:
{
lean_object* v_name_178_; lean_object* v_defValue_179_; lean_object* v_map_180_; lean_object* v___x_181_; 
v_name_178_ = lean_ctor_get(v_opt_177_, 0);
v_defValue_179_ = lean_ctor_get(v_opt_177_, 1);
v_map_180_ = lean_ctor_get(v_opts_176_, 0);
v___x_181_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_180_, v_name_178_);
if (!lean_is_scalar(v___x_181_))
{
lean_object* v_val_183_; 
v_val_183_ = lean_ctor_get(v___x_181_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v___x_181_, 1);
if (lean_obj_tag(v_val_183_) == 1)
{
uint8_t v_v_184_; 
v_v_184_ = lean_ctor_get_uint8(v_val_183_, 0);
lean_dec_ref_known(v_val_183_, 0);
return v_v_184_;
}
else
{
uint8_t v___x_185_; 
lean_dec(v_val_183_);
v___x_185_ = lean_unbox(v_defValue_179_);
return v___x_185_;
}
}
else
{
uint8_t v___x_182_; 
v___x_182_ = lean_unbox(v_defValue_179_);
return v___x_182_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl_spec__0___boxed(lean_object* v_opts_186_, lean_object* v_opt_187_){
_start:
{
uint8_t v_res_188_; lean_object* v_r_189_; 
v_res_188_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl_spec__0(v_opts_186_, v_opt_187_);
lean_dec_ref(v_opt_187_);
lean_dec_ref(v_opts_186_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__1(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__0));
v___x_192_ = l_Lean_stringToMessageData(v___x_191_);
return v___x_192_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3(void){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_194_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__2));
v___x_195_ = l_Lean_stringToMessageData(v___x_194_);
return v___x_195_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__11(void){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_207_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__10));
v___x_208_ = l_Lean_stringToMessageData(v___x_207_);
return v___x_208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl(lean_object* v_goal_209_, lean_object* v_e_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_r_217_; lean_object* v___y_218_; lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_235_; uint8_t v___y_236_; 
lean_inc_ref(v_e_210_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v_goal_209_, v_e_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_235_ = _res.v0;
v___y_236_ = _res.v1;
}
if (v___y_236_ == 0)
{
lean_object* v___y_237_; uint8_t v___y_238_; 
lean_inc_ref(v_e_210_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue(v_goal_209_, v_e_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
if (v___y_238_ == 0)
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___y_242_; uint8_t v___y_243_; 
v___x_239_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3);
v___x_240_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_240_, 0, v___y_235_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
v___x_241_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
lean_ctor_set(v___x_241_, 1, v___y_237_);
lean_inc_ref(v_e_210_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_209_, v_e_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
if (v___y_243_ == 0)
{
lean_object* v_root_244_; uint8_t v_interpreted_245_; uint8_t v_ctor_246_; lean_object* v_r_248_; lean_object* v___y_249_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___y_252_; lean_object* v_r_256_; lean_object* v___y_257_; lean_object* v___y_258_; lean_object* v___y_259_; lean_object* v___y_260_; size_t v___x_263_; size_t v___x_264_; uint8_t v___x_265_; 
v_root_244_ = lean_ctor_get(v___y_242_, 2);
lean_inc_ref(v_root_244_);
v_interpreted_245_ = lean_ctor_get_uint8(v___y_242_, sizeof(void*)*12 + 1);
v_ctor_246_ = lean_ctor_get_uint8(v___y_242_, sizeof(void*)*12 + 2);
lean_dec(v___y_242_);
v___x_263_ = lean_ptr_addr(v_e_210_);
v___x_264_ = lean_ptr_addr(v_root_244_);
v___x_265_ = lean_usize_dec_eq(v___x_263_, v___x_264_);
if (v___x_265_ == 0)
{
lean_object* v___y_266_; uint8_t v___y_267_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v_goal_209_, v_root_244_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_268_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__11, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__11_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__11);
v___x_269_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
lean_ctor_set(v___x_269_, 1, v___y_266_);
v___x_270_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_241_);
lean_ctor_set(v___x_270_, 1, v___x_269_);
v_r_256_ = v___x_270_;
v___y_257_ = v_a_211_;
v___y_258_ = v_a_212_;
v___y_259_ = v_a_213_;
v___y_260_ = v_a_214_;
goto v___jp_255_;
}
else
{
lean_dec_ref_known(v___x_241_, 2);
lean_dec_ref(v_e_210_);
struct lean_results_1 _res = {v___y_266_, v___y_267_};
return _res;
}
}
else
{
lean_dec_ref(v_root_244_);
v_r_256_ = v___x_241_;
v___y_257_ = v_a_211_;
v___y_258_ = v_a_212_;
v___y_259_ = v_a_213_;
v___y_260_ = v_a_214_;
goto v___jp_255_;
}
v___jp_247_:
{
if (v_ctor_246_ == 0)
{
v_r_217_ = v_r_248_;
v___y_218_ = v___y_249_;
v___y_219_ = v___y_250_;
v___y_220_ = v___y_251_;
v___y_221_ = v___y_252_;
goto v___jp_216_;
}
else
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__6));
v___x_254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_254_, 0, v_r_248_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
v_r_217_ = v___x_254_;
v___y_218_ = v___y_249_;
v___y_219_ = v___y_250_;
v___y_220_ = v___y_251_;
v___y_221_ = v___y_252_;
goto v___jp_216_;
}
}
v___jp_255_:
{
if (v_interpreted_245_ == 0)
{
v_r_248_ = v_r_256_;
v___y_249_ = v___y_257_;
v___y_250_ = v___y_258_;
v___y_251_ = v___y_259_;
v___y_252_ = v___y_260_;
goto v___jp_247_;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_261_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__9));
v___x_262_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_262_, 0, v_r_256_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
v_r_248_ = v___x_262_;
v___y_249_ = v___y_257_;
v___y_250_ = v___y_258_;
v___y_251_ = v___y_259_;
v___y_252_ = v___y_260_;
goto v___jp_247_;
}
}
}
else
{
uint8_t v_tag_271_; 
lean_dec_ref_known(v___x_241_, 2);
lean_dec_ref(v_e_210_);
v_tag_271_ = 1;
struct lean_results_1 _res = {v___y_242_, v_tag_271_};
return _res;
}
}
else
{
lean_dec(v___y_235_);
lean_dec_ref(v_e_210_);
struct lean_results_1 _res = {v___y_237_, v___y_238_};
return _res;
}
}
else
{
lean_dec_ref(v_e_210_);
struct lean_results_1 _res = {v___y_235_, v___y_236_};
return _res;
}
v___jp_216_:
{
lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v___x_222_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_220_);
v___x_223_ = l_Lean_Meta_Grind_grind_debug;
v___x_224_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl_spec__0(v___x_222_, v___x_223_);
lean_dec_ref(v___x_222_);
if (v___x_224_ == 0)
{
uint8_t v_tag_225_; 
lean_dec_ref(v_e_210_);
v_tag_225_ = 0;
struct lean_results_1 _res = {v_r_217_, v_tag_225_};
return _res;
}
else
{
lean_object* v___x_226_; 
v___x_226_ = l_Lean_Meta_Grind_Goal_getTarget_x3f(v_goal_209_, v_e_210_);
lean_dec_ref(v_e_210_);
if (lean_obj_tag(v___x_226_) == 1)
{
lean_object* v_val_227_; lean_object* v___y_228_; uint8_t v___y_229_; 
v_val_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_val_227_);
lean_dec_ref_known(v___x_226_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v_goal_209_, v_val_227_, v___y_218_, v___y_219_, v___y_220_, v___y_221_);
v___y_228_ = _res.v0;
v___y_229_ = _res.v1;
}
if (v___y_229_ == 0)
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v_tag_233_; 
v___x_230_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__1, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__1);
v___x_231_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
lean_ctor_set(v___x_231_, 1, v___y_228_);
v___x_232_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_232_, 0, v_r_217_);
lean_ctor_set(v___x_232_, 1, v___x_231_);
v_tag_233_ = 0;
struct lean_results_1 _res = {v___x_232_, v_tag_233_};
return _res;
}
else
{
lean_dec_ref(v_r_217_);
struct lean_results_1 _res = {v___y_228_, v___y_229_};
return _res;
}
}
else
{
uint8_t v_tag_234_; 
lean_dec(v___x_226_);
v_tag_234_ = 0;
struct lean_results_1 _res = {v_r_217_, v_tag_234_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___boxed(lean_object* v_goal_272_, lean_object* v_e_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_){
_start:
{
lean_object* v_res_279_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl(v_goal_272_, v_e_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_);
v_res_279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_279_, 0, _res.v0);
}
lean_dec(v_a_277_);
lean_dec_ref(v_a_276_);
lean_dec(v_a_275_);
lean_dec_ref(v_a_274_);
lean_dec_ref(v_goal_272_);
return v_res_279_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__0(lean_object* v_goal_280_, lean_object* v_x_281_, lean_object* v_x_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_){
_start:
{
if (!lean_is_scalar(v_x_281_))
{
lean_object* v_head_290_; lean_object* v_tail_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_303_; 
v_head_290_ = lean_ctor_get(v_x_281_, 0);
v_tail_291_ = lean_ctor_get(v_x_281_, 1);
v_isSharedCheck_303_ = !lean_is_exclusive(v_x_281_);
if (v_isSharedCheck_303_ == 0)
{
v___x_293_ = v_x_281_;
v_isShared_294_ = v_isSharedCheck_303_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_tail_291_);
lean_inc(v_head_290_);
lean_dec(v_x_281_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_303_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___y_295_; uint8_t v___y_296_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppENodeRef(v_goal_280_, v_head_290_, v___y_283_, v___y_284_, v___y_285_, v___y_286_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
lean_object* v___x_298_; 
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 1, v_x_282_);
lean_ctor_set(v___x_293_, 0, v___y_295_);
v___x_298_ = v___x_293_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___y_295_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_x_282_);
v___x_298_ = v_reuseFailAlloc_301_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
v_x_281_ = v_tail_291_;
v_x_282_ = v___x_298_;
goto _start;
}
}
else
{
uint8_t v_tag_302_; 
lean_del_object(v___x_293_);
lean_dec(v_tail_291_);
lean_dec(v_x_282_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_302_};
return _res;
}
}
}
else
{
lean_object* v___x_288_; uint8_t v_tag_289_; 
v___x_288_ = l_List_reverse___redArg(v_x_282_);
v_tag_289_ = 0;
struct lean_results_1 _res = {v___x_288_, v_tag_289_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__0___boxed(lean_object* v_goal_304_, lean_object* v_x_305_, lean_object* v_x_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__0(v_goal_304_, v_x_305_, v_x_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec_ref(v_goal_304_);
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg(lean_object* v_goal_333_, lean_object* v_as_x27_334_, lean_object* v_b_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
if (!lean_is_scalar(v_as_x27_334_))
{
lean_object* v_head_342_; lean_object* v_tail_343_; lean_object* v___x_344_; lean_object* v___x_345_; uint8_t v___x_346_; 
v_head_342_ = lean_ctor_get(v_as_x27_334_, 0);
v_tail_343_ = lean_ctor_get(v_as_x27_334_, 1);
v___x_344_ = lean_unsigned_to_nat(1u);
v___x_345_ = l_List_lengthTR___redArg(v_head_342_);
v___x_346_ = lean_nat_dec_lt(v___x_344_, v___x_345_);
lean_dec(v___x_345_);
if (v___x_346_ == 0)
{
v_as_x27_334_ = v_tail_343_;
goto _start;
}
else
{
lean_object* v___x_349_; lean_object* v___y_350_; uint8_t v___y_351_; 
v___x_349_ = lean_box(0);
lean_inc(v_head_342_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__0(v_goal_333_, v_head_342_, v___x_349_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_352_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2));
v___x_353_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_353_, 0, v_b_335_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
v___x_354_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__5));
v___x_355_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_353_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
v___x_356_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__8));
v___x_357_ = l_Lean_MessageData_joinSep(v___y_350_, v___x_356_);
v___x_358_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_355_);
lean_ctor_set(v___x_358_, 1, v___x_357_);
v___x_359_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__11));
v___x_360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_360_, 0, v___x_358_);
lean_ctor_set(v___x_360_, 1, v___x_359_);
v_as_x27_334_ = v_tail_343_;
v_b_335_ = v___x_360_;
goto _start;
}
else
{
uint8_t v_tag_363_; 
lean_dec_ref(v_b_335_);
v_tag_363_ = 1;
struct lean_results_1 _res = {v___y_350_, v_tag_363_};
return _res;
}
}
}
else
{
uint8_t v_tag_341_; 
v_tag_341_ = 0;
struct lean_results_1 _res = {v_b_335_, v_tag_341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___boxed(lean_object* v_goal_364_, lean_object* v_as_x27_365_, lean_object* v_b_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg(v_goal_364_, v_as_x27_365_, v_b_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v_as_x27_365_);
lean_dec_ref(v_goal_364_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3_spec__5(lean_object* v_goal_373_, lean_object* v_as_374_, size_t v_sz_375_, size_t v_i_376_, lean_object* v_b_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
uint8_t v___x_383_; 
v___x_383_ = lean_usize_dec_lt(v_i_376_, v_sz_375_);
if (v___x_383_ == 0)
{
uint8_t v_tag_384_; 
v_tag_384_ = 0;
struct lean_results_1 _res = {v_b_377_, v_tag_384_};
return _res;
}
else
{
lean_object* v_snd_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_408_; 
v_snd_385_ = lean_ctor_get(v_b_377_, 1);
v_isSharedCheck_408_ = !lean_is_exclusive(v_b_377_);
if (v_isSharedCheck_408_ == 0)
{
lean_object* v_unused_409_; 
v_unused_409_ = lean_ctor_get(v_b_377_, 0);
lean_dec(v_unused_409_);
v___x_387_ = v_b_377_;
v_isShared_388_ = v_isSharedCheck_408_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_snd_385_);
lean_dec(v_b_377_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_408_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_389_; lean_object* v_a_390_; lean_object* v___y_391_; uint8_t v___y_392_; 
v___x_389_ = lean_box(0);
v_a_390_ = lean_array_uget_borrowed(v_as_374_, v_i_376_);
lean_inc(v_a_390_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_373_, v_a_390_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
v___y_391_ = _res.v0;
v___y_392_ = _res.v1;
}
if (v___y_392_ == 0)
{
lean_object* v_self_393_; lean_object* v___y_394_; uint8_t v___y_395_; 
v_self_393_ = lean_ctor_get(v___y_391_, 0);
lean_inc_ref(v_self_393_);
lean_dec(v___y_391_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl(v_goal_373_, v_self_393_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
v___y_394_ = _res.v0;
v___y_395_ = _res.v1;
}
if (v___y_395_ == 0)
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_400_; 
v___x_396_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2));
v___x_397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_397_, 0, v_snd_385_);
lean_ctor_set(v___x_397_, 1, v___x_396_);
v___x_398_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
lean_ctor_set(v___x_398_, 1, v___y_394_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v___x_398_);
lean_ctor_set(v___x_387_, 0, v___x_389_);
v___x_400_ = v___x_387_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v___x_398_);
v___x_400_ = v_reuseFailAlloc_405_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
size_t v___x_401_; size_t v___x_402_; 
v___x_401_ = ((size_t)1ULL);
v___x_402_ = lean_usize_add(v_i_376_, v___x_401_);
v_i_376_ = v___x_402_;
v_b_377_ = v___x_400_;
goto _start;
}
}
else
{
uint8_t v_tag_406_; 
lean_del_object(v___x_387_);
lean_dec(v_snd_385_);
v_tag_406_ = 1;
struct lean_results_1 _res = {v___y_394_, v_tag_406_};
return _res;
}
}
else
{
uint8_t v_tag_407_; 
lean_del_object(v___x_387_);
lean_dec(v_snd_385_);
v_tag_407_ = 1;
struct lean_results_1 _res = {v___y_391_, v_tag_407_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_goal_410_, lean_object* v_as_411_, lean_object* v_sz_412_, lean_object* v_i_413_, lean_object* v_b_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
size_t v_sz_boxed_420_; size_t v_i_boxed_421_; lean_object* v_res_422_; 
v_sz_boxed_420_ = lean_unbox_usize(v_sz_412_);
lean_dec(v_sz_412_);
v_i_boxed_421_ = lean_unbox_usize(v_i_413_);
lean_dec(v_i_413_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3_spec__5(v_goal_410_, v_as_411_, v_sz_boxed_420_, v_i_boxed_421_, v_b_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
v_res_422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_422_, 0, _res.v0);
}
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec_ref(v_as_411_);
lean_dec_ref(v_goal_410_);
return v_res_422_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3(lean_object* v_goal_423_, lean_object* v_as_424_, size_t v_sz_425_, size_t v_i_426_, lean_object* v_b_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
uint8_t v___x_433_; 
v___x_433_ = lean_usize_dec_lt(v_i_426_, v_sz_425_);
if (v___x_433_ == 0)
{
uint8_t v_tag_434_; 
v_tag_434_ = 0;
struct lean_results_1 _res = {v_b_427_, v_tag_434_};
return _res;
}
else
{
lean_object* v_snd_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_458_; 
v_snd_435_ = lean_ctor_get(v_b_427_, 1);
v_isSharedCheck_458_ = !lean_is_exclusive(v_b_427_);
if (v_isSharedCheck_458_ == 0)
{
lean_object* v_unused_459_; 
v_unused_459_ = lean_ctor_get(v_b_427_, 0);
lean_dec(v_unused_459_);
v___x_437_ = v_b_427_;
v_isShared_438_ = v_isSharedCheck_458_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_snd_435_);
lean_dec(v_b_427_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_458_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_439_; lean_object* v_a_440_; lean_object* v___y_441_; uint8_t v___y_442_; 
v___x_439_ = lean_box(0);
v_a_440_ = lean_array_uget_borrowed(v_as_424_, v_i_426_);
lean_inc(v_a_440_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_423_, v_a_440_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
if (v___y_442_ == 0)
{
lean_object* v_self_443_; lean_object* v___y_444_; uint8_t v___y_445_; 
v_self_443_ = lean_ctor_get(v___y_441_, 0);
lean_inc_ref(v_self_443_);
lean_dec(v___y_441_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl(v_goal_423_, v_self_443_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
if (v___y_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_450_; 
v___x_446_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2));
v___x_447_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_447_, 0, v_snd_435_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
v___x_448_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
lean_ctor_set(v___x_448_, 1, v___y_444_);
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 1, v___x_448_);
lean_ctor_set(v___x_437_, 0, v___x_439_);
v___x_450_ = v___x_437_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v___x_448_);
v___x_450_ = v_reuseFailAlloc_455_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
size_t v___x_451_; size_t v___x_452_; 
v___x_451_ = ((size_t)1ULL);
v___x_452_ = lean_usize_add(v_i_426_, v___x_451_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3_spec__5(v_goal_423_, v_as_424_, v_sz_425_, v___x_452_, v___x_450_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
}
}
else
{
uint8_t v_tag_456_; 
lean_del_object(v___x_437_);
lean_dec(v_snd_435_);
v_tag_456_ = 1;
struct lean_results_1 _res = {v___y_444_, v_tag_456_};
return _res;
}
}
else
{
uint8_t v_tag_457_; 
lean_del_object(v___x_437_);
lean_dec(v_snd_435_);
v_tag_457_ = 1;
struct lean_results_1 _res = {v___y_441_, v_tag_457_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3___boxed(lean_object* v_goal_460_, lean_object* v_as_461_, lean_object* v_sz_462_, lean_object* v_i_463_, lean_object* v_b_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_){
_start:
{
size_t v_sz_boxed_470_; size_t v_i_boxed_471_; lean_object* v_res_472_; 
v_sz_boxed_470_ = lean_unbox_usize(v_sz_462_);
lean_dec(v_sz_462_);
v_i_boxed_471_ = lean_unbox_usize(v_i_463_);
lean_dec(v_i_463_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3(v_goal_460_, v_as_461_, v_sz_boxed_470_, v_i_boxed_471_, v_b_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
v_res_472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_472_, 0, _res.v0);
}
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec_ref(v_as_461_);
lean_dec_ref(v_goal_460_);
return v_res_472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1(lean_object* v_init_473_, lean_object* v_goal_474_, lean_object* v_n_475_, lean_object* v_b_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
if (lean_ptr_tag(v_n_475_) == 0)
{
lean_object* v_cs_482_; lean_object* v___x_483_; lean_object* v___x_484_; size_t v_sz_485_; size_t v___x_486_; lean_object* v___y_487_; uint8_t v___y_488_; 
v_cs_482_ = lean_ctor_get(v_n_475_, 0);
v___x_483_ = lean_box(0);
v___x_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_484_, 0, v___x_483_);
lean_ctor_set(v___x_484_, 1, v_b_476_);
v_sz_485_ = lean_array_size(v_cs_482_);
v___x_486_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__2(v_init_473_, v_goal_474_, v_cs_482_, v_sz_485_, v___x_486_, v___x_484_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
if (v___y_488_ == 0)
{
lean_object* v_fst_489_; 
v_fst_489_ = lean_ctor_get(v___y_487_, 0);
if (!lean_is_scalar(v_fst_489_))
{
lean_object* v_val_493_; uint8_t v_tag_494_; 
lean_inc_ref(v_fst_489_);
lean_dec(v___y_487_);
v_val_493_ = lean_ctor_get(v_fst_489_, 0);
lean_inc(v_val_493_);
lean_dec_ref_known(v_fst_489_, 1);
v_tag_494_ = 0;
struct lean_results_1 _res = {v_val_493_, v_tag_494_};
return _res;
}
else
{
lean_object* v_snd_490_; lean_object* v___x_491_; uint8_t v_tag_492_; 
v_snd_490_ = lean_ctor_get(v___y_487_, 1);
lean_inc(v_snd_490_);
lean_dec(v___y_487_);
v___x_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_491_, 0, v_snd_490_);
v_tag_492_ = 0;
struct lean_results_1 _res = {v___x_491_, v_tag_492_};
return _res;
}
}
else
{
uint8_t v_tag_495_; 
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_487_, v_tag_495_};
return _res;
}
}
else
{
lean_object* v_vs_496_; lean_object* v___x_497_; lean_object* v___x_498_; size_t v_sz_499_; size_t v___x_500_; lean_object* v___y_501_; uint8_t v___y_502_; 
v_vs_496_ = lean_ctor_get(v_n_475_, 0);
v___x_497_ = lean_box(0);
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
lean_ctor_set(v___x_498_, 1, v_b_476_);
v_sz_499_ = lean_array_size(v_vs_496_);
v___x_500_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__3(v_goal_474_, v_vs_496_, v_sz_499_, v___x_500_, v___x_498_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_501_ = _res.v0;
v___y_502_ = _res.v1;
}
if (v___y_502_ == 0)
{
lean_object* v_fst_503_; 
v_fst_503_ = lean_ctor_get(v___y_501_, 0);
if (!lean_is_scalar(v_fst_503_))
{
lean_object* v_val_507_; uint8_t v_tag_508_; 
lean_inc_ref(v_fst_503_);
lean_dec(v___y_501_);
v_val_507_ = lean_ctor_get(v_fst_503_, 0);
lean_inc(v_val_507_);
lean_dec_ref_known(v_fst_503_, 1);
v_tag_508_ = 0;
struct lean_results_1 _res = {v_val_507_, v_tag_508_};
return _res;
}
else
{
lean_object* v_snd_504_; lean_object* v___x_505_; uint8_t v_tag_506_; 
v_snd_504_ = lean_ctor_get(v___y_501_, 1);
lean_inc(v_snd_504_);
lean_dec(v___y_501_);
v___x_505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_505_, 0, v_snd_504_);
v_tag_506_ = 0;
struct lean_results_1 _res = {v___x_505_, v_tag_506_};
return _res;
}
}
else
{
uint8_t v_tag_509_; 
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_501_, v_tag_509_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__2(lean_object* v_init_510_, lean_object* v_goal_511_, lean_object* v_as_512_, size_t v_sz_513_, size_t v_i_514_, lean_object* v_b_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
uint8_t v___x_521_; 
v___x_521_ = lean_usize_dec_lt(v_i_514_, v_sz_513_);
if (v___x_521_ == 0)
{
uint8_t v_tag_522_; 
v_tag_522_ = 0;
struct lean_results_1 _res = {v_b_515_, v_tag_522_};
return _res;
}
else
{
lean_object* v_snd_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_545_; 
v_snd_523_ = lean_ctor_get(v_b_515_, 1);
v_isSharedCheck_545_ = !lean_is_exclusive(v_b_515_);
if (v_isSharedCheck_545_ == 0)
{
lean_object* v_unused_546_; 
v_unused_546_ = lean_ctor_get(v_b_515_, 0);
lean_dec(v_unused_546_);
v___x_525_ = v_b_515_;
v_isShared_526_ = v_isSharedCheck_545_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_snd_523_);
lean_dec(v_b_515_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_545_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___x_527_; lean_object* v_a_528_; lean_object* v___y_529_; uint8_t v___y_530_; 
v___x_527_ = lean_box(0);
v_a_528_ = lean_array_uget_borrowed(v_as_512_, v_i_514_);
lean_inc(v_snd_523_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1(v_init_510_, v_goal_511_, v_a_528_, v_snd_523_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
if (lean_obj_tag(v___y_529_) == 0)
{
lean_object* v___x_531_; lean_object* v___x_533_; 
v___x_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_531_, 0, v___y_529_);
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 0, v___x_531_);
v___x_533_ = v___x_525_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_531_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_snd_523_);
v___x_533_ = v_reuseFailAlloc_535_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
uint8_t v_tag_534_; 
v_tag_534_ = 0;
struct lean_results_1 _res = {v___x_533_, v_tag_534_};
return _res;
}
}
else
{
lean_object* v_a_536_; lean_object* v___x_538_; 
lean_dec(v_snd_523_);
v_a_536_ = lean_ctor_get(v___y_529_, 0);
lean_inc(v_a_536_);
lean_dec_ref_known(v___y_529_, 1);
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 1, v_a_536_);
lean_ctor_set(v___x_525_, 0, v___x_527_);
v___x_538_ = v___x_525_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_a_536_);
v___x_538_ = v_reuseFailAlloc_543_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
size_t v___x_539_; size_t v___x_540_; 
v___x_539_ = ((size_t)1ULL);
v___x_540_ = lean_usize_add(v_i_514_, v___x_539_);
v_i_514_ = v___x_540_;
v_b_515_ = v___x_538_;
goto _start;
}
}
}
else
{
uint8_t v_tag_544_; 
lean_del_object(v___x_525_);
lean_dec(v_snd_523_);
v_tag_544_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_544_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__2___boxed(lean_object* v_init_547_, lean_object* v_goal_548_, lean_object* v_as_549_, lean_object* v_sz_550_, lean_object* v_i_551_, lean_object* v_b_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_){
_start:
{
size_t v_sz_boxed_558_; size_t v_i_boxed_559_; lean_object* v_res_560_; 
v_sz_boxed_558_ = lean_unbox_usize(v_sz_550_);
lean_dec(v_sz_550_);
v_i_boxed_559_ = lean_unbox_usize(v_i_551_);
lean_dec(v_i_551_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1_spec__2(v_init_547_, v_goal_548_, v_as_549_, v_sz_boxed_558_, v_i_boxed_559_, v_b_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_);
v_res_560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_560_, 0, _res.v0);
}
lean_dec(v___y_556_);
lean_dec_ref(v___y_555_);
lean_dec(v___y_554_);
lean_dec_ref(v___y_553_);
lean_dec_ref(v_as_549_);
lean_dec_ref(v_goal_548_);
lean_dec_ref(v_init_547_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1___boxed(lean_object* v_init_561_, lean_object* v_goal_562_, lean_object* v_n_563_, lean_object* v_b_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
lean_object* v_res_570_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1(v_init_561_, v_goal_562_, v_n_563_, v_b_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_);
v_res_570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_570_, 0, _res.v0);
}
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec_ref(v___y_565_);
lean_dec_ref(v_n_563_);
lean_dec_ref(v_goal_562_);
lean_dec_ref(v_init_561_);
return v_res_570_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2_spec__5(lean_object* v_goal_571_, lean_object* v_as_572_, size_t v_sz_573_, size_t v_i_574_, lean_object* v_b_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_){
_start:
{
uint8_t v___x_581_; 
v___x_581_ = lean_usize_dec_lt(v_i_574_, v_sz_573_);
if (v___x_581_ == 0)
{
uint8_t v_tag_582_; 
v_tag_582_ = 0;
struct lean_results_1 _res = {v_b_575_, v_tag_582_};
return _res;
}
else
{
lean_object* v_snd_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_606_; 
v_snd_583_ = lean_ctor_get(v_b_575_, 1);
v_isSharedCheck_606_ = !lean_is_exclusive(v_b_575_);
if (v_isSharedCheck_606_ == 0)
{
lean_object* v_unused_607_; 
v_unused_607_ = lean_ctor_get(v_b_575_, 0);
lean_dec(v_unused_607_);
v___x_585_ = v_b_575_;
v_isShared_586_ = v_isSharedCheck_606_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_snd_583_);
lean_dec(v_b_575_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_606_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v___x_587_; lean_object* v_a_588_; lean_object* v___y_589_; uint8_t v___y_590_; 
v___x_587_ = lean_box(0);
v_a_588_ = lean_array_uget_borrowed(v_as_572_, v_i_574_);
lean_inc(v_a_588_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_571_, v_a_588_, v___y_576_, v___y_577_, v___y_578_, v___y_579_);
v___y_589_ = _res.v0;
v___y_590_ = _res.v1;
}
if (v___y_590_ == 0)
{
lean_object* v_self_591_; lean_object* v___y_592_; uint8_t v___y_593_; 
v_self_591_ = lean_ctor_get(v___y_589_, 0);
lean_inc_ref(v_self_591_);
lean_dec(v___y_589_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl(v_goal_571_, v_self_591_, v___y_576_, v___y_577_, v___y_578_, v___y_579_);
v___y_592_ = _res.v0;
v___y_593_ = _res.v1;
}
if (v___y_593_ == 0)
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_598_; 
v___x_594_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2));
v___x_595_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_595_, 0, v_snd_583_);
lean_ctor_set(v___x_595_, 1, v___x_594_);
v___x_596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_595_);
lean_ctor_set(v___x_596_, 1, v___y_592_);
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 1, v___x_596_);
lean_ctor_set(v___x_585_, 0, v___x_587_);
v___x_598_ = v___x_585_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v___x_596_);
v___x_598_ = v_reuseFailAlloc_603_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
size_t v___x_599_; size_t v___x_600_; 
v___x_599_ = ((size_t)1ULL);
v___x_600_ = lean_usize_add(v_i_574_, v___x_599_);
v_i_574_ = v___x_600_;
v_b_575_ = v___x_598_;
goto _start;
}
}
else
{
uint8_t v_tag_604_; 
lean_del_object(v___x_585_);
lean_dec(v_snd_583_);
v_tag_604_ = 1;
struct lean_results_1 _res = {v___y_592_, v_tag_604_};
return _res;
}
}
else
{
uint8_t v_tag_605_; 
lean_del_object(v___x_585_);
lean_dec(v_snd_583_);
v_tag_605_ = 1;
struct lean_results_1 _res = {v___y_589_, v_tag_605_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2_spec__5___boxed(lean_object* v_goal_608_, lean_object* v_as_609_, lean_object* v_sz_610_, lean_object* v_i_611_, lean_object* v_b_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
size_t v_sz_boxed_618_; size_t v_i_boxed_619_; lean_object* v_res_620_; 
v_sz_boxed_618_ = lean_unbox_usize(v_sz_610_);
lean_dec(v_sz_610_);
v_i_boxed_619_ = lean_unbox_usize(v_i_611_);
lean_dec(v_i_611_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2_spec__5(v_goal_608_, v_as_609_, v_sz_boxed_618_, v_i_boxed_619_, v_b_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
v_res_620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_620_, 0, _res.v0);
}
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec_ref(v_as_609_);
lean_dec_ref(v_goal_608_);
return v_res_620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2(lean_object* v_goal_621_, lean_object* v_as_622_, size_t v_sz_623_, size_t v_i_624_, lean_object* v_b_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_){
_start:
{
uint8_t v___x_631_; 
v___x_631_ = lean_usize_dec_lt(v_i_624_, v_sz_623_);
if (v___x_631_ == 0)
{
uint8_t v_tag_632_; 
v_tag_632_ = 0;
struct lean_results_1 _res = {v_b_625_, v_tag_632_};
return _res;
}
else
{
lean_object* v_snd_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_656_; 
v_snd_633_ = lean_ctor_get(v_b_625_, 1);
v_isSharedCheck_656_ = !lean_is_exclusive(v_b_625_);
if (v_isSharedCheck_656_ == 0)
{
lean_object* v_unused_657_; 
v_unused_657_ = lean_ctor_get(v_b_625_, 0);
lean_dec(v_unused_657_);
v___x_635_ = v_b_625_;
v_isShared_636_ = v_isSharedCheck_656_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_snd_633_);
lean_dec(v_b_625_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_656_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v_a_638_; lean_object* v___y_639_; uint8_t v___y_640_; 
v___x_637_ = lean_box(0);
v_a_638_ = lean_array_uget_borrowed(v_as_622_, v_i_624_);
lean_inc(v_a_638_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_621_, v_a_638_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
if (v___y_640_ == 0)
{
lean_object* v_self_641_; lean_object* v___y_642_; uint8_t v___y_643_; 
v_self_641_ = lean_ctor_get(v___y_639_, 0);
lean_inc_ref(v_self_641_);
lean_dec(v___y_639_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl(v_goal_621_, v_self_641_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
if (v___y_643_ == 0)
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_648_; 
v___x_644_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__2));
v___x_645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_645_, 0, v_snd_633_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_645_);
lean_ctor_set(v___x_646_, 1, v___y_642_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 1, v___x_646_);
lean_ctor_set(v___x_635_, 0, v___x_637_);
v___x_648_ = v___x_635_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_637_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v___x_646_);
v___x_648_ = v_reuseFailAlloc_653_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
size_t v___x_649_; size_t v___x_650_; 
v___x_649_ = ((size_t)1ULL);
v___x_650_ = lean_usize_add(v_i_624_, v___x_649_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2_spec__5(v_goal_621_, v_as_622_, v_sz_623_, v___x_650_, v___x_648_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
}
}
else
{
uint8_t v_tag_654_; 
lean_del_object(v___x_635_);
lean_dec(v_snd_633_);
v_tag_654_ = 1;
struct lean_results_1 _res = {v___y_642_, v_tag_654_};
return _res;
}
}
else
{
uint8_t v_tag_655_; 
lean_del_object(v___x_635_);
lean_dec(v_snd_633_);
v_tag_655_ = 1;
struct lean_results_1 _res = {v___y_639_, v_tag_655_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2___boxed(lean_object* v_goal_658_, lean_object* v_as_659_, lean_object* v_sz_660_, lean_object* v_i_661_, lean_object* v_b_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
size_t v_sz_boxed_668_; size_t v_i_boxed_669_; lean_object* v_res_670_; 
v_sz_boxed_668_ = lean_unbox_usize(v_sz_660_);
lean_dec(v_sz_660_);
v_i_boxed_669_ = lean_unbox_usize(v_i_661_);
lean_dec(v_i_661_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2(v_goal_658_, v_as_659_, v_sz_boxed_668_, v_i_boxed_669_, v_b_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_);
v_res_670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_670_, 0, _res.v0);
}
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec_ref(v_as_659_);
lean_dec_ref(v_goal_658_);
return v_res_670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1(lean_object* v_goal_671_, lean_object* v_t_672_, lean_object* v_init_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_root_679_; lean_object* v_tail_680_; lean_object* v___y_681_; uint8_t v___y_682_; 
v_root_679_ = lean_ctor_get(v_t_672_, 0);
v_tail_680_ = lean_ctor_get(v_t_672_, 1);
lean_inc_ref(v_init_673_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__1(v_init_673_, v_goal_671_, v_root_679_, v_init_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
lean_dec_ref(v_init_673_);
if (v___y_682_ == 0)
{
if (lean_obj_tag(v___y_681_) == 0)
{
lean_object* v_a_683_; uint8_t v_tag_684_; 
v_a_683_ = lean_ctor_get(v___y_681_, 0);
lean_inc(v_a_683_);
lean_dec_ref_known(v___y_681_, 1);
v_tag_684_ = 0;
struct lean_results_1 _res = {v_a_683_, v_tag_684_};
return _res;
}
else
{
lean_object* v_a_685_; lean_object* v___x_686_; lean_object* v___x_687_; size_t v_sz_688_; size_t v___x_689_; lean_object* v___y_690_; uint8_t v___y_691_; 
v_a_685_ = lean_ctor_get(v___y_681_, 0);
lean_inc(v_a_685_);
lean_dec_ref_known(v___y_681_, 1);
v___x_686_ = lean_box(0);
v___x_687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_687_, 0, v___x_686_);
lean_ctor_set(v___x_687_, 1, v_a_685_);
v_sz_688_ = lean_array_size(v_tail_680_);
v___x_689_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1_spec__2(v_goal_671_, v_tail_680_, v_sz_688_, v___x_689_, v___x_687_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
if (v___y_691_ == 0)
{
lean_object* v_fst_692_; 
v_fst_692_ = lean_ctor_get(v___y_690_, 0);
if (!lean_is_scalar(v_fst_692_))
{
lean_object* v_val_695_; uint8_t v_tag_696_; 
lean_inc_ref(v_fst_692_);
lean_dec(v___y_690_);
v_val_695_ = lean_ctor_get(v_fst_692_, 0);
lean_inc(v_val_695_);
lean_dec_ref_known(v_fst_692_, 1);
v_tag_696_ = 0;
struct lean_results_1 _res = {v_val_695_, v_tag_696_};
return _res;
}
else
{
lean_object* v_snd_693_; uint8_t v_tag_694_; 
v_snd_693_ = lean_ctor_get(v___y_690_, 1);
lean_inc(v_snd_693_);
lean_dec(v___y_690_);
v_tag_694_ = 0;
struct lean_results_1 _res = {v_snd_693_, v_tag_694_};
return _res;
}
}
else
{
uint8_t v_tag_697_; 
v_tag_697_ = 1;
struct lean_results_1 _res = {v___y_690_, v_tag_697_};
return _res;
}
}
}
else
{
uint8_t v_tag_698_; 
v_tag_698_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1___boxed(lean_object* v_goal_699_, lean_object* v_t_700_, lean_object* v_init_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_){
_start:
{
lean_object* v_res_707_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1(v_goal_699_, v_t_700_, v_init_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_);
v_res_707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_707_, 0, _res.v0);
}
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v___y_703_);
lean_dec_ref(v___y_702_);
lean_dec_ref(v_t_700_);
lean_dec_ref(v_goal_699_);
return v_res_707_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Goal_ppState___closed__1(void){
_start:
{
lean_object* v___x_709_; lean_object* v_r_710_; 
v___x_709_ = ((lean_object*)(l_Lean_Meta_Grind_Goal_ppState___closed__0));
v_r_710_ = l_Lean_stringToMessageData(v___x_709_);
return v_r_710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_ppState(lean_object* v_goal_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_){
_start:
{
lean_object* v_toGoalState_717_; lean_object* v_exprs_718_; lean_object* v_r_719_; lean_object* v___y_720_; uint8_t v___y_721_; 
v_toGoalState_717_ = lean_ctor_get(v_goal_711_, 0);
v_exprs_718_ = lean_ctor_get(v_toGoalState_717_, 2);
v_r_719_ = lean_obj_once(&l_Lean_Meta_Grind_Goal_ppState___closed__1, &l_Lean_Meta_Grind_Goal_ppState___closed__1_once, _init_l_Lean_Meta_Grind_Goal_ppState___closed__1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Goal_ppState_spec__1(v_goal_711_, v_exprs_718_, v_r_719_, v_a_712_, v_a_713_, v_a_714_, v_a_715_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
if (v___y_721_ == 0)
{
uint8_t v___x_722_; lean_object* v___x_723_; lean_object* v___y_724_; uint8_t v___y_725_; 
v___x_722_ = 1;
lean_inc_ref(v_goal_711_);
v___x_723_ = l_Lean_Meta_Grind_Goal_getEqcs(v_goal_711_, v___x_722_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg(v_goal_711_, v___x_723_, v___y_720_, v_a_712_, v_a_713_, v_a_714_, v_a_715_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
lean_dec(v___x_723_);
lean_dec_ref(v_goal_711_);
struct lean_results_1 _res = {v___y_724_, v___y_725_};
return _res;
}
else
{
lean_dec_ref(v_goal_711_);
struct lean_results_1 _res = {v___y_720_, v___y_721_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_ppState___boxed(lean_object* v_goal_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v_res_732_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppState(v_goal_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_);
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
lean_dec(v_a_730_);
lean_dec_ref(v_a_729_);
lean_dec(v_a_728_);
lean_dec_ref(v_a_727_);
return v_res_732_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2(lean_object* v_goal_733_, lean_object* v_as_734_, lean_object* v_as_x27_735_, lean_object* v_b_736_, lean_object* v_a_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg(v_goal_733_, v_as_x27_735_, v_b_736_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___boxed(lean_object* v_goal_745_, lean_object* v_as_746_, lean_object* v_as_x27_747_, lean_object* v_b_748_, lean_object* v_a_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v_res_755_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2(v_goal_745_, v_as_746_, v_as_x27_747_, v_b_748_, v_a_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_);
v_res_755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_755_, 0, _res.v0);
}
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v_as_x27_747_);
lean_dec(v_as_746_);
lean_dec_ref(v_goal_745_);
return v_res_755_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg(lean_object* v_as_x27_758_, lean_object* v_b_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
if (!lean_is_scalar(v_as_x27_758_))
{
lean_object* v_head_766_; lean_object* v_tail_767_; lean_object* v___y_768_; uint8_t v___y_769_; 
v_head_766_ = lean_ctor_get(v_as_x27_758_, 0);
v_tail_767_ = lean_ctor_get(v_as_x27_758_, 1);
lean_inc(v_head_766_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppState(v_head_766_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
v___y_768_ = _res.v0;
v___y_769_ = _res.v1;
}
if (v___y_769_ == 0)
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_770_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg___closed__0));
v___x_771_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_771_, 0, v_b_759_);
lean_ctor_set(v___x_771_, 1, v___x_770_);
v___x_772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
lean_ctor_set(v___x_772_, 1, v___y_768_);
v_as_x27_758_ = v_tail_767_;
v_b_759_ = v___x_772_;
goto _start;
}
else
{
lean_dec_ref(v_b_759_);
struct lean_results_1 _res = {v___y_768_, v___y_769_};
return _res;
}
}
else
{
uint8_t v_tag_765_; 
v_tag_765_ = 0;
struct lean_results_1 _res = {v_b_759_, v_tag_765_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg___boxed(lean_object* v_as_x27_775_, lean_object* v_b_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_){
_start:
{
lean_object* v_res_782_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg(v_as_x27_775_, v_b_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
v_res_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_782_, 0, _res.v0);
}
lean_dec(v___y_780_);
lean_dec_ref(v___y_779_);
lean_dec(v___y_778_);
lean_dec_ref(v___y_777_);
lean_dec(v_as_x27_775_);
return v_res_782_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_ppGoals___closed__1(void){
_start:
{
lean_object* v___x_784_; lean_object* v_r_785_; 
v___x_784_ = ((lean_object*)(l_Lean_Meta_Grind_ppGoals___closed__0));
v_r_785_ = l_Lean_stringToMessageData(v___x_784_);
return v_r_785_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppGoals(lean_object* v_goals_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_){
_start:
{
lean_object* v_r_792_; 
v_r_792_ = lean_obj_once(&l_Lean_Meta_Grind_ppGoals___closed__1, &l_Lean_Meta_Grind_ppGoals___closed__1_once, _init_l_Lean_Meta_Grind_ppGoals___closed__1);
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg(v_goals_786_, v_r_792_, v_a_787_, v_a_788_, v_a_789_, v_a_790_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppGoals___boxed(lean_object* v_goals_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppGoals(v_goals_795_, v_a_796_, v_a_797_, v_a_798_, v_a_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v_a_799_);
lean_dec_ref(v_a_798_);
lean_dec(v_a_797_);
lean_dec_ref(v_a_796_);
lean_dec(v_goals_795_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0(lean_object* v_as_802_, lean_object* v_as_x27_803_, lean_object* v_b_804_, lean_object* v_a_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___redArg(v_as_x27_803_, v_b_804_, v___y_806_, v___y_807_, v___y_808_, v___y_809_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0___boxed(lean_object* v_as_813_, lean_object* v_as_x27_814_, lean_object* v_b_815_, lean_object* v_a_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v_res_822_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_ppGoals_spec__0(v_as_813_, v_as_x27_814_, v_b_815_, v_a_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v_res_822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_822_, 0, _res.v0);
}
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v_as_x27_814_);
lean_dec(v_as_813_);
return v_res_822_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(lean_object* v_m_823_, lean_object* v_a_824_){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; uint8_t v_tag_829_; 
v___x_826_ = lean_box(0);
v___x_827_ = lean_array_push(v_a_824_, v_m_823_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_826_);
lean_ctor_set(v___x_828_, 1, v___x_827_);
v_tag_829_ = 0;
struct lean_results_1 _res = {v___x_828_, v_tag_829_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg___boxed(lean_object* v_m_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
lean_object* v_res_833_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_m_830_, v_a_831_);
v_res_833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_833_, 0, _res.v0);
}
return v_res_833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg(lean_object* v_m_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_m_834_, v_a_836_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___boxed(lean_object* v_m_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
lean_object* v_res_852_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg(v_m_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
v_res_852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_852_, 0, _res.v0);
}
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
lean_dec_ref(v_a_845_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0(lean_object* v_e_855_, lean_object* v_cls_856_){
_start:
{
lean_object* v___x_857_; double v___x_858_; uint8_t v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_857_ = lean_box(0);
v___x_858_ = lean_float_of_bits(0ULL);
v___x_859_ = 1;
v___x_860_ = ((lean_object*)(l_Lean_Meta_Grind_ppGoals___closed__0));
v___x_861_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_861_, 0, v_cls_856_);
lean_ctor_set(v___x_861_, 1, v___x_857_);
lean_ctor_set(v___x_861_, 2, v___x_860_);
lean_ctor_set_float(v___x_861_, sizeof(void*)*3, v___x_858_);
lean_ctor_set_float(v___x_861_, sizeof(void*)*3 + 8, v___x_858_);
lean_ctor_set_uint8(v___x_861_, sizeof(void*)*3 + 16, v___x_859_);
v___x_862_ = l_Lean_MessageData_ofExpr(v_e_855_);
v___x_863_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
v___x_864_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_864_, 0, v___x_861_);
lean_ctor_set(v___x_864_, 1, v___x_862_);
lean_ctor_set(v___x_864_, 2, v___x_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_ppExprArray_spec__1(lean_object* v_clsElem_865_, size_t v_sz_866_, size_t v_i_867_, lean_object* v_bs_868_){
_start:
{
uint8_t v___x_869_; 
v___x_869_ = lean_usize_dec_lt(v_i_867_, v_sz_866_);
if (v___x_869_ == 0)
{
lean_dec(v_clsElem_865_);
return v_bs_868_;
}
else
{
lean_object* v_v_870_; lean_object* v___x_871_; lean_object* v_bs_x27_872_; lean_object* v___x_873_; size_t v___x_874_; size_t v___x_875_; lean_object* v___x_876_; 
v_v_870_ = lean_array_uget(v_bs_868_, v_i_867_);
v___x_871_ = lean_unsigned_to_nat(0u);
v_bs_x27_872_ = lean_array_uset(v_bs_868_, v_i_867_, v___x_871_);
lean_inc(v_clsElem_865_);
v___x_873_ = l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0(v_v_870_, v_clsElem_865_);
v___x_874_ = ((size_t)1ULL);
v___x_875_ = lean_usize_add(v_i_867_, v___x_874_);
v___x_876_ = lean_array_uset(v_bs_x27_872_, v_i_867_, v___x_873_);
v_i_867_ = v___x_875_;
v_bs_868_ = v___x_876_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_ppExprArray_spec__1___boxed(lean_object* v_clsElem_878_, lean_object* v_sz_879_, lean_object* v_i_880_, lean_object* v_bs_881_){
_start:
{
size_t v_sz_boxed_882_; size_t v_i_boxed_883_; lean_object* v_res_884_; 
v_sz_boxed_882_ = lean_unbox_usize(v_sz_879_);
lean_dec(v_sz_879_);
v_i_boxed_883_ = lean_unbox_usize(v_i_880_);
lean_dec(v_i_880_);
v_res_884_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_ppExprArray_spec__1(v_clsElem_878_, v_sz_boxed_882_, v_i_boxed_883_, v_bs_881_);
return v_res_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppExprArray(lean_object* v_cls_885_, lean_object* v_header_886_, lean_object* v_es_887_, lean_object* v_clsElem_888_, uint8_t v_collapsed_889_){
_start:
{
size_t v_sz_890_; size_t v___x_891_; lean_object* v_es_892_; lean_object* v___x_893_; double v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v_sz_890_ = lean_array_size(v_es_887_);
v___x_891_ = ((size_t)0ULL);
v_es_892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_ppExprArray_spec__1(v_clsElem_888_, v_sz_890_, v___x_891_, v_es_887_);
v___x_893_ = lean_box(0);
v___x_894_ = lean_float_of_bits(0ULL);
v___x_895_ = ((lean_object*)(l_Lean_Meta_Grind_ppGoals___closed__0));
v___x_896_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_896_, 0, v_cls_885_);
lean_ctor_set(v___x_896_, 1, v___x_893_);
lean_ctor_set(v___x_896_, 2, v___x_895_);
lean_ctor_set_float(v___x_896_, sizeof(void*)*3, v___x_894_);
lean_ctor_set_float(v___x_896_, sizeof(void*)*3 + 8, v___x_894_);
lean_ctor_set_uint8(v___x_896_, sizeof(void*)*3 + 16, v_collapsed_889_);
v___x_897_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_897_, 0, v_header_886_);
v___x_898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
v___x_899_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_899_, 0, v___x_896_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
lean_ctor_set(v___x_899_, 2, v_es_892_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppExprArray___boxed(lean_object* v_cls_900_, lean_object* v_header_901_, lean_object* v_es_902_, lean_object* v_clsElem_903_, lean_object* v_collapsed_904_){
_start:
{
uint8_t v_collapsed_boxed_905_; lean_object* v_res_906_; 
v_collapsed_boxed_905_ = lean_unbox(v_collapsed_904_);
v_res_906_ = l_Lean_Meta_Grind_ppExprArray(v_cls_900_, v_header_901_, v_es_902_, v_clsElem_903_, v_collapsed_boxed_905_);
return v_res_906_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget(lean_object* v_declName_917_){
_start:
{
lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_918_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__1));
v___x_919_ = lean_name_eq(v_declName_917_, v___x_918_);
if (v___x_919_ == 0)
{
lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_920_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___closed__3));
v___x_921_ = lean_name_eq(v_declName_917_, v___x_920_);
return v___x_921_;
}
else
{
return v___x_919_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget___boxed(lean_object* v_declName_922_){
_start:
{
uint8_t v_res_923_; lean_object* v_r_924_; 
v_res_923_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget(v_declName_922_);
lean_dec(v_declName_922_);
v_r_924_ = lean_box(v_res_923_);
return v_r_924_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin(lean_object* v_declName_934_){
_start:
{
lean_object* v___x_935_; uint8_t v___x_936_; 
v___x_935_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__1));
v___x_936_ = lean_name_eq(v_declName_934_, v___x_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; uint8_t v___x_938_; 
v___x_937_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__3));
v___x_938_ = lean_name_eq(v_declName_934_, v___x_937_);
if (v___x_938_ == 0)
{
lean_object* v___x_939_; uint8_t v___x_940_; 
v___x_939_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___closed__5));
v___x_940_ = lean_name_eq(v_declName_934_, v___x_939_);
return v___x_940_;
}
else
{
return v___x_938_;
}
}
else
{
return v___x_936_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin___boxed(lean_object* v_declName_941_){
_start:
{
uint8_t v_res_942_; lean_object* v_r_943_; 
v_res_942_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin(v_declName_941_);
lean_dec(v_declName_941_);
v_r_943_ = lean_box(v_res_942_);
return v_r_943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorIdx___impl(uint8_t v_x_944_){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = lean_box(v_x_944_);
v___x_946_ = lean_obj_tag_nat(v___x_945_);
lean_dec(v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorIdx___impl___boxed(lean_object* v_x_947_){
_start:
{
uint8_t v_x_4__boxed_948_; lean_object* v_res_949_; 
v_x_4__boxed_948_ = lean_unbox(v_x_947_);
v_res_949_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorIdx___impl(v_x_4__boxed_948_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim___redArg(lean_object* v_k_950_){
_start:
{
lean_inc(v_k_950_);
return v_k_950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim___redArg___boxed(lean_object* v_k_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim___redArg(v_k_951_);
lean_dec(v_k_951_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim(lean_object* v_motive_953_, lean_object* v_ctorIdx_954_, uint8_t v_t_955_, lean_object* v_h_956_, lean_object* v_k_957_){
_start:
{
lean_inc(v_k_957_);
return v_k_957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim___boxed(lean_object* v_motive_958_, lean_object* v_ctorIdx_959_, lean_object* v_t_960_, lean_object* v_h_961_, lean_object* v_k_962_){
_start:
{
uint8_t v_t_boxed_963_; lean_object* v_res_964_; 
v_t_boxed_963_ = lean_unbox(v_t_960_);
v_res_964_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_ctorElim(v_motive_958_, v_ctorIdx_959_, v_t_boxed_963_, v_h_961_, v_k_962_);
lean_dec(v_k_962_);
lean_dec(v_ctorIdx_959_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim___redArg(lean_object* v_num_965_){
_start:
{
lean_inc(v_num_965_);
return v_num_965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim___redArg___boxed(lean_object* v_num_966_){
_start:
{
lean_object* v_res_967_; 
v_res_967_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim___redArg(v_num_966_);
lean_dec(v_num_966_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim(lean_object* v_motive_968_, uint8_t v_t_969_, lean_object* v_h_970_, lean_object* v_num_971_){
_start:
{
lean_inc(v_num_971_);
return v_num_971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim___boxed(lean_object* v_motive_972_, lean_object* v_t_973_, lean_object* v_h_974_, lean_object* v_num_975_){
_start:
{
uint8_t v_t_boxed_976_; lean_object* v_res_977_; 
v_t_boxed_976_ = lean_unbox(v_t_973_);
v_res_977_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_num_elim(v_motive_972_, v_t_boxed_976_, v_h_974_, v_num_975_);
lean_dec(v_num_975_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim___redArg(lean_object* v_cast_978_){
_start:
{
lean_inc(v_cast_978_);
return v_cast_978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim___redArg___boxed(lean_object* v_cast_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim___redArg(v_cast_979_);
lean_dec(v_cast_979_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim(lean_object* v_motive_981_, uint8_t v_t_982_, lean_object* v_h_983_, lean_object* v_cast_984_){
_start:
{
lean_inc(v_cast_984_);
return v_cast_984_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim___boxed(lean_object* v_motive_985_, lean_object* v_t_986_, lean_object* v_h_987_, lean_object* v_cast_988_){
_start:
{
uint8_t v_t_boxed_989_; lean_object* v_res_990_; 
v_t_boxed_989_ = lean_unbox(v_t_986_);
v_res_990_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_cast_elim(v_motive_985_, v_t_boxed_989_, v_h_987_, v_cast_988_);
lean_dec(v_cast_988_);
return v_res_990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim___redArg(lean_object* v_no_991_){
_start:
{
lean_inc(v_no_991_);
return v_no_991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim___redArg___boxed(lean_object* v_no_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim___redArg(v_no_992_);
lean_dec(v_no_992_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim(lean_object* v_motive_994_, uint8_t v_t_995_, lean_object* v_h_996_, lean_object* v_no_997_){
_start:
{
lean_inc(v_no_997_);
return v_no_997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim___boxed(lean_object* v_motive_998_, lean_object* v_t_999_, lean_object* v_h_1000_, lean_object* v_no_1001_){
_start:
{
uint8_t v_t_boxed_1002_; lean_object* v_res_1003_; 
v_t_boxed_1002_ = lean_unbox(v_t_999_);
v_res_1003_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Result_no_elim(v_motive_998_, v_t_boxed_1002_, v_h_1000_, v_no_1001_);
lean_dec(v_no_1001_);
return v_res_1003_;
}
}
static uint8_t _init_l_Lean_Meta_Grind_instInhabitedResult_default(void){
_start:
{
uint8_t v___x_1004_; 
v___x_1004_ = 0;
return v___x_1004_;
}
}
static uint8_t _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_instInhabitedResult(void){
_start:
{
uint8_t v___x_1005_; 
v___x_1005_ = 0;
return v___x_1005_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go(lean_object* v_e_1046_){
_start:
{
lean_object* v_a_1052_; lean_object* v_b_1053_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v___x_1057_ = l_Lean_Expr_cleanupAnnotations(v_e_1046_);
v___x_1058_ = l_Lean_Expr_isApp(v___x_1057_);
if (v___x_1058_ == 0)
{
lean_dec_ref(v___x_1057_);
goto v___jp_1047_;
}
else
{
lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1059_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1057_);
v___x_1060_ = l_Lean_Expr_isApp(v___x_1059_);
if (v___x_1060_ == 0)
{
lean_dec_ref(v___x_1059_);
lean_dec_ref(v___x_1057_);
goto v___jp_1047_;
}
else
{
lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1059_);
v___x_1062_ = l_Lean_Expr_isApp(v___x_1061_);
if (v___x_1062_ == 0)
{
lean_dec_ref(v___x_1061_);
lean_dec_ref(v___x_1059_);
lean_dec_ref(v___x_1057_);
goto v___jp_1047_;
}
else
{
lean_object* v___x_1063_; lean_object* v___x_1064_; uint8_t v___x_1065_; 
v___x_1063_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1061_);
lean_dec_ref(v___x_1061_);
v___x_1064_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__2));
v___x_1065_ = l_Lean_Expr_isConstOf(v___x_1063_, v___x_1064_);
if (v___x_1065_ == 0)
{
lean_object* v_arg_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v_arg_1066_ = lean_ctor_get(v___x_1057_, 1);
lean_inc_ref(v_arg_1066_);
lean_dec_ref(v___x_1057_);
v___x_1067_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__5));
v___x_1068_ = l_Lean_Expr_isConstOf(v___x_1063_, v___x_1067_);
if (v___x_1068_ == 0)
{
uint8_t v___x_1069_; 
v___x_1069_ = l_Lean_Expr_isApp(v___x_1063_);
if (v___x_1069_ == 0)
{
lean_dec_ref(v_arg_1066_);
lean_dec_ref(v___x_1063_);
lean_dec_ref(v___x_1059_);
goto v___jp_1047_;
}
else
{
lean_object* v___x_1070_; uint8_t v___x_1071_; 
v___x_1070_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1063_);
lean_dec_ref(v___x_1063_);
v___x_1071_ = l_Lean_Expr_isApp(v___x_1070_);
if (v___x_1071_ == 0)
{
lean_dec_ref(v___x_1070_);
lean_dec_ref(v_arg_1066_);
lean_dec_ref(v___x_1059_);
goto v___jp_1047_;
}
else
{
lean_object* v___x_1072_; uint8_t v___x_1073_; 
v___x_1072_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1070_);
lean_dec_ref(v___x_1070_);
v___x_1073_ = l_Lean_Expr_isApp(v___x_1072_);
if (v___x_1073_ == 0)
{
lean_dec_ref(v___x_1072_);
lean_dec_ref(v_arg_1066_);
lean_dec_ref(v___x_1059_);
goto v___jp_1047_;
}
else
{
lean_object* v_arg_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; uint8_t v___x_1077_; 
v_arg_1074_ = lean_ctor_get(v___x_1059_, 1);
lean_inc_ref(v_arg_1074_);
lean_dec_ref(v___x_1059_);
v___x_1075_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1072_);
lean_dec_ref(v___x_1072_);
v___x_1076_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__8));
v___x_1077_ = l_Lean_Expr_isConstOf(v___x_1075_, v___x_1076_);
if (v___x_1077_ == 0)
{
lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1078_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__11));
v___x_1079_ = l_Lean_Expr_isConstOf(v___x_1075_, v___x_1078_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; uint8_t v___x_1081_; 
v___x_1080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__14));
v___x_1081_ = l_Lean_Expr_isConstOf(v___x_1075_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_object* v___x_1082_; uint8_t v___x_1083_; 
v___x_1082_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__17));
v___x_1083_ = l_Lean_Expr_isConstOf(v___x_1075_, v___x_1082_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; uint8_t v___x_1085_; 
v___x_1084_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__20));
v___x_1085_ = l_Lean_Expr_isConstOf(v___x_1075_, v___x_1084_);
if (v___x_1085_ == 0)
{
lean_object* v___x_1086_; uint8_t v___x_1087_; 
v___x_1086_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___closed__23));
v___x_1087_ = l_Lean_Expr_isConstOf(v___x_1075_, v___x_1086_);
lean_dec_ref(v___x_1075_);
if (v___x_1087_ == 0)
{
lean_dec_ref(v_arg_1074_);
lean_dec_ref(v_arg_1066_);
goto v___jp_1047_;
}
else
{
lean_dec_ref(v_e_1046_);
v_a_1052_ = v_arg_1074_;
v_b_1053_ = v_arg_1066_;
goto v___jp_1051_;
}
}
else
{
lean_dec_ref(v___x_1075_);
lean_dec_ref(v_e_1046_);
v_a_1052_ = v_arg_1074_;
v_b_1053_ = v_arg_1066_;
goto v___jp_1051_;
}
}
else
{
lean_dec_ref(v___x_1075_);
lean_dec_ref(v_e_1046_);
v_a_1052_ = v_arg_1074_;
v_b_1053_ = v_arg_1066_;
goto v___jp_1051_;
}
}
else
{
lean_dec_ref(v___x_1075_);
lean_dec_ref(v_e_1046_);
v_a_1052_ = v_arg_1074_;
v_b_1053_ = v_arg_1066_;
goto v___jp_1051_;
}
}
else
{
lean_dec_ref(v___x_1075_);
lean_dec_ref(v_e_1046_);
v_a_1052_ = v_arg_1074_;
v_b_1053_ = v_arg_1066_;
goto v___jp_1051_;
}
}
else
{
lean_dec_ref(v___x_1075_);
lean_dec_ref(v_arg_1066_);
lean_dec_ref(v_e_1046_);
v_e_1046_ = v_arg_1074_;
goto _start;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1063_);
lean_dec_ref(v___x_1059_);
lean_dec_ref(v_e_1046_);
v_e_1046_ = v_arg_1066_;
goto _start;
}
}
else
{
uint8_t v___x_1090_; 
lean_dec_ref(v___x_1063_);
lean_dec_ref(v___x_1059_);
lean_dec_ref(v___x_1057_);
lean_dec_ref(v_e_1046_);
v___x_1090_ = 0;
return v___x_1090_;
}
}
}
}
v___jp_1047_:
{
uint8_t v___x_1048_; 
v___x_1048_ = l_Lean_Meta_Grind_isCastLikeApp(v_e_1046_);
lean_dec_ref(v_e_1046_);
if (v___x_1048_ == 0)
{
uint8_t v___x_1049_; 
v___x_1049_ = 2;
return v___x_1049_;
}
else
{
uint8_t v___x_1050_; 
v___x_1050_ = 1;
return v___x_1050_;
}
}
v___jp_1051_:
{
uint8_t v___x_1054_; 
v___x_1054_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go(v_a_1052_);
switch(v___x_1054_)
{
case 0:
{
v_e_1046_ = v_b_1053_;
goto _start;
}
case 1:
{
uint8_t v___x_1056_; 
v___x_1056_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go(v_b_1053_);
switch(v___x_1056_)
{
case 2:
{
return v___x_1056_;
}
case 1:
{
return v___x_1056_;
}
default: 
{
return v___x_1054_;
}
}
}
case 2:
{
lean_dec_ref(v_b_1053_);
return v___x_1054_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go___boxed(lean_object* v_e_1091_){
_start:
{
uint8_t v_res_1092_; lean_object* v_r_1093_; 
v_res_1092_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go(v_e_1091_);
v_r_1093_ = lean_box(v_res_1092_);
return v_r_1093_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike(lean_object* v_e_1094_){
_start:
{
uint8_t v___x_1095_; 
v___x_1095_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike_go(v_e_1094_);
if (v___x_1095_ == 1)
{
uint8_t v___x_1096_; 
v___x_1096_ = 1;
return v___x_1096_;
}
else
{
uint8_t v___x_1097_; 
v___x_1097_ = 0;
return v___x_1097_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike___boxed(lean_object* v_e_1098_){
_start:
{
uint8_t v_res_1099_; lean_object* v_r_1100_; 
v_res_1099_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike(v_e_1098_);
v_r_1100_ = lean_box(v_res_1099_);
return v_r_1100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___redArg(lean_object* v_declName_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v___x_1104_; lean_object* v_env_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
v___x_1104_ = lean_st_ref_get(v___y_1102_);
v_env_1105_ = lean_ctor_get(v___x_1104_, 0);
lean_inc_ref(v_env_1105_);
lean_dec(v___x_1104_);
v___x_1106_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_1105_, v_declName_1101_);
lean_dec_ref(v_env_1105_);
v_tag_1107_ = 0;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___redArg___boxed(lean_object* v_declName_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_res_1111_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___redArg(v_declName_1108_, v___y_1109_);
v_res_1111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1111_, 0, _res.v0);
}
lean_dec(v___y_1109_);
return v_res_1111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0(lean_object* v_declName_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___redArg(v_declName_1112_, v___y_1116_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___boxed(lean_object* v_declName_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
lean_object* v_res_1126_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0(v_declName_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
v_res_1126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1126_, 0, _res.v0);
}
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
return v_res_1126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isSupportApp(lean_object* v_e_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
uint8_t v___x_1133_; uint8_t v___x_1134_; 
lean_inc_ref(v_e_1127_);
v___x_1133_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isArithOfCastLike(v_e_1127_);
v___x_1134_ = 1;
if (v___x_1133_ == 0)
{
lean_object* v___x_1135_; 
v___x_1135_ = l_Lean_Expr_getAppFn(v_e_1127_);
if (lean_ptr_tag(v___x_1135_) == 4)
{
lean_object* v_declName_1136_; lean_object* v___y_1138_; lean_object* v___y_1153_; uint8_t v___y_1154_; 
v_declName_1136_ = lean_ctor_get(v___x_1135_, 0);
lean_inc_n(v_declName_1136_, 2);
lean_dec_ref_known(v___x_1135_, 2);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_isSupportApp_spec__0___redArg(v_declName_1136_, v_a_1131_);
v___y_1153_ = _res.v0;
v___y_1154_ = _res.v1;
}
if (lean_obj_tag(v___y_1153_) == 1)
{
lean_object* v_val_1155_; lean_object* v_numParams_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; uint8_t v___x_1160_; 
v_val_1155_ = lean_ctor_get(v___y_1153_, 0);
lean_inc(v_val_1155_);
lean_dec_ref_known(v___y_1153_, 1);
v_numParams_1156_ = lean_ctor_get(v_val_1155_, 1);
lean_inc(v_numParams_1156_);
lean_dec(v_val_1155_);
v___x_1157_ = l_Lean_Expr_getAppNumArgs(v_e_1127_);
v___x_1158_ = lean_unsigned_to_nat(1u);
v___x_1159_ = lean_nat_add(v_numParams_1156_, v___x_1158_);
lean_dec(v_numParams_1156_);
v___x_1160_ = lean_nat_dec_eq(v___x_1157_, v___x_1159_);
lean_dec(v___x_1159_);
lean_dec(v___x_1157_);
if (v___x_1160_ == 0)
{
lean_dec_ref(v_e_1127_);
v___y_1138_ = v_a_1131_;
goto v___jp_1137_;
}
else
{
lean_object* v___x_1161_; lean_object* v___y_1162_; uint8_t v___y_1163_; 
v___x_1161_ = l_Lean_Expr_appArg_x21(v_e_1127_);
lean_dec_ref(v_e_1127_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp(v___x_1161_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1162_ = _res.v0;
v___y_1163_ = _res.v1;
}
if (v___y_1163_ == 0)
{
uint8_t v___x_1164_; 
v___x_1164_ = lean_unbox(v___y_1162_);
lean_dec(v___y_1162_);
if (v___x_1164_ == 0)
{
v___y_1138_ = v_a_1131_;
goto v___jp_1137_;
}
else
{
uint8_t v_tag_1165_; lean_object* v___x_1166_; 
lean_dec(v_declName_1136_);
v_tag_1165_ = 0;
v___x_1166_ = lean_box(v___x_1134_);
struct lean_results_1 _res = {v___x_1166_, v_tag_1165_};
return _res;
}
}
else
{
lean_dec(v_declName_1136_);
struct lean_results_1 _res = {v___y_1162_, v___y_1163_};
return _res;
}
}
}
else
{
lean_dec(v___y_1153_);
lean_dec_ref(v_e_1127_);
v___y_1138_ = v_a_1131_;
goto v___jp_1137_;
}
v___jp_1137_:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = lean_st_ref_get(v___y_1138_);
v___x_1140_ = l_Lean_Meta_Grind_isCastLikeDeclName(v_declName_1136_);
if (v___x_1140_ == 0)
{
uint8_t v___x_1141_; 
v___x_1141_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isGadget(v_declName_1136_);
if (v___x_1141_ == 0)
{
uint8_t v___x_1142_; 
v___x_1142_ = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_isBuiltin(v_declName_1136_);
if (v___x_1142_ == 0)
{
lean_object* v_env_1143_; uint8_t v___x_1144_; uint8_t v_tag_1145_; lean_object* v___x_1146_; 
v_env_1143_ = lean_ctor_get(v___x_1139_, 0);
lean_inc_ref(v_env_1143_);
lean_dec(v___x_1139_);
v___x_1144_ = l_Lean_Meta_isMatcherCore(v_env_1143_, v_declName_1136_);
lean_dec_ref(v_env_1143_);
v_tag_1145_ = 0;
v___x_1146_ = lean_box(v___x_1144_);
struct lean_results_1 _res = {v___x_1146_, v_tag_1145_};
return _res;
}
else
{
uint8_t v_tag_1147_; lean_object* v___x_1148_; 
lean_dec(v___x_1139_);
lean_dec(v_declName_1136_);
v_tag_1147_ = 0;
v___x_1148_ = lean_box(v___x_1134_);
struct lean_results_1 _res = {v___x_1148_, v_tag_1147_};
return _res;
}
}
else
{
uint8_t v_tag_1149_; lean_object* v___x_1150_; 
lean_dec(v___x_1139_);
lean_dec(v_declName_1136_);
v_tag_1149_ = 0;
v___x_1150_ = lean_box(v___x_1134_);
struct lean_results_1 _res = {v___x_1150_, v_tag_1149_};
return _res;
}
}
else
{
uint8_t v_tag_1151_; lean_object* v___x_1152_; 
lean_dec(v___x_1139_);
lean_dec(v_declName_1136_);
v_tag_1151_ = 0;
v___x_1152_ = lean_box(v___x_1134_);
struct lean_results_1 _res = {v___x_1152_, v_tag_1151_};
return _res;
}
}
}
else
{
uint8_t v_tag_1167_; lean_object* v___x_1168_; 
lean_dec_ref(v___x_1135_);
lean_dec_ref(v_e_1127_);
v_tag_1167_ = 0;
v___x_1168_ = lean_box(v___x_1133_);
struct lean_results_1 _res = {v___x_1168_, v_tag_1167_};
return _res;
}
}
else
{
uint8_t v_tag_1169_; lean_object* v___x_1170_; 
lean_dec_ref(v_e_1127_);
v_tag_1169_ = 0;
v___x_1170_ = lean_box(v___x_1134_);
struct lean_results_1 _res = {v___x_1170_, v_tag_1169_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isSupportApp___boxed(lean_object* v_e_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_){
_start:
{
lean_object* v_res_1177_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isSupportApp(v_e_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_);
v_res_1177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1177_, 0, _res.v0);
}
lean_dec(v_a_1175_);
lean_dec_ref(v_a_1174_);
lean_dec(v_a_1173_);
lean_dec_ref(v_a_1172_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_ppEqc_spec__0(lean_object* v_a_1178_, lean_object* v_a_1179_){
_start:
{
if (!lean_is_scalar(v_a_1178_))
{
lean_object* v_head_1181_; lean_object* v_tail_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1191_; 
v_head_1181_ = lean_ctor_get(v_a_1178_, 0);
v_tail_1182_ = lean_ctor_get(v_a_1178_, 1);
v_isSharedCheck_1191_ = !lean_is_exclusive(v_a_1178_);
if (v_isSharedCheck_1191_ == 0)
{
v___x_1184_ = v_a_1178_;
v_isShared_1185_ = v_isSharedCheck_1191_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_tail_1182_);
lean_inc(v_head_1181_);
lean_dec(v_a_1178_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1191_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1186_; lean_object* v___x_1188_; 
v___x_1186_ = l_Lean_MessageData_ofExpr(v_head_1181_);
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 1, v_a_1179_);
lean_ctor_set(v___x_1184_, 0, v___x_1186_);
v___x_1188_ = v___x_1184_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v___x_1186_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v_a_1179_);
v___x_1188_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
v_a_1178_ = v_tail_1182_;
v_a_1179_ = v___x_1188_;
goto _start;
}
}
}
else
{
lean_object* v___x_1180_; 
v___x_1180_ = l_List_reverse___redArg(v_a_1179_);
return v___x_1180_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppEqc(lean_object* v_eqc_1209_, lean_object* v_children_1210_){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1211_ = ((lean_object*)(l_Lean_Meta_Grind_ppEqc___closed__2));
v___x_1212_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__5));
v___x_1213_ = lean_box(0);
v___x_1214_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_ppEqc_spec__0(v_eqc_1209_, v___x_1213_);
v___x_1215_ = ((lean_object*)(l_Lean_Meta_Grind_ppEqc___closed__6));
v___x_1216_ = l_Lean_MessageData_joinSep(v___x_1214_, v___x_1215_);
v___x_1217_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1212_);
lean_ctor_set(v___x_1217_, 1, v___x_1216_);
v___x_1218_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__11));
v___x_1219_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1217_);
lean_ctor_set(v___x_1219_, 1, v___x_1218_);
v___x_1220_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1219_);
v___x_1221_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1211_);
lean_ctor_set(v___x_1221_, 1, v___x_1220_);
lean_ctor_set(v___x_1221_, 2, v_children_1210_);
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__5(lean_object* v_a_1222_, lean_object* v_a_1223_){
_start:
{
if (!lean_is_scalar(v_a_1222_))
{
lean_object* v_head_1225_; lean_object* v_tail_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1236_; 
v_head_1225_ = lean_ctor_get(v_a_1222_, 0);
v_tail_1226_ = lean_ctor_get(v_a_1222_, 1);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_a_1222_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1228_ = v_a_1222_;
v_isShared_1229_ = v_isSharedCheck_1236_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_tail_1226_);
lean_inc(v_head_1225_);
lean_dec(v_a_1222_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1236_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
uint8_t v___x_1230_; 
v___x_1230_ = l_Lean_Expr_isTrue(v_head_1225_);
if (v___x_1230_ == 0)
{
lean_object* v___x_1232_; 
if (v_isShared_1229_ == 0)
{
lean_ctor_set(v___x_1228_, 1, v_a_1223_);
v___x_1232_ = v___x_1228_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_head_1225_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v_a_1223_);
v___x_1232_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
v_a_1222_ = v_tail_1226_;
v_a_1223_ = v___x_1232_;
goto _start;
}
}
else
{
lean_del_object(v___x_1228_);
lean_dec(v_head_1225_);
v_a_1222_ = v_tail_1226_;
goto _start;
}
}
}
else
{
lean_object* v___x_1224_; 
v___x_1224_ = l_List_reverse___redArg(v_a_1223_);
return v___x_1224_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__4(lean_object* v_a_1237_, lean_object* v_a_1238_){
_start:
{
if (!lean_is_scalar(v_a_1237_))
{
lean_object* v_head_1240_; lean_object* v_tail_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1251_; 
v_head_1240_ = lean_ctor_get(v_a_1237_, 0);
v_tail_1241_ = lean_ctor_get(v_a_1237_, 1);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_a_1237_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1243_ = v_a_1237_;
v_isShared_1244_ = v_isSharedCheck_1251_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_tail_1241_);
lean_inc(v_head_1240_);
lean_dec(v_a_1237_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1251_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
uint8_t v___x_1245_; 
v___x_1245_ = l_Lean_Expr_isFalse(v_head_1240_);
if (v___x_1245_ == 0)
{
lean_object* v___x_1247_; 
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 1, v_a_1238_);
v___x_1247_ = v___x_1243_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_head_1240_);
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
else
{
lean_del_object(v___x_1243_);
lean_dec(v_head_1240_);
v_a_1237_ = v_tail_1241_;
goto _start;
}
}
}
else
{
lean_object* v___x_1239_; 
v___x_1239_ = l_List_reverse___redArg(v_a_1238_);
return v___x_1239_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___redArg(uint8_t v_a_1252_, lean_object* v_x_1253_, lean_object* v_x_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_){
_start:
{
if (!lean_is_scalar(v_x_1253_))
{
lean_object* v_head_1263_; lean_object* v_tail_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1281_; 
v_head_1263_ = lean_ctor_get(v_x_1253_, 0);
v_tail_1264_ = lean_ctor_get(v_x_1253_, 1);
v_isSharedCheck_1281_ = !lean_is_exclusive(v_x_1253_);
if (v_isSharedCheck_1281_ == 0)
{
v___x_1266_ = v_x_1253_;
v_isShared_1267_ = v_isSharedCheck_1281_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_tail_1264_);
lean_inc(v_head_1263_);
lean_dec(v_x_1253_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1281_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v_snd_1269_; lean_object* v___y_1275_; uint8_t v___y_1276_; 
lean_inc(v_head_1263_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isSupportApp(v_head_1263_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
if (v___y_1276_ == 0)
{
uint8_t v___x_1277_; 
v___x_1277_ = lean_unbox(v___y_1275_);
lean_dec(v___y_1275_);
if (v___x_1277_ == 0)
{
v_snd_1269_ = v___y_1255_;
goto v___jp_1268_;
}
else
{
if (v_a_1252_ == 0)
{
lean_del_object(v___x_1266_);
lean_dec(v_head_1263_);
v_x_1253_ = v_tail_1264_;
goto _start;
}
else
{
v_snd_1269_ = v___y_1255_;
goto v___jp_1268_;
}
}
}
else
{
uint8_t v_tag_1280_; 
lean_del_object(v___x_1266_);
lean_dec(v_tail_1264_);
lean_dec(v_head_1263_);
lean_dec_ref(v___y_1255_);
lean_dec(v_x_1254_);
v_tag_1280_ = 1;
struct lean_results_1 _res = {v___y_1275_, v_tag_1280_};
return _res;
}
v___jp_1268_:
{
lean_object* v___x_1271_; 
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 1, v_x_1254_);
v___x_1271_ = v___x_1266_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_head_1263_);
lean_ctor_set(v_reuseFailAlloc_1274_, 1, v_x_1254_);
v___x_1271_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
v_x_1253_ = v_tail_1264_;
v_x_1254_ = v___x_1271_;
v___y_1255_ = v_snd_1269_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1261_; uint8_t v_tag_1262_; 
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v_x_1254_);
lean_ctor_set(v___x_1261_, 1, v___y_1255_);
v_tag_1262_ = 0;
struct lean_results_1 _res = {v___x_1261_, v_tag_1262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___redArg___boxed(lean_object* v_a_1282_, lean_object* v_x_1283_, lean_object* v_x_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
uint8_t v_a_12994__boxed_1291_; lean_object* v_res_1292_; 
v_a_12994__boxed_1291_ = lean_unbox(v_a_1282_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___redArg(v_a_12994__boxed_1291_, v_x_1283_, v_x_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
v_res_1292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1292_, 0, _res.v0);
}
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__1(lean_object* v_x_1293_){
_start:
{
if (!lean_is_scalar(v_x_1293_))
{
lean_object* v_head_1295_; lean_object* v_tail_1296_; uint8_t v___x_1297_; 
v_head_1295_ = lean_ctor_get(v_x_1293_, 0);
v_tail_1296_ = lean_ctor_get(v_x_1293_, 1);
v___x_1297_ = l_Lean_Expr_isFalse(v_head_1295_);
if (v___x_1297_ == 0)
{
v_x_1293_ = v_tail_1296_;
goto _start;
}
else
{
lean_object* v___x_1299_; 
lean_inc(v_head_1295_);
v___x_1299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1299_, 0, v_head_1295_);
return v___x_1299_;
}
}
else
{
lean_object* v___x_1294_; 
v___x_1294_ = lean_box(0);
return v___x_1294_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__1___boxed(lean_object* v_x_1300_){
_start:
{
lean_object* v_res_1301_; 
v_res_1301_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__1(v_x_1300_);
lean_dec(v_x_1300_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__0(lean_object* v_x_1302_){
_start:
{
if (!lean_is_scalar(v_x_1302_))
{
lean_object* v_head_1304_; lean_object* v_tail_1305_; uint8_t v___x_1306_; 
v_head_1304_ = lean_ctor_get(v_x_1302_, 0);
v_tail_1305_ = lean_ctor_get(v_x_1302_, 1);
v___x_1306_ = l_Lean_Expr_isTrue(v_head_1304_);
if (v___x_1306_ == 0)
{
v_x_1302_ = v_tail_1305_;
goto _start;
}
else
{
lean_object* v___x_1308_; 
lean_inc(v_head_1304_);
v___x_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1308_, 0, v_head_1304_);
return v___x_1308_;
}
}
else
{
lean_object* v___x_1303_; 
v___x_1303_ = lean_box(0);
return v___x_1303_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__0___boxed(lean_object* v_x_1309_){
_start:
{
lean_object* v_res_1310_; 
v_res_1310_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__0(v_x_1309_);
lean_dec(v_x_1309_);
return v_res_1310_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___redArg(lean_object* v_x_1311_, lean_object* v_x_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
if (!lean_is_scalar(v_x_1311_))
{
lean_object* v_head_1321_; lean_object* v_tail_1322_; lean_object* v___x_1324_; uint8_t v_isShared_1325_; uint8_t v_isSharedCheck_1337_; 
v_head_1321_ = lean_ctor_get(v_x_1311_, 0);
v_tail_1322_ = lean_ctor_get(v_x_1311_, 1);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_x_1311_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1324_ = v_x_1311_;
v_isShared_1325_ = v_isSharedCheck_1337_;
goto v_resetjp_1323_;
}
else
{
lean_inc(v_tail_1322_);
lean_inc(v_head_1321_);
lean_dec(v_x_1311_);
v___x_1324_ = lean_box(0);
v_isShared_1325_ = v_isSharedCheck_1337_;
goto v_resetjp_1323_;
}
v_resetjp_1323_:
{
lean_object* v___y_1326_; uint8_t v___y_1327_; 
lean_inc(v_head_1321_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isSupportApp(v_head_1321_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
if (v___y_1327_ == 0)
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_unbox(v___y_1326_);
lean_dec(v___y_1326_);
if (v___x_1328_ == 0)
{
lean_del_object(v___x_1324_);
lean_dec(v_head_1321_);
v_x_1311_ = v_tail_1322_;
goto _start;
}
else
{
lean_object* v___x_1332_; 
if (v_isShared_1325_ == 0)
{
lean_ctor_set(v___x_1324_, 1, v_x_1312_);
v___x_1332_ = v___x_1324_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v_head_1321_);
lean_ctor_set(v_reuseFailAlloc_1335_, 1, v_x_1312_);
v___x_1332_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
v_x_1311_ = v_tail_1322_;
v_x_1312_ = v___x_1332_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1336_; 
lean_del_object(v___x_1324_);
lean_dec(v_tail_1322_);
lean_dec(v_head_1321_);
lean_dec_ref(v___y_1313_);
lean_dec(v_x_1312_);
v_tag_1336_ = 1;
struct lean_results_1 _res = {v___y_1326_, v_tag_1336_};
return _res;
}
}
}
else
{
lean_object* v___x_1319_; uint8_t v_tag_1320_; 
v___x_1319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1319_, 0, v_x_1312_);
lean_ctor_set(v___x_1319_, 1, v___y_1313_);
v_tag_1320_ = 0;
struct lean_results_1 _res = {v___x_1319_, v_tag_1320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___redArg___boxed(lean_object* v_x_1338_, lean_object* v_x_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v_res_1346_; 
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___redArg(v_x_1338_, v_x_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
lean_dec(v___y_1344_);
lean_dec_ref(v___y_1343_);
lean_dec(v___y_1342_);
lean_dec_ref(v___y_1341_);
return v_res_1346_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg(uint8_t v_collapsedProps_1352_, lean_object* v_as_x27_1353_, lean_object* v_b_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_){
_start:
{
if (!lean_is_scalar(v_as_x27_1353_))
{
lean_object* v_snd_1364_; lean_object* v_snd_1365_; lean_object* v_head_1366_; lean_object* v_tail_1367_; lean_object* v_fst_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1523_; 
v_snd_1364_ = lean_ctor_get(v_b_1354_, 1);
lean_inc(v_snd_1364_);
v_snd_1365_ = lean_ctor_get(v_snd_1364_, 1);
lean_inc(v_snd_1365_);
v_head_1366_ = lean_ctor_get(v_as_x27_1353_, 0);
v_tail_1367_ = lean_ctor_get(v_as_x27_1353_, 1);
v_fst_1368_ = lean_ctor_get(v_b_1354_, 0);
v_isSharedCheck_1523_ = !lean_is_exclusive(v_b_1354_);
if (v_isSharedCheck_1523_ == 0)
{
lean_object* v_unused_1524_; 
v_unused_1524_ = lean_ctor_get(v_b_1354_, 1);
lean_dec(v_unused_1524_);
v___x_1370_ = v_b_1354_;
v_isShared_1371_ = v_isSharedCheck_1523_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_fst_1368_);
lean_dec(v_b_1354_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1523_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v_fst_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1521_; 
v_fst_1372_ = lean_ctor_get(v_snd_1364_, 0);
v_isSharedCheck_1521_ = !lean_is_exclusive(v_snd_1364_);
if (v_isSharedCheck_1521_ == 0)
{
lean_object* v_unused_1522_; 
v_unused_1522_ = lean_ctor_get(v_snd_1364_, 1);
lean_dec(v_unused_1522_);
v___x_1374_ = v_snd_1364_;
v_isShared_1375_ = v_isSharedCheck_1521_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_fst_1372_);
lean_dec(v_snd_1364_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1521_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v_fst_1376_; lean_object* v_snd_1377_; lean_object* v___x_1379_; uint8_t v_isShared_1380_; uint8_t v_isSharedCheck_1520_; 
v_fst_1376_ = lean_ctor_get(v_snd_1365_, 0);
v_snd_1377_ = lean_ctor_get(v_snd_1365_, 1);
v_isSharedCheck_1520_ = !lean_is_exclusive(v_snd_1365_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1379_ = v_snd_1365_;
v_isShared_1380_ = v_isSharedCheck_1520_;
goto v_resetjp_1378_;
}
else
{
lean_inc(v_snd_1377_);
lean_inc(v_fst_1376_);
lean_dec(v_snd_1365_);
v___x_1379_ = lean_box(0);
v_isShared_1380_ = v_isSharedCheck_1520_;
goto v_resetjp_1378_;
}
v_resetjp_1378_:
{
lean_object* v___y_1382_; lean_object* v___x_1394_; 
v___x_1394_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__0(v_head_1366_);
if (!lean_is_scalar(v___x_1394_))
{
lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1518_; 
lean_del_object(v___x_1379_);
lean_del_object(v___x_1374_);
lean_del_object(v___x_1370_);
v_isSharedCheck_1518_ = !lean_is_exclusive(v___x_1394_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; 
v_unused_1519_ = lean_ctor_get(v___x_1394_, 0);
lean_dec(v_unused_1519_);
v___x_1495_ = v___x_1394_;
v_isShared_1496_ = v_isSharedCheck_1518_;
goto v_resetjp_1494_;
}
else
{
lean_dec(v___x_1394_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1518_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1497_ = lean_box(0);
lean_inc(v_head_1366_);
v___x_1498_ = l_List_filterTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__5(v_head_1366_, v___x_1497_);
v___x_1499_ = l_List_isEmpty___redArg(v___x_1498_);
if (v___x_1499_ == 0)
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1506_; 
lean_dec(v_fst_1368_);
v___x_1500_ = ((lean_object*)(l_Lean_Meta_Grind_ppEqc___closed__1));
v___x_1501_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__3));
v___x_1502_ = lean_array_mk(v___x_1498_);
v___x_1503_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__2));
v___x_1504_ = l_Lean_Meta_Grind_ppExprArray(v___x_1500_, v___x_1501_, v___x_1502_, v___x_1503_, v_collapsedProps_1352_);
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 0, v___x_1504_);
v___x_1506_ = v___x_1495_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1512_; 
v_reuseFailAlloc_1512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1512_, 0, v___x_1504_);
v___x_1506_ = v_reuseFailAlloc_1512_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1507_, 0, v_fst_1376_);
lean_ctor_set(v___x_1507_, 1, v_snd_1377_);
v___x_1508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1508_, 0, v_fst_1372_);
lean_ctor_set(v___x_1508_, 1, v___x_1507_);
v___x_1509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1509_, 0, v___x_1506_);
lean_ctor_set(v___x_1509_, 1, v___x_1508_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1509_;
goto _start;
}
}
else
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
lean_dec(v___x_1498_);
lean_del_object(v___x_1495_);
v___x_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1513_, 0, v_fst_1376_);
lean_ctor_set(v___x_1513_, 1, v_snd_1377_);
v___x_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1514_, 0, v_fst_1372_);
lean_ctor_set(v___x_1514_, 1, v___x_1513_);
v___x_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1515_, 0, v_fst_1368_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1515_;
goto _start;
}
}
}
else
{
lean_object* v___x_1395_; 
v___x_1395_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__1(v_head_1366_);
if (!lean_is_scalar(v___x_1395_))
{
lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1492_; 
lean_del_object(v___x_1379_);
lean_del_object(v___x_1374_);
lean_del_object(v___x_1370_);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1395_);
if (v_isSharedCheck_1492_ == 0)
{
lean_object* v_unused_1493_; 
v_unused_1493_ = lean_ctor_get(v___x_1395_, 0);
lean_dec(v_unused_1493_);
v___x_1469_ = v___x_1395_;
v_isShared_1470_ = v_isSharedCheck_1492_;
goto v_resetjp_1468_;
}
else
{
lean_dec(v___x_1395_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1492_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1471_ = lean_box(0);
lean_inc(v_head_1366_);
v___x_1472_ = l_List_filterTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__4(v_head_1366_, v___x_1471_);
v___x_1473_ = l_List_isEmpty___redArg(v___x_1472_);
if (v___x_1473_ == 0)
{
lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1480_; 
lean_dec(v_fst_1372_);
v___x_1474_ = ((lean_object*)(l_Lean_Meta_Grind_ppEqc___closed__1));
v___x_1475_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__0));
v___x_1476_ = lean_array_mk(v___x_1472_);
v___x_1477_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__2));
v___x_1478_ = l_Lean_Meta_Grind_ppExprArray(v___x_1474_, v___x_1475_, v___x_1476_, v___x_1477_, v_collapsedProps_1352_);
if (v_isShared_1470_ == 0)
{
lean_ctor_set(v___x_1469_, 0, v___x_1478_);
v___x_1480_ = v___x_1469_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v___x_1478_);
v___x_1480_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1481_, 0, v_fst_1376_);
lean_ctor_set(v___x_1481_, 1, v_snd_1377_);
v___x_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1480_);
lean_ctor_set(v___x_1482_, 1, v___x_1481_);
v___x_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1483_, 0, v_fst_1368_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1483_;
goto _start;
}
}
else
{
lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
lean_dec(v___x_1472_);
lean_del_object(v___x_1469_);
v___x_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1487_, 0, v_fst_1376_);
lean_ctor_set(v___x_1487_, 1, v_snd_1377_);
v___x_1488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1488_, 0, v_fst_1372_);
lean_ctor_set(v___x_1488_, 1, v___x_1487_);
v___x_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1489_, 0, v_fst_1368_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1489_;
goto _start;
}
}
}
else
{
if (lean_obj_tag(v_head_1366_) == 1)
{
lean_object* v_tail_1396_; 
v_tail_1396_ = lean_ctor_get(v_head_1366_, 1);
if (lean_obj_tag(v_tail_1396_) == 1)
{
lean_object* v_head_1397_; lean_object* v_regularEqcs_1398_; lean_object* v___y_1399_; uint8_t v___y_1400_; 
lean_del_object(v___x_1379_);
lean_del_object(v___x_1374_);
lean_del_object(v___x_1370_);
v_head_1397_ = lean_ctor_get(v_head_1366_, 0);
v_regularEqcs_1398_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
lean_inc(v_head_1397_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_head_1397_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v___y_1399_ = _res.v0;
v___y_1400_ = _res.v1;
}
if (v___y_1400_ == 0)
{
uint8_t v___x_1401_; 
v___x_1401_ = lean_unbox(v___y_1399_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; uint8_t v___x_1403_; lean_object* v___y_1404_; uint8_t v___y_1405_; 
v___x_1402_ = lean_box(0);
v___x_1403_ = lean_unbox(v___y_1399_);
lean_dec(v___y_1399_);
lean_inc_ref(v_head_1366_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___redArg(v___x_1403_, v_head_1366_, v___x_1402_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v___y_1404_ = _res.v0;
v___y_1405_ = _res.v1;
}
if (v___y_1405_ == 0)
{
lean_object* v_fst_1406_; lean_object* v_snd_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1460_; 
v_fst_1406_ = lean_ctor_get(v___y_1404_, 0);
v_snd_1407_ = lean_ctor_get(v___y_1404_, 1);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___y_1404_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1409_ = v___y_1404_;
v_isShared_1410_ = v_isSharedCheck_1460_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_snd_1407_);
lean_inc(v_fst_1406_);
lean_dec(v___y_1404_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1460_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v___x_1411_ = l_List_reverse___redArg(v_fst_1406_);
v___x_1412_ = l_List_lengthTR___redArg(v___x_1411_);
v___x_1413_ = lean_unsigned_to_nat(1u);
v___x_1414_ = lean_nat_dec_le(v___x_1412_, v___x_1413_);
lean_dec(v___x_1412_);
if (v___x_1414_ == 0)
{
lean_object* v___y_1415_; uint8_t v___y_1416_; 
lean_inc_ref(v_head_1366_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___redArg(v_head_1366_, v___x_1402_, v_snd_1407_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_object* v_fst_1417_; lean_object* v_snd_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1449_; 
v_fst_1417_ = lean_ctor_get(v___y_1415_, 0);
v_snd_1418_ = lean_ctor_get(v___y_1415_, 1);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___y_1415_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1420_ = v___y_1415_;
v_isShared_1421_ = v_isSharedCheck_1449_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_snd_1418_);
lean_inc(v_fst_1417_);
lean_dec(v___y_1415_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1449_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1422_; uint8_t v___x_1423_; 
v___x_1422_ = l_List_reverse___redArg(v_fst_1417_);
v___x_1423_ = l_List_isEmpty___redArg(v___x_1422_);
if (v___x_1423_ == 0)
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1430_; 
v___x_1424_ = l_Lean_Meta_Grind_ppEqc(v___x_1422_, v_regularEqcs_1398_);
v___x_1425_ = lean_mk_empty_array_with_capacity(v___x_1413_);
v___x_1426_ = lean_array_push(v___x_1425_, v___x_1424_);
v___x_1427_ = l_Lean_Meta_Grind_ppEqc(v___x_1411_, v___x_1426_);
v___x_1428_ = lean_array_push(v_fst_1376_, v___x_1427_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 1, v_snd_1377_);
lean_ctor_set(v___x_1420_, 0, v___x_1428_);
v___x_1430_ = v___x_1420_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v___x_1428_);
lean_ctor_set(v_reuseFailAlloc_1437_, 1, v_snd_1377_);
v___x_1430_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1432_; 
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v___x_1430_);
lean_ctor_set(v___x_1409_, 0, v_fst_1372_);
v___x_1432_ = v___x_1409_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_fst_1372_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v___x_1430_);
v___x_1432_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
lean_object* v___x_1433_; 
v___x_1433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1433_, 0, v_fst_1368_);
lean_ctor_set(v___x_1433_, 1, v___x_1432_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1433_;
v___y_1356_ = v_snd_1418_;
goto _start;
}
}
}
else
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1441_; 
lean_dec(v___x_1422_);
v___x_1438_ = l_Lean_Meta_Grind_ppEqc(v___x_1411_, v_regularEqcs_1398_);
v___x_1439_ = lean_array_push(v_fst_1376_, v___x_1438_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 1, v_snd_1377_);
lean_ctor_set(v___x_1420_, 0, v___x_1439_);
v___x_1441_ = v___x_1420_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v___x_1439_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v_snd_1377_);
v___x_1441_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1443_; 
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v___x_1441_);
lean_ctor_set(v___x_1409_, 0, v_fst_1372_);
v___x_1443_ = v___x_1409_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v_fst_1372_);
lean_ctor_set(v_reuseFailAlloc_1447_, 1, v___x_1441_);
v___x_1443_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
lean_object* v___x_1444_; 
v___x_1444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1444_, 0, v_fst_1368_);
lean_ctor_set(v___x_1444_, 1, v___x_1443_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1444_;
v___y_1356_ = v_snd_1418_;
goto _start;
}
}
}
}
}
else
{
uint8_t v_tag_1450_; 
lean_dec(v___x_1411_);
lean_del_object(v___x_1409_);
lean_dec(v_snd_1377_);
lean_dec(v_fst_1376_);
lean_dec(v_fst_1372_);
lean_dec(v_fst_1368_);
v_tag_1450_ = 1;
struct lean_results_1 _res = {v___y_1415_, v_tag_1450_};
return _res;
}
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1454_; 
lean_dec(v___x_1411_);
lean_inc_ref(v_head_1366_);
v___x_1451_ = l_Lean_Meta_Grind_ppEqc(v_head_1366_, v_regularEqcs_1398_);
v___x_1452_ = lean_array_push(v_snd_1377_, v___x_1451_);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v___x_1452_);
lean_ctor_set(v___x_1409_, 0, v_fst_1376_);
v___x_1454_ = v___x_1409_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_fst_1376_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1455_, 0, v_fst_1372_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v___x_1456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1456_, 0, v_fst_1368_);
lean_ctor_set(v___x_1456_, 1, v___x_1455_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1456_;
v___y_1356_ = v_snd_1407_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1461_; 
lean_dec(v_snd_1377_);
lean_dec(v_fst_1376_);
lean_dec(v_fst_1372_);
lean_dec(v_fst_1368_);
v_tag_1461_ = 1;
struct lean_results_1 _res = {v___y_1404_, v_tag_1461_};
return _res;
}
}
else
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
lean_dec(v___y_1399_);
v___x_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1462_, 0, v_fst_1376_);
lean_ctor_set(v___x_1462_, 1, v_snd_1377_);
v___x_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1463_, 0, v_fst_1372_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
v___x_1464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1464_, 0, v_fst_1368_);
lean_ctor_set(v___x_1464_, 1, v___x_1463_);
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1464_;
goto _start;
}
}
else
{
uint8_t v_tag_1467_; 
lean_dec(v_snd_1377_);
lean_dec(v_fst_1376_);
lean_dec(v_fst_1372_);
lean_dec(v_fst_1368_);
lean_dec_ref(v___y_1356_);
v_tag_1467_ = 1;
struct lean_results_1 _res = {v___y_1399_, v_tag_1467_};
return _res;
}
}
else
{
v___y_1382_ = v___y_1356_;
goto v___jp_1381_;
}
}
else
{
v___y_1382_ = v___y_1356_;
goto v___jp_1381_;
}
}
}
v___jp_1381_:
{
lean_object* v___x_1384_; 
if (v_isShared_1380_ == 0)
{
v___x_1384_ = v___x_1379_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_fst_1376_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v_snd_1377_);
v___x_1384_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
lean_object* v___x_1386_; 
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 1, v___x_1384_);
v___x_1386_ = v___x_1374_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v_fst_1372_);
lean_ctor_set(v_reuseFailAlloc_1392_, 1, v___x_1384_);
v___x_1386_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
lean_object* v___x_1388_; 
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 1, v___x_1386_);
v___x_1388_ = v___x_1370_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v_fst_1368_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v___x_1386_);
v___x_1388_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
v_as_x27_1353_ = v_tail_1367_;
v_b_1354_ = v___x_1388_;
v___y_1356_ = v___y_1382_;
goto _start;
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
lean_object* v___x_1362_; uint8_t v_tag_1363_; 
v___x_1362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1362_, 0, v_b_1354_);
lean_ctor_set(v___x_1362_, 1, v___y_1356_);
v_tag_1363_ = 0;
struct lean_results_1 _res = {v___x_1362_, v_tag_1363_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___boxed(lean_object* v_collapsedProps_1525_, lean_object* v_as_x27_1526_, lean_object* v_b_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_){
_start:
{
uint8_t v_collapsedProps_boxed_1535_; lean_object* v_res_1536_; 
v_collapsedProps_boxed_1535_ = lean_unbox(v_collapsedProps_1525_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg(v_collapsedProps_boxed_1535_, v_as_x27_1526_, v_b_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
v_res_1536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1536_, 0, _res.v0);
}
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec_ref(v___y_1528_);
lean_dec(v_as_x27_1526_);
return v_res_1536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs(uint8_t v_collapsedProps_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_){
_start:
{
lean_object* v___x_1569_; uint8_t v___x_1570_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___y_1586_; uint8_t v___y_1587_; 
v___x_1569_ = lean_unsigned_to_nat(0u);
v___x_1570_ = 1;
lean_inc_ref(v_a_1562_);
v___x_1584_ = l_Lean_Meta_Grind_Goal_getEqcs(v_a_1562_, v___x_1570_);
v___x_1585_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__6));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg(v_collapsedProps_1561_, v___x_1584_, v___x_1585_, v_a_1562_, v_a_1563_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_);
v___y_1586_ = _res.v0;
v___y_1587_ = _res.v1;
}
lean_dec(v___x_1584_);
if (v___y_1587_ == 0)
{
lean_object* v_fst_1588_; lean_object* v_snd_1589_; lean_object* v_snd_1590_; lean_object* v_fst_1591_; lean_object* v_fst_1592_; lean_object* v_snd_1593_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v_regularEqcs_1602_; lean_object* v___y_1603_; lean_object* v_fst_1608_; lean_object* v_snd_1609_; lean_object* v___x_1610_; uint8_t v___x_1611_; 
v_fst_1588_ = lean_ctor_get(v___y_1586_, 0);
lean_inc(v_fst_1588_);
v_snd_1589_ = lean_ctor_get(v_fst_1588_, 1);
lean_inc(v_snd_1589_);
v_snd_1590_ = lean_ctor_get(v___y_1586_, 1);
lean_inc(v_snd_1590_);
lean_dec(v___y_1586_);
v_fst_1591_ = lean_ctor_get(v_fst_1588_, 0);
lean_inc(v_fst_1591_);
lean_dec(v_fst_1588_);
v_fst_1592_ = lean_ctor_get(v_snd_1589_, 0);
lean_inc(v_fst_1592_);
v_snd_1593_ = lean_ctor_get(v_snd_1589_, 1);
lean_inc(v_snd_1593_);
lean_dec(v_snd_1589_);
v_fst_1608_ = lean_ctor_get(v_snd_1593_, 0);
lean_inc(v_fst_1608_);
v_snd_1609_ = lean_ctor_get(v_snd_1593_, 1);
lean_inc(v_snd_1609_);
lean_dec(v_snd_1593_);
v___x_1610_ = lean_array_get_size(v_snd_1609_);
v___x_1611_ = lean_nat_dec_eq(v___x_1610_, v___x_1569_);
if (v___x_1611_ == 0)
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1612_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__0));
v___x_1613_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__9));
v___x_1614_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1612_);
lean_ctor_set(v___x_1614_, 1, v___x_1613_);
lean_ctor_set(v___x_1614_, 2, v_snd_1609_);
v___x_1615_ = lean_array_push(v_fst_1608_, v___x_1614_);
v_regularEqcs_1602_ = v___x_1615_;
v___y_1603_ = v_snd_1590_;
goto v___jp_1601_;
}
else
{
lean_dec(v_snd_1609_);
v_regularEqcs_1602_ = v_fst_1608_;
v___y_1603_ = v_snd_1590_;
goto v___jp_1601_;
}
v___jp_1594_:
{
if (lean_obj_tag(v_fst_1592_) == 1)
{
lean_object* v_val_1597_; lean_object* v___y_1598_; uint8_t v___y_1599_; lean_object* v_snd_1600_; 
v_val_1597_ = lean_ctor_get(v_fst_1592_, 0);
lean_inc(v_val_1597_);
lean_dec_ref_known(v_fst_1592_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_val_1597_, v___y_1596_);
v___y_1598_ = _res.v0;
v___y_1599_ = _res.v1;
}
v_snd_1600_ = lean_ctor_get(v___y_1598_, 1);
lean_inc(v_snd_1600_);
lean_dec(v___y_1598_);
v___y_1572_ = v___y_1595_;
v___y_1573_ = v_snd_1600_;
goto v___jp_1571_;
}
else
{
lean_dec(v_fst_1592_);
v___y_1572_ = v___y_1595_;
v___y_1573_ = v___y_1596_;
goto v___jp_1571_;
}
}
v___jp_1601_:
{
if (lean_obj_tag(v_fst_1591_) == 1)
{
lean_object* v_val_1604_; lean_object* v___y_1605_; uint8_t v___y_1606_; lean_object* v_snd_1607_; 
v_val_1604_ = lean_ctor_get(v_fst_1591_, 0);
lean_inc(v_val_1604_);
lean_dec_ref_known(v_fst_1591_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_val_1604_, v___y_1603_);
v___y_1605_ = _res.v0;
v___y_1606_ = _res.v1;
}
v_snd_1607_ = lean_ctor_get(v___y_1605_, 1);
lean_inc(v_snd_1607_);
lean_dec(v___y_1605_);
v___y_1595_ = v_regularEqcs_1602_;
v___y_1596_ = v_snd_1607_;
goto v___jp_1594_;
}
else
{
lean_dec(v_fst_1591_);
v___y_1595_ = v_regularEqcs_1602_;
v___y_1596_ = v___y_1603_;
goto v___jp_1594_;
}
}
}
else
{
uint8_t v_tag_1616_; 
v_tag_1616_ = 1;
struct lean_results_1 _res = {v___y_1586_, v_tag_1616_};
return _res;
}
v___jp_1571_:
{
lean_object* v___x_1574_; uint8_t v___x_1575_; 
v___x_1574_ = lean_array_get_size(v___y_1572_);
v___x_1575_ = lean_nat_dec_eq(v___x_1574_, v___x_1569_);
if (v___x_1575_ == 0)
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1576_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__0));
v___x_1577_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___closed__3));
v___x_1578_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1576_);
lean_ctor_set(v___x_1578_, 1, v___x_1577_);
lean_ctor_set(v___x_1578_, 2, v___y_1572_);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v___x_1578_, v___y_1573_);
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v_tag_1583_; 
lean_dec_ref(v___y_1572_);
v___x_1581_ = lean_box(0);
v___x_1582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1581_);
lean_ctor_set(v___x_1582_, 1, v___y_1573_);
v_tag_1583_ = 0;
struct lean_results_1 _res = {v___x_1582_, v_tag_1583_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs___boxed(lean_object* v_collapsedProps_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_){
_start:
{
uint8_t v_collapsedProps_boxed_1625_; lean_object* v_res_1626_; 
v_collapsedProps_boxed_1625_ = lean_unbox(v_collapsedProps_1617_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs(v_collapsedProps_boxed_1625_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v_a_1623_);
lean_dec_ref(v_a_1622_);
lean_dec(v_a_1621_);
lean_dec_ref(v_a_1620_);
lean_dec_ref(v_a_1618_);
return v_res_1626_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2(uint8_t v_a_1627_, lean_object* v_x_1628_, lean_object* v_x_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_){
_start:
{
return l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___redArg(v_a_1627_, v_x_1628_, v_x_1629_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_);
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2___boxed(lean_object* v_a_1639_, lean_object* v_x_1640_, lean_object* v_x_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_){
_start:
{
uint8_t v_a_13732__boxed_1649_; lean_object* v_res_1650_; 
v_a_13732__boxed_1649_ = lean_unbox(v_a_1639_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__2(v_a_13732__boxed_1649_, v_x_1640_, v_x_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_);
v_res_1650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1650_, 0, _res.v0);
}
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v___y_1642_);
return v_res_1650_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3(lean_object* v_x_1651_, lean_object* v_x_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_){
_start:
{
return l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___redArg(v_x_1651_, v_x_1652_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3___boxed(lean_object* v_x_1662_, lean_object* v_x_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
lean_object* v_res_1671_; 
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__3(v_x_1662_, v_x_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
v_res_1671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1671_, 0, _res.v0);
}
lean_dec(v___y_1669_);
lean_dec_ref(v___y_1668_);
lean_dec(v___y_1667_);
lean_dec_ref(v___y_1666_);
lean_dec_ref(v___y_1664_);
return v_res_1671_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6(uint8_t v_collapsedProps_1672_, lean_object* v_as_1673_, lean_object* v_as_x27_1674_, lean_object* v_b_1675_, lean_object* v_a_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg(v_collapsedProps_1672_, v_as_x27_1674_, v_b_1675_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___boxed(lean_object* v_collapsedProps_1686_, lean_object* v_as_1687_, lean_object* v_as_x27_1688_, lean_object* v_b_1689_, lean_object* v_a_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_){
_start:
{
uint8_t v_collapsedProps_boxed_1698_; lean_object* v_res_1699_; 
v_collapsedProps_boxed_1698_ = lean_unbox(v_collapsedProps_1686_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6(v_collapsedProps_boxed_1698_, v_as_1687_, v_as_x27_1688_, v_b_1689_, v_a_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_);
v_res_1699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1699_, 0, _res.v0);
}
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec_ref(v___y_1691_);
lean_dec(v_as_x27_1688_);
lean_dec(v_as_1687_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem_spec__0(lean_object* v_a_1700_, lean_object* v_a_1701_){
_start:
{
if (!lean_is_scalar(v_a_1700_))
{
lean_object* v_head_1703_; lean_object* v_tail_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1713_; 
v_head_1703_ = lean_ctor_get(v_a_1700_, 0);
v_tail_1704_ = lean_ctor_get(v_a_1700_, 1);
v_isSharedCheck_1713_ = !lean_is_exclusive(v_a_1700_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1706_ = v_a_1700_;
v_isShared_1707_ = v_isSharedCheck_1713_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_tail_1704_);
lean_inc(v_head_1703_);
lean_dec(v_a_1700_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1713_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v___x_1708_; lean_object* v___x_1710_; 
v___x_1708_ = l_Lean_Meta_Grind_ppPattern(v_head_1703_);
lean_dec(v_head_1703_);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 1, v_a_1701_);
lean_ctor_set(v___x_1706_, 0, v___x_1708_);
v___x_1710_ = v___x_1706_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v___x_1708_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v_a_1701_);
v___x_1710_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
v_a_1700_ = v_tail_1704_;
v_a_1701_ = v___x_1710_;
goto _start;
}
}
}
else
{
lean_object* v___x_1702_; 
v___x_1702_ = l_List_reverse___redArg(v_a_1701_);
return v___x_1702_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem_spec__1(lean_object* v_a_1714_, lean_object* v_a_1715_){
_start:
{
if (!lean_is_scalar(v_a_1714_))
{
lean_object* v_head_1717_; lean_object* v_tail_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1726_; 
v_head_1717_ = lean_ctor_get(v_a_1714_, 0);
v_tail_1718_ = lean_ctor_get(v_a_1714_, 1);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_a_1714_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1720_ = v_a_1714_;
v_isShared_1721_ = v_isSharedCheck_1726_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_tail_1718_);
lean_inc(v_head_1717_);
lean_dec(v_a_1714_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1726_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1723_; 
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 1, v_a_1715_);
v___x_1723_ = v___x_1720_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_head_1717_);
lean_ctor_set(v_reuseFailAlloc_1725_, 1, v_a_1715_);
v___x_1723_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
v_a_1714_ = v_tail_1718_;
v_a_1715_ = v___x_1723_;
goto _start;
}
}
}
else
{
lean_object* v___x_1716_; 
v___x_1716_ = l_List_reverse___redArg(v_a_1715_);
return v___x_1716_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__1(void){
_start:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1728_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__0));
v___x_1729_ = l_Lean_stringToMessageData(v___x_1728_);
return v___x_1729_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__6(void){
_start:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1740_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__5));
v___x_1741_ = l_Lean_stringToMessageData(v___x_1740_);
return v___x_1741_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__7(void){
_start:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1742_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDeclValue_spec__0___closed__0));
v___x_1743_ = l_Lean_stringToMessageData(v___x_1742_);
return v___x_1743_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg(lean_object* v_thm_1744_, lean_object* v_anchor_x3f_1745_){
_start:
{
lean_object* v___y_1748_; 
if (lean_obj_tag(v_anchor_x3f_1745_) == 1)
{
lean_object* v_val_1761_; lean_object* v_origin_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; 
v_val_1761_ = lean_ctor_get(v_anchor_x3f_1745_, 0);
lean_inc(v_val_1761_);
lean_dec_ref_known(v_anchor_x3f_1745_, 1);
v_origin_1762_ = lean_ctor_get(v_thm_1744_, 5);
v___x_1763_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__6, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__6);
v___x_1764_ = l_Lean_stringToMessageData(v_val_1761_);
v___x_1765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1763_);
lean_ctor_set(v___x_1765_, 1, v___x_1764_);
v___x_1766_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__7, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__7);
v___x_1767_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1765_);
lean_ctor_set(v___x_1767_, 1, v___x_1766_);
lean_inc_ref(v_origin_1762_);
v___x_1768_ = l_Lean_Meta_Grind_Origin_pp(v_origin_1762_);
v___x_1769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1767_);
lean_ctor_set(v___x_1769_, 1, v___x_1768_);
v___y_1748_ = v___x_1769_;
goto v___jp_1747_;
}
else
{
lean_object* v_origin_1770_; lean_object* v___x_1771_; 
lean_dec(v_anchor_x3f_1745_);
v_origin_1770_ = lean_ctor_get(v_thm_1744_, 5);
lean_inc_ref(v_origin_1770_);
v___x_1771_ = l_Lean_Meta_Grind_Origin_pp(v_origin_1770_);
v___y_1748_ = v___x_1771_;
goto v___jp_1747_;
}
v___jp_1747_:
{
lean_object* v_patterns_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v_m_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; uint8_t v_tag_1760_; 
v_patterns_1749_ = lean_ctor_get(v_thm_1744_, 3);
lean_inc(v_patterns_1749_);
lean_dec_ref(v_thm_1744_);
v___x_1750_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__1);
v___x_1751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___y_1748_);
lean_ctor_set(v___x_1751_, 1, v___x_1750_);
v___x_1752_ = lean_box(0);
v___x_1753_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem_spec__0(v_patterns_1749_, v___x_1752_);
v___x_1754_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem_spec__1(v___x_1753_, v___x_1752_);
v___x_1755_ = l_Lean_MessageData_ofList(v___x_1754_);
v_m_1756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_m_1756_, 0, v___x_1751_);
lean_ctor_set(v_m_1756_, 1, v___x_1755_);
v___x_1757_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___closed__4));
v___x_1758_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
v___x_1759_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1757_);
lean_ctor_set(v___x_1759_, 1, v_m_1756_);
lean_ctor_set(v___x_1759_, 2, v___x_1758_);
v_tag_1760_ = 0;
struct lean_results_1 _res = {v___x_1759_, v_tag_1760_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg___boxed(lean_object* v_thm_1772_, lean_object* v_anchor_x3f_1773_, lean_object* v_a_1774_){
_start:
{
lean_object* v_res_1775_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg(v_thm_1772_, v_anchor_x3f_1773_);
v_res_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1775_, 0, _res.v0);
}
return v_res_1775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem(lean_object* v_thm_1776_, lean_object* v_anchor_x3f_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg(v_thm_1776_, v_anchor_x3f_1777_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___boxed(lean_object* v_thm_1785_, lean_object* v_anchor_x3f_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_){
_start:
{
lean_object* v_res_1792_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem(v_thm_1785_, v_anchor_x3f_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_);
v_res_1792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1792_, 0, _res.v0);
}
lean_dec(v_a_1790_);
lean_dec_ref(v_a_1789_);
lean_dec(v_a_1788_);
lean_dec_ref(v_a_1787_);
return v_res_1792_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___redArg(lean_object* v_anchors_1793_, size_t v_sz_1794_, size_t v_i_1795_, lean_object* v_bs_1796_){
_start:
{
uint8_t v___x_1798_; 
v___x_1798_ = lean_usize_dec_lt(v_i_1795_, v_sz_1794_);
if (v___x_1798_ == 0)
{
uint8_t v_tag_1799_; 
v_tag_1799_ = 0;
struct lean_results_1 _res = {v_bs_1796_, v_tag_1799_};
return _res;
}
else
{
lean_object* v_v_1800_; lean_object* v___x_1801_; lean_object* v_bs_x27_1802_; lean_object* v___y_1804_; lean_object* v___x_1813_; lean_object* v___x_1814_; uint8_t v___x_1815_; 
v_v_1800_ = lean_array_uget(v_bs_1796_, v_i_1795_);
v___x_1801_ = lean_unsigned_to_nat(0u);
v_bs_x27_1802_ = lean_array_uset(v_bs_1796_, v_i_1795_, v___x_1801_);
v___x_1813_ = lean_usize_to_nat(v_i_1795_);
v___x_1814_ = lean_array_get_size(v_anchors_1793_);
v___x_1815_ = lean_nat_dec_lt(v___x_1813_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; lean_object* v___x_1817_; 
lean_dec(v___x_1813_);
v___x_1816_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg(v_v_1800_, v___x_1816_);
v___x_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1817_, 0, _res.v0);
}
v___y_1804_ = v___x_1817_;
goto v___jp_1803_;
}
else
{
lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1818_ = lean_array_fget_borrowed(v_anchors_1793_, v___x_1813_);
lean_dec(v___x_1813_);
lean_inc(v___x_1818_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEMatchTheorem___redArg(v_v_1800_, v___x_1818_);
v___x_1819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1819_, 0, _res.v0);
}
v___y_1804_ = v___x_1819_;
goto v___jp_1803_;
}
v___jp_1803_:
{
if (lean_ptr_tag(v___y_1804_) == 0)
{
lean_object* v_a_1805_; size_t v___x_1806_; size_t v___x_1807_; lean_object* v___x_1808_; 
v_a_1805_ = lean_ctor_get(v___y_1804_, 0);
lean_inc(v_a_1805_);
lean_dec_ref_known(v___y_1804_, 1);
v___x_1806_ = ((size_t)1ULL);
v___x_1807_ = lean_usize_add(v_i_1795_, v___x_1806_);
v___x_1808_ = lean_array_uset(v_bs_x27_1802_, v_i_1795_, v_a_1805_);
v_i_1795_ = v___x_1807_;
v_bs_1796_ = v___x_1808_;
goto _start;
}
else
{
lean_object* v_a_1811_; uint8_t v_tag_1812_; 
lean_dec_ref(v_bs_x27_1802_);
v_a_1811_ = lean_ctor_get(v___y_1804_, 0);
lean_inc(v_a_1811_);
lean_dec_ref_known(v___y_1804_, 1);
v_tag_1812_ = 1;
struct lean_results_1 _res = {v_a_1811_, v_tag_1812_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___redArg___boxed(lean_object* v_anchors_1820_, lean_object* v_sz_1821_, lean_object* v_i_1822_, lean_object* v_bs_1823_, lean_object* v___y_1824_){
_start:
{
size_t v_sz_boxed_1825_; size_t v_i_boxed_1826_; lean_object* v_res_1827_; 
v_sz_boxed_1825_ = lean_unbox_usize(v_sz_1821_);
lean_dec(v_sz_1821_);
v_i_boxed_1826_ = lean_unbox_usize(v_i_1822_);
lean_dec(v_i_1822_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___redArg(v_anchors_1820_, v_sz_boxed_1825_, v_i_boxed_1826_, v_bs_1823_);
v_res_1827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1827_, 0, _res.v0);
}
lean_dec_ref(v_anchors_1820_);
return v_res_1827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_ppEMatchTheorems(lean_object* v_thms_1836_, uint8_t v_collapsed_1837_, lean_object* v_anchors_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_){
_start:
{
size_t v_sz_1844_; size_t v___x_1845_; lean_object* v___y_1846_; uint8_t v___y_1847_; 
v_sz_1844_ = lean_array_size(v_thms_1836_);
v___x_1845_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___redArg(v_anchors_1838_, v_sz_1844_, v___x_1845_, v_thms_1836_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
lean_object* v___x_1848_; lean_object* v___x_1849_; double v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; uint8_t v_tag_1855_; 
v___x_1848_ = ((lean_object*)(l_Lean_Meta_Grind_ppEMatchTheorems___closed__1));
v___x_1849_ = lean_box(0);
v___x_1850_ = lean_float_of_bits(0ULL);
v___x_1851_ = ((lean_object*)(l_Lean_Meta_Grind_ppGoals___closed__0));
v___x_1852_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1852_, 0, v___x_1848_);
lean_ctor_set(v___x_1852_, 1, v___x_1849_);
lean_ctor_set(v___x_1852_, 2, v___x_1851_);
lean_ctor_set_float(v___x_1852_, sizeof(void*)*3, v___x_1850_);
lean_ctor_set_float(v___x_1852_, sizeof(void*)*3 + 8, v___x_1850_);
lean_ctor_set_uint8(v___x_1852_, sizeof(void*)*3 + 16, v_collapsed_1837_);
v___x_1853_ = ((lean_object*)(l_Lean_Meta_Grind_ppEMatchTheorems___closed__4));
v___x_1854_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1852_);
lean_ctor_set(v___x_1854_, 1, v___x_1853_);
lean_ctor_set(v___x_1854_, 2, v___y_1846_);
v_tag_1855_ = 0;
struct lean_results_1 _res = {v___x_1854_, v_tag_1855_};
return _res;
}
else
{
uint8_t v_tag_1856_; 
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1846_, v_tag_1856_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ppEMatchTheorems___boxed(lean_object* v_thms_1857_, lean_object* v_collapsed_1858_, lean_object* v_anchors_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_){
_start:
{
uint8_t v_collapsed_boxed_1865_; lean_object* v_res_1866_; 
v_collapsed_boxed_1865_ = lean_unbox(v_collapsed_1858_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppEMatchTheorems(v_thms_1857_, v_collapsed_boxed_1865_, v_anchors_1859_, v_a_1860_, v_a_1861_, v_a_1862_, v_a_1863_);
v_res_1866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1866_, 0, _res.v0);
}
lean_dec(v_a_1863_);
lean_dec_ref(v_a_1862_);
lean_dec(v_a_1861_);
lean_dec_ref(v_a_1860_);
lean_dec_ref(v_anchors_1859_);
return v_res_1866_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0(lean_object* v_anchors_1867_, lean_object* v_as_1868_, size_t v_sz_1869_, size_t v_i_1870_, lean_object* v_bs_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___redArg(v_anchors_1867_, v_sz_1869_, v_i_1870_, v_bs_1871_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0___boxed(lean_object* v_anchors_1879_, lean_object* v_as_1880_, lean_object* v_sz_1881_, lean_object* v_i_1882_, lean_object* v_bs_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
size_t v_sz_boxed_1889_; size_t v_i_boxed_1890_; lean_object* v_res_1891_; 
v_sz_boxed_1889_ = lean_unbox_usize(v_sz_1881_);
lean_dec(v_sz_1881_);
v_i_boxed_1890_ = lean_unbox_usize(v_i_1882_);
lean_dec(v_i_1882_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_Grind_ppEMatchTheorems_spec__0(v_anchors_1879_, v_as_1880_, v_sz_boxed_1889_, v_i_boxed_1890_, v_bs_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
v_res_1891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1891_, 0, _res.v0);
}
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec_ref(v_as_1880_);
lean_dec_ref(v_anchors_1879_);
return v_res_1891_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns(lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v_toGoalState_1901_; lean_object* v_ematch_1902_; lean_object* v_thms_1903_; lean_object* v_newThms_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; uint8_t v___x_1910_; 
v_toGoalState_1901_ = lean_ctor_get(v_a_1894_, 0);
v_ematch_1902_ = lean_ctor_get(v_toGoalState_1901_, 14);
v_thms_1903_ = lean_ctor_get(v_ematch_1902_, 2);
v_newThms_1904_ = lean_ctor_get(v_ematch_1902_, 3);
v___x_1905_ = l_Lean_PersistentArray_toArray___redArg(v_thms_1903_);
v___x_1906_ = l_Lean_PersistentArray_toArray___redArg(v_newThms_1904_);
v___x_1907_ = l_Array_append___redArg(v___x_1905_, v___x_1906_);
lean_dec_ref(v___x_1906_);
v___x_1908_ = lean_array_get_size(v___x_1907_);
v___x_1909_ = lean_unsigned_to_nat(0u);
v___x_1910_ = lean_nat_dec_eq(v___x_1908_, v___x_1909_);
if (v___x_1910_ == 0)
{
uint8_t v___x_1911_; lean_object* v___x_1912_; lean_object* v___y_1913_; uint8_t v___y_1914_; 
v___x_1911_ = 1;
v___x_1912_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppEMatchTheorems(v___x_1907_, v___x_1911_, v___x_1912_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
v___y_1913_ = _res.v0;
v___y_1914_ = _res.v1;
}
if (v___y_1914_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v___y_1913_, v_a_1895_);
}
else
{
uint8_t v_tag_1917_; 
lean_dec_ref(v_a_1895_);
v_tag_1917_ = 1;
struct lean_results_1 _res = {v___y_1913_, v_tag_1917_};
return _res;
}
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; uint8_t v_tag_1920_; 
lean_dec_ref(v___x_1907_);
v___x_1918_ = lean_box(0);
v___x_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1918_);
lean_ctor_set(v___x_1919_, 1, v_a_1895_);
v_tag_1920_ = 0;
struct lean_results_1 _res = {v___x_1919_, v_tag_1920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns___boxed(lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_){
_start:
{
lean_object* v_res_1928_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns(v_a_1921_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_);
v_res_1928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1928_, 0, _res.v0);
}
lean_dec(v_a_1926_);
lean_dec_ref(v_a_1925_);
lean_dec(v_a_1924_);
lean_dec_ref(v_a_1923_);
lean_dec_ref(v_a_1921_);
return v_res_1928_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0___redArg(lean_object* v_x_1929_){
_start:
{
uint8_t v___x_1930_; 
v___x_1930_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_1929_);
return v___x_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0___redArg___boxed(lean_object* v_x_1931_){
_start:
{
uint8_t v_res_1932_; lean_object* v_r_1933_; 
v_res_1932_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0___redArg(v_x_1931_);
lean_dec_ref(v_x_1931_);
v_r_1933_ = lean_box(v_res_1932_);
return v_r_1933_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0(lean_object* v_00_u03b2_1934_, lean_object* v_x_1935_){
_start:
{
uint8_t v___x_1936_; 
v___x_1936_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_1935_);
return v___x_1936_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0___boxed(lean_object* v_00_u03b2_1937_, lean_object* v_x_1938_){
_start:
{
uint8_t v_res_1939_; lean_object* v_r_1940_; 
v_res_1939_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__0(v_00_u03b2_1937_, v_x_1938_);
lean_dec_ref(v_x_1938_);
v_r_1940_ = lean_box(v_res_1939_);
return v_r_1940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg(lean_object* v_as_1945_, size_t v_sz_1946_, size_t v_i_1947_, lean_object* v_b_1948_){
_start:
{
uint8_t v___x_1950_; 
v___x_1950_ = lean_usize_dec_lt(v_i_1947_, v_sz_1946_);
if (v___x_1950_ == 0)
{
uint8_t v_tag_1951_; 
v_tag_1951_ = 0;
struct lean_results_1 _res = {v_b_1948_, v_tag_1951_};
return _res;
}
else
{
lean_object* v_a_1952_; lean_object* v_fst_1953_; lean_object* v_snd_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1996_; 
v_a_1952_ = lean_array_uget(v_as_1945_, v_i_1947_);
v_fst_1953_ = lean_ctor_get(v_a_1952_, 0);
v_snd_1954_ = lean_ctor_get(v_a_1952_, 1);
v_isSharedCheck_1996_ = !lean_is_exclusive(v_a_1952_);
if (v_isSharedCheck_1996_ == 0)
{
v___x_1956_ = v_a_1952_;
v_isShared_1957_ = v_isSharedCheck_1996_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_snd_1954_);
lean_inc(v_fst_1953_);
lean_dec(v_a_1952_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1996_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; double v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v_num_1963_; lean_object* v_den_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1995_; 
v___x_1958_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__1));
v___x_1959_ = lean_box(0);
v___x_1960_ = lean_float_of_bits(0ULL);
v___x_1961_ = ((lean_object*)(l_Lean_Meta_Grind_ppGoals___closed__0));
v___x_1962_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1962_, 0, v___x_1958_);
lean_ctor_set(v___x_1962_, 1, v___x_1959_);
lean_ctor_set(v___x_1962_, 2, v___x_1961_);
lean_ctor_set_float(v___x_1962_, sizeof(void*)*3, v___x_1960_);
lean_ctor_set_float(v___x_1962_, sizeof(void*)*3 + 8, v___x_1960_);
lean_ctor_set_uint8(v___x_1962_, sizeof(void*)*3 + 16, v___x_1950_);
v_num_1963_ = lean_ctor_get(v_snd_1954_, 0);
v_den_1964_ = lean_ctor_get(v_snd_1954_, 1);
v_isSharedCheck_1995_ = !lean_is_exclusive(v_snd_1954_);
if (v_isSharedCheck_1995_ == 0)
{
v___x_1966_ = v_snd_1954_;
v_isShared_1967_ = v_isSharedCheck_1995_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_den_1964_);
lean_inc(v_num_1963_);
lean_dec(v_snd_1954_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1995_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1972_; 
v___x_1968_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
v___x_1969_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v_fst_1953_);
v___x_1970_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3);
if (v_isShared_1967_ == 0)
{
lean_ctor_set_tag(v___x_1966_, 8);
lean_ctor_set(v___x_1966_, 1, v___x_1970_);
lean_ctor_set(v___x_1966_, 0, v___x_1969_);
v___x_1972_ = v___x_1966_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v___x_1969_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v___x_1970_);
v___x_1972_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
lean_object* v___y_1974_; lean_object* v___x_1986_; uint8_t v___x_1987_; 
v___x_1986_ = lean_unsigned_to_nat(1u);
v___x_1987_ = lean_nat_dec_eq(v_den_1964_, v___x_1986_);
if (v___x_1987_ == 0)
{
lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1988_ = l_Int_repr(v_num_1963_);
lean_dec(v_num_1963_);
v___x_1989_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__2));
v___x_1990_ = lean_string_append(v___x_1988_, v___x_1989_);
v___x_1991_ = l_Nat_reprFast(v_den_1964_);
lean_dec(v_den_1964_);
v___x_1992_ = lean_string_append(v___x_1990_, v___x_1991_);
lean_dec_ref(v___x_1991_);
v___y_1974_ = v___x_1992_;
goto v___jp_1973_;
}
else
{
lean_object* v___x_1993_; 
lean_dec(v_den_1964_);
v___x_1993_ = l_Int_repr(v_num_1963_);
lean_dec(v_num_1963_);
v___y_1974_ = v___x_1993_;
goto v___jp_1973_;
}
v___jp_1973_:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1978_; 
v___x_1975_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1975_, 0, v___y_1974_);
v___x_1976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1976_, 0, v___x_1975_);
if (v_isShared_1957_ == 0)
{
lean_ctor_set_tag(v___x_1956_, 8);
lean_ctor_set(v___x_1956_, 1, v___x_1976_);
lean_ctor_set(v___x_1956_, 0, v___x_1972_);
v___x_1978_ = v___x_1956_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v___x_1972_);
lean_ctor_set(v_reuseFailAlloc_1985_, 1, v___x_1976_);
v___x_1978_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; size_t v___x_1981_; size_t v___x_1982_; 
v___x_1979_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1962_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
lean_ctor_set(v___x_1979_, 2, v___x_1968_);
v___x_1980_ = lean_array_push(v_b_1948_, v___x_1979_);
v___x_1981_ = ((size_t)1ULL);
v___x_1982_ = lean_usize_add(v_i_1947_, v___x_1981_);
v_i_1947_ = v___x_1982_;
v_b_1948_ = v___x_1980_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___boxed(lean_object* v_as_1997_, lean_object* v_sz_1998_, lean_object* v_i_1999_, lean_object* v_b_2000_, lean_object* v___y_2001_){
_start:
{
size_t v_sz_boxed_2002_; size_t v_i_boxed_2003_; lean_object* v_res_2004_; 
v_sz_boxed_2002_ = lean_unbox_usize(v_sz_1998_);
lean_dec(v_sz_1998_);
v_i_boxed_2003_ = lean_unbox_usize(v_i_1999_);
lean_dec(v_i_1999_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg(v_as_1997_, v_sz_boxed_2002_, v_i_boxed_2003_, v_b_2000_);
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
lean_dec_ref(v_as_1997_);
return v_res_2004_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f(lean_object* v_goal_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_){
_start:
{
lean_object* v_ref_2025_; lean_object* v___x_2026_; lean_object* v___y_2027_; uint8_t v___y_2028_; 
v_ref_2025_ = lean_ctor_get(v_a_2022_, 2);
v___x_2026_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(v___x_2026_, v_goal_2019_);
v___y_2027_ = _res.v0;
v___y_2028_ = _res.v1;
}
if (v___y_2028_ == 0)
{
lean_object* v_vars_2029_; lean_object* v_varMap_2030_; lean_object* v_assignment_2031_; uint8_t v___x_2032_; 
v_vars_2029_ = lean_ctor_get(v___y_2027_, 0);
lean_inc_ref(v_vars_2029_);
v_varMap_2030_ = lean_ctor_get(v___y_2027_, 1);
lean_inc_ref(v_varMap_2030_);
v_assignment_2031_ = lean_ctor_get(v___y_2027_, 13);
lean_inc_ref(v_assignment_2031_);
lean_dec(v___y_2027_);
v___x_2032_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_varMap_2030_);
lean_dec_ref(v_varMap_2030_);
if (v___x_2032_ == 0)
{
lean_object* v_size_2033_; lean_object* v_size_2034_; uint8_t v___x_2035_; 
v_size_2033_ = lean_ctor_get(v_assignment_2031_, 2);
lean_inc(v_size_2033_);
lean_dec_ref(v_assignment_2031_);
v_size_2034_ = lean_ctor_get(v_vars_2029_, 2);
lean_inc(v_size_2034_);
lean_dec_ref(v_vars_2029_);
v___x_2035_ = lean_nat_dec_lt(v_size_2033_, v_size_2034_);
lean_dec(v_size_2034_);
lean_dec(v_size_2033_);
if (v___x_2035_ == 0)
{
lean_object* v___y_2036_; uint8_t v___y_2037_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkModel(v_goal_2019_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_);
v___y_2036_ = _res.v0;
v___y_2037_ = _res.v1;
}
if (v___y_2037_ == 0)
{
lean_object* v___x_2038_; lean_object* v___x_2039_; uint8_t v___x_2040_; 
v___x_2038_ = lean_array_get_size(v___y_2036_);
v___x_2039_ = lean_unsigned_to_nat(0u);
v___x_2040_ = lean_nat_dec_eq(v___x_2038_, v___x_2039_);
if (v___x_2040_ == 0)
{
lean_object* v___x_2041_; size_t v_sz_2042_; size_t v___x_2043_; lean_object* v___y_2044_; uint8_t v___y_2045_; 
v___x_2041_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
v_sz_2042_ = lean_array_size(v___y_2036_);
v___x_2043_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg(v___y_2036_, v_sz_2042_, v___x_2043_, v___x_2041_);
v___y_2044_ = _res.v0;
v___y_2045_ = _res.v1;
}
lean_dec(v___y_2036_);
if (v___y_2045_ == 0)
{
lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; uint8_t v_tag_2050_; 
v___x_2046_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__2));
v___x_2047_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___closed__5));
v___x_2048_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2048_, 0, v___x_2046_);
lean_ctor_set(v___x_2048_, 1, v___x_2047_);
lean_ctor_set(v___x_2048_, 2, v___y_2044_);
v___x_2049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2049_, 0, v___x_2048_);
v_tag_2050_ = 0;
struct lean_results_1 _res = {v___x_2049_, v_tag_2050_};
return _res;
}
else
{
uint8_t v_tag_2051_; 
v_tag_2051_ = 1;
struct lean_results_1 _res = {v___y_2044_, v_tag_2051_};
return _res;
}
}
else
{
lean_object* v___x_2052_; uint8_t v_tag_2053_; 
lean_dec(v___y_2036_);
v___x_2052_ = lean_box(0);
v_tag_2053_ = 0;
struct lean_results_1 _res = {v___x_2052_, v_tag_2053_};
return _res;
}
}
else
{
uint8_t v_tag_2054_; 
v_tag_2054_ = 1;
struct lean_results_1 _res = {v___y_2036_, v_tag_2054_};
return _res;
}
}
else
{
lean_object* v___x_2055_; uint8_t v_tag_2056_; 
lean_dec_ref(v_goal_2019_);
v___x_2055_ = lean_box(0);
v_tag_2056_ = 0;
struct lean_results_1 _res = {v___x_2055_, v_tag_2056_};
return _res;
}
}
else
{
lean_object* v___x_2057_; uint8_t v_tag_2058_; 
lean_dec_ref(v_assignment_2031_);
lean_dec_ref(v_vars_2029_);
lean_dec_ref(v_goal_2019_);
v___x_2057_ = lean_box(0);
v_tag_2058_ = 0;
struct lean_results_1 _res = {v___x_2057_, v_tag_2058_};
return _res;
}
}
else
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; uint8_t v_tag_2063_; 
lean_dec_ref(v_goal_2019_);
v___x_2059_ = lean_io_error_to_string(v___y_2027_);
v___x_2060_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
v___x_2061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
lean_inc(v_ref_2025_);
v___x_2062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2062_, 0, v_ref_2025_);
lean_ctor_set(v___x_2062_, 1, v___x_2061_);
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___x_2062_, v_tag_2063_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f___boxed(lean_object* v_goal_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_){
_start:
{
lean_object* v_res_2070_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f(v_goal_2064_, v_a_2065_, v_a_2066_, v_a_2067_, v_a_2068_);
v_res_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2070_, 0, _res.v0);
}
lean_dec(v_a_2068_);
lean_dec_ref(v_a_2067_);
lean_dec(v_a_2066_);
lean_dec_ref(v_a_2065_);
return v_res_2070_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1(lean_object* v_as_2071_, size_t v_sz_2072_, size_t v_i_2073_, lean_object* v_b_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg(v_as_2071_, v_sz_2072_, v_i_2073_, v_b_2074_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___boxed(lean_object* v_as_2082_, lean_object* v_sz_2083_, lean_object* v_i_2084_, lean_object* v_b_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_){
_start:
{
size_t v_sz_boxed_2091_; size_t v_i_boxed_2092_; lean_object* v_res_2093_; 
v_sz_boxed_2091_ = lean_unbox_usize(v_sz_2083_);
lean_dec(v_sz_2083_);
v_i_boxed_2092_ = lean_unbox_usize(v_i_2084_);
lean_dec(v_i_2084_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1(v_as_2082_, v_sz_boxed_2091_, v_i_boxed_2092_, v_b_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_);
v_res_2093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2093_, 0, _res.v0);
}
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
lean_dec_ref(v_as_2082_);
return v_res_2093_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCutsat(lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_){
_start:
{
lean_object* v___y_2101_; uint8_t v___y_2102_; 
lean_inc_ref(v_a_2094_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_pp_x3f(v_a_2094_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_);
v___y_2101_ = _res.v0;
v___y_2102_ = _res.v1;
}
if (v___y_2102_ == 0)
{
if (lean_obj_tag(v___y_2101_) == 1)
{
lean_object* v_val_2103_; 
v_val_2103_ = lean_ctor_get(v___y_2101_, 0);
lean_inc(v_val_2103_);
lean_dec_ref_known(v___y_2101_, 1);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_val_2103_, v_a_2095_);
}
else
{
lean_object* v___x_2106_; lean_object* v___x_2107_; uint8_t v_tag_2108_; 
lean_dec(v___y_2101_);
v___x_2106_ = lean_box(0);
v___x_2107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2107_, 0, v___x_2106_);
lean_ctor_set(v___x_2107_, 1, v_a_2095_);
v_tag_2108_ = 0;
struct lean_results_1 _res = {v___x_2107_, v_tag_2108_};
return _res;
}
}
else
{
uint8_t v_tag_2109_; 
lean_dec_ref(v_a_2095_);
v_tag_2109_ = 1;
struct lean_results_1 _res = {v___y_2101_, v_tag_2109_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCutsat___boxed(lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_){
_start:
{
lean_object* v_res_2117_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCutsat(v_a_2110_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_);
v_res_2117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2117_, 0, _res.v0);
}
lean_dec(v_a_2115_);
lean_dec_ref(v_a_2114_);
lean_dec(v_a_2113_);
lean_dec_ref(v_a_2112_);
lean_dec_ref(v_a_2110_);
return v_res_2117_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCommRing(lean_object* v_rings_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_){
_start:
{
lean_object* v___y_2126_; uint8_t v___y_2127_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_pp_x3f(v_a_2119_, v_rings_2118_, v_a_2121_, v_a_2122_, v_a_2123_, v_a_2124_);
v___y_2126_ = _res.v0;
v___y_2127_ = _res.v1;
}
if (v___y_2127_ == 0)
{
if (lean_obj_tag(v___y_2126_) == 1)
{
lean_object* v_val_2128_; 
v_val_2128_ = lean_ctor_get(v___y_2126_, 0);
lean_inc(v_val_2128_);
lean_dec_ref_known(v___y_2126_, 1);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_val_2128_, v_a_2120_);
}
else
{
lean_object* v___x_2131_; lean_object* v___x_2132_; uint8_t v_tag_2133_; 
lean_dec(v___y_2126_);
v___x_2131_ = lean_box(0);
v___x_2132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2131_);
lean_ctor_set(v___x_2132_, 1, v_a_2120_);
v_tag_2133_ = 0;
struct lean_results_1 _res = {v___x_2132_, v_tag_2133_};
return _res;
}
}
else
{
uint8_t v_tag_2134_; 
lean_dec_ref(v_a_2120_);
v_tag_2134_ = 1;
struct lean_results_1 _res = {v___y_2126_, v_tag_2134_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCommRing___boxed(lean_object* v_rings_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_){
_start:
{
lean_object* v_res_2143_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCommRing(v_rings_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_);
v_res_2143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2143_, 0, _res.v0);
}
lean_dec(v_a_2141_);
lean_dec_ref(v_a_2140_);
lean_dec(v_a_2139_);
lean_dec_ref(v_a_2138_);
lean_dec_ref(v_a_2136_);
lean_dec_ref(v_rings_2135_);
return v_res_2143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppLinarith(lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_){
_start:
{
lean_object* v___y_2151_; uint8_t v___y_2152_; 
lean_inc_ref(v_a_2144_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_pp_x3f(v_a_2144_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
v___y_2151_ = _res.v0;
v___y_2152_ = _res.v1;
}
if (v___y_2152_ == 0)
{
if (lean_obj_tag(v___y_2151_) == 1)
{
lean_object* v_val_2153_; 
v_val_2153_ = lean_ctor_get(v___y_2151_, 0);
lean_inc(v_val_2153_);
lean_dec_ref_known(v___y_2151_, 1);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_val_2153_, v_a_2145_);
}
else
{
lean_object* v___x_2156_; lean_object* v___x_2157_; uint8_t v_tag_2158_; 
lean_dec(v___y_2151_);
v___x_2156_ = lean_box(0);
v___x_2157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_ctor_set(v___x_2157_, 1, v_a_2145_);
v_tag_2158_ = 0;
struct lean_results_1 _res = {v___x_2157_, v_tag_2158_};
return _res;
}
}
else
{
uint8_t v_tag_2159_; 
lean_dec_ref(v_a_2145_);
v_tag_2159_ = 1;
struct lean_results_1 _res = {v___y_2151_, v_tag_2159_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppLinarith___boxed(lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_){
_start:
{
lean_object* v_res_2167_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppLinarith(v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
v_res_2167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2167_, 0, _res.v0);
}
lean_dec(v_a_2165_);
lean_dec_ref(v_a_2164_);
lean_dec(v_a_2163_);
lean_dec_ref(v_a_2162_);
lean_dec_ref(v_a_2160_);
return v_res_2167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppAC(lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_){
_start:
{
lean_object* v___y_2175_; uint8_t v___y_2176_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_pp_x3f(v_a_2168_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_);
v___y_2175_ = _res.v0;
v___y_2176_ = _res.v1;
}
if (v___y_2176_ == 0)
{
if (lean_obj_tag(v___y_2175_) == 1)
{
lean_object* v_val_2177_; 
v_val_2177_ = lean_ctor_get(v___y_2175_, 0);
lean_inc(v_val_2177_);
lean_dec_ref_known(v___y_2175_, 1);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v_val_2177_, v_a_2169_);
}
else
{
lean_object* v___x_2180_; lean_object* v___x_2181_; uint8_t v_tag_2182_; 
lean_dec(v___y_2175_);
v___x_2180_ = lean_box(0);
v___x_2181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2180_);
lean_ctor_set(v___x_2181_, 1, v_a_2169_);
v_tag_2182_ = 0;
struct lean_results_1 _res = {v___x_2181_, v_tag_2182_};
return _res;
}
}
else
{
uint8_t v_tag_2183_; 
lean_dec_ref(v_a_2169_);
v_tag_2183_ = 1;
struct lean_results_1 _res = {v___y_2175_, v_tag_2183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppAC___boxed(lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_){
_start:
{
lean_object* v_res_2191_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppAC(v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_);
v_res_2191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2191_, 0, _res.v0);
}
lean_dec(v_a_2189_);
lean_dec_ref(v_a_2188_);
lean_dec(v_a_2187_);
lean_dec_ref(v_a_2186_);
lean_dec_ref(v_a_2184_);
return v_res_2191_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__1(void){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2193_ = ((lean_object*)(l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__0));
v___x_2194_ = l_Lean_stringToMessageData(v___x_2193_);
return v___x_2194_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__3(void){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; 
v___x_2196_ = ((lean_object*)(l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__2));
v___x_2197_ = l_Lean_stringToMessageData(v___x_2196_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_ThresholdReached_toConfigItem(lean_object* v_t_2198_){
_start:
{
lean_object* v_name_2199_; lean_object* v_value_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v_name_2199_ = lean_ctor_get(v_t_2198_, 0);
lean_inc_ref(v_name_2199_);
v_value_2200_ = lean_ctor_get(v_t_2198_, 1);
lean_inc(v_value_2200_);
lean_dec_ref(v_t_2198_);
v___x_2201_ = lean_obj_once(&l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__1, &l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__1_once, _init_l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__1);
v___x_2202_ = l_Lean_stringToMessageData(v_name_2199_);
v___x_2203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2201_);
lean_ctor_set(v___x_2203_, 1, v___x_2202_);
v___x_2204_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3, &l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_Goal_ppENodeDecl___closed__3);
v___x_2205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2203_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
v___x_2206_ = l_Nat_reprFast(v_value_2200_);
lean_dec(v_value_2200_);
v___x_2207_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2206_);
v___x_2208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2208_, 0, v___x_2207_);
v___x_2209_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2205_);
lean_ctor_set(v___x_2209_, 1, v___x_2208_);
v___x_2210_ = lean_obj_once(&l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__3, &l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__3_once, _init_l_Lean_Meta_Grind_ThresholdReached_toConfigItem___closed__3);
v___x_2211_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2209_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
return v___x_2211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(lean_object* v_goal_2212_, lean_object* v_as_2213_, size_t v_i_2214_, size_t v_stop_2215_, lean_object* v_b_2216_){
_start:
{
lean_object* v___y_2218_; uint8_t v___x_2222_; 
v___x_2222_ = lean_usize_dec_eq(v_i_2214_, v_stop_2215_);
if (v___x_2222_ == 0)
{
lean_object* v___x_2223_; lean_object* v___x_2224_; 
v___x_2223_ = lean_array_uget_borrowed(v_as_2213_, v_i_2214_);
v___x_2224_ = l_Lean_Meta_Grind_Goal_getENode_x3f(v_goal_2212_, v___x_2223_);
if (lean_obj_tag(v___x_2224_) == 1)
{
lean_object* v_val_2225_; lean_object* v_generation_2226_; uint8_t v___x_2227_; 
v_val_2225_ = lean_ctor_get(v___x_2224_, 0);
lean_inc(v_val_2225_);
lean_dec_ref_known(v___x_2224_, 1);
v_generation_2226_ = lean_ctor_get(v_val_2225_, 8);
lean_inc(v_generation_2226_);
lean_dec(v_val_2225_);
v___x_2227_ = lean_nat_dec_le(v_b_2216_, v_generation_2226_);
if (v___x_2227_ == 0)
{
lean_dec(v_generation_2226_);
v___y_2218_ = v_b_2216_;
goto v___jp_2217_;
}
else
{
lean_dec(v_b_2216_);
v___y_2218_ = v_generation_2226_;
goto v___jp_2217_;
}
}
else
{
lean_dec(v___x_2224_);
v___y_2218_ = v_b_2216_;
goto v___jp_2217_;
}
}
else
{
return v_b_2216_;
}
v___jp_2217_:
{
size_t v___x_2219_; size_t v___x_2220_; 
v___x_2219_ = ((size_t)1ULL);
v___x_2220_ = lean_usize_add(v_i_2214_, v___x_2219_);
v_i_2214_ = v___x_2220_;
v_b_2216_ = v___y_2218_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1___boxed(lean_object* v_goal_2228_, lean_object* v_as_2229_, lean_object* v_i_2230_, lean_object* v_stop_2231_, lean_object* v_b_2232_){
_start:
{
size_t v_i_boxed_2233_; size_t v_stop_boxed_2234_; lean_object* v_res_2235_; 
v_i_boxed_2233_ = lean_unbox_usize(v_i_2230_);
lean_dec(v_i_2230_);
v_stop_boxed_2234_ = lean_unbox_usize(v_stop_2231_);
lean_dec(v_stop_2231_);
v_res_2235_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(v_goal_2228_, v_as_2229_, v_i_boxed_2233_, v_stop_boxed_2234_, v_b_2232_);
lean_dec_ref(v_as_2229_);
lean_dec_ref(v_goal_2228_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__2(lean_object* v_goal_2236_, lean_object* v_x_2237_, lean_object* v_x_2238_){
_start:
{
if (lean_ptr_tag(v_x_2237_) == 0)
{
lean_object* v_cs_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; uint8_t v___x_2242_; 
v_cs_2239_ = lean_ctor_get(v_x_2237_, 0);
v___x_2240_ = lean_unsigned_to_nat(0u);
v___x_2241_ = lean_array_get_size(v_cs_2239_);
v___x_2242_ = lean_nat_dec_lt(v___x_2240_, v___x_2241_);
if (v___x_2242_ == 0)
{
return v_x_2238_;
}
else
{
size_t v___x_2243_; size_t v___x_2244_; lean_object* v___x_2245_; 
v___x_2243_ = ((size_t)0ULL);
v___x_2244_ = lean_usize_of_nat(v___x_2241_);
v___x_2245_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0_spec__1(v_goal_2236_, v_cs_2239_, v___x_2243_, v___x_2244_, v_x_2238_);
return v___x_2245_;
}
}
else
{
lean_object* v_vs_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; uint8_t v___x_2249_; 
v_vs_2246_ = lean_ctor_get(v_x_2237_, 0);
v___x_2247_ = lean_unsigned_to_nat(0u);
v___x_2248_ = lean_array_get_size(v_vs_2246_);
v___x_2249_ = lean_nat_dec_lt(v___x_2247_, v___x_2248_);
if (v___x_2249_ == 0)
{
return v_x_2238_;
}
else
{
size_t v___x_2250_; size_t v___x_2251_; lean_object* v___x_2252_; 
v___x_2250_ = ((size_t)0ULL);
v___x_2251_ = lean_usize_of_nat(v___x_2248_);
v___x_2252_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(v_goal_2236_, v_vs_2246_, v___x_2250_, v___x_2251_, v_x_2238_);
return v___x_2252_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0_spec__1(lean_object* v_goal_2253_, lean_object* v_as_2254_, size_t v_i_2255_, size_t v_stop_2256_, lean_object* v_b_2257_){
_start:
{
uint8_t v___x_2258_; 
v___x_2258_ = lean_usize_dec_eq(v_i_2255_, v_stop_2256_);
if (v___x_2258_ == 0)
{
lean_object* v___x_2259_; lean_object* v___x_2260_; size_t v___x_2261_; size_t v___x_2262_; 
v___x_2259_ = lean_array_uget_borrowed(v_as_2254_, v_i_2255_);
v___x_2260_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__2(v_goal_2253_, v___x_2259_, v_b_2257_);
v___x_2261_ = ((size_t)1ULL);
v___x_2262_ = lean_usize_add(v_i_2255_, v___x_2261_);
v_i_2255_ = v___x_2262_;
v_b_2257_ = v___x_2260_;
goto _start;
}
else
{
return v_b_2257_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0_spec__1___boxed(lean_object* v_goal_2264_, lean_object* v_as_2265_, lean_object* v_i_2266_, lean_object* v_stop_2267_, lean_object* v_b_2268_){
_start:
{
size_t v_i_boxed_2269_; size_t v_stop_boxed_2270_; lean_object* v_res_2271_; 
v_i_boxed_2269_ = lean_unbox_usize(v_i_2266_);
lean_dec(v_i_2266_);
v_stop_boxed_2270_ = lean_unbox_usize(v_stop_2267_);
lean_dec(v_stop_2267_);
v_res_2271_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0_spec__1(v_goal_2264_, v_as_2265_, v_i_boxed_2269_, v_stop_boxed_2270_, v_b_2268_);
lean_dec_ref(v_as_2265_);
lean_dec_ref(v_goal_2264_);
return v_res_2271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__2___boxed(lean_object* v_goal_2272_, lean_object* v_x_2273_, lean_object* v_x_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__2(v_goal_2272_, v_x_2273_, v_x_2274_);
lean_dec_ref(v_x_2273_);
lean_dec_ref(v_goal_2272_);
return v_res_2275_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2276_; 
v___x_2276_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0(lean_object* v_goal_2277_, lean_object* v_x_2278_, size_t v_x_2279_, size_t v_x_2280_, lean_object* v_x_2281_){
_start:
{
if (lean_ptr_tag(v_x_2278_) == 0)
{
lean_object* v_cs_2282_; lean_object* v___x_2283_; size_t v___x_2284_; lean_object* v_j_2285_; lean_object* v___x_2286_; size_t v___x_2287_; size_t v___x_2288_; size_t v___x_2289_; size_t v___x_2290_; size_t v___x_2291_; size_t v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; uint8_t v___x_2297_; 
v_cs_2282_ = lean_ctor_get(v_x_2278_, 0);
v___x_2283_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___closed__0);
v___x_2284_ = lean_usize_shift_right(v_x_2279_, v_x_2280_);
v_j_2285_ = lean_usize_to_nat(v___x_2284_);
v___x_2286_ = lean_array_get_borrowed(v___x_2283_, v_cs_2282_, v_j_2285_);
v___x_2287_ = ((size_t)1ULL);
v___x_2288_ = lean_usize_shift_left(v___x_2287_, v_x_2280_);
v___x_2289_ = lean_usize_sub(v___x_2288_, v___x_2287_);
v___x_2290_ = lean_usize_land(v_x_2279_, v___x_2289_);
v___x_2291_ = ((size_t)5ULL);
v___x_2292_ = lean_usize_sub(v_x_2280_, v___x_2291_);
v___x_2293_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0(v_goal_2277_, v___x_2286_, v___x_2290_, v___x_2292_, v_x_2281_);
v___x_2294_ = lean_unsigned_to_nat(1u);
v___x_2295_ = lean_nat_add(v_j_2285_, v___x_2294_);
lean_dec(v_j_2285_);
v___x_2296_ = lean_array_get_size(v_cs_2282_);
v___x_2297_ = lean_nat_dec_lt(v___x_2295_, v___x_2296_);
if (v___x_2297_ == 0)
{
lean_dec(v___x_2295_);
return v___x_2293_;
}
else
{
size_t v___x_2298_; size_t v___x_2299_; lean_object* v___x_2300_; 
v___x_2298_ = lean_usize_of_nat(v___x_2295_);
lean_dec(v___x_2295_);
v___x_2299_ = lean_usize_of_nat(v___x_2296_);
v___x_2300_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0_spec__1(v_goal_2277_, v_cs_2282_, v___x_2298_, v___x_2299_, v___x_2293_);
return v___x_2300_;
}
}
else
{
lean_object* v_vs_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; uint8_t v___x_2304_; 
v_vs_2301_ = lean_ctor_get(v_x_2278_, 0);
v___x_2302_ = lean_usize_to_nat(v_x_2279_);
v___x_2303_ = lean_array_get_size(v_vs_2301_);
v___x_2304_ = lean_nat_dec_lt(v___x_2302_, v___x_2303_);
if (v___x_2304_ == 0)
{
lean_dec(v___x_2302_);
return v_x_2281_;
}
else
{
size_t v___x_2305_; size_t v___x_2306_; lean_object* v___x_2307_; 
v___x_2305_ = lean_usize_of_nat(v___x_2302_);
lean_dec(v___x_2302_);
v___x_2306_ = lean_usize_of_nat(v___x_2303_);
v___x_2307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(v_goal_2277_, v_vs_2301_, v___x_2305_, v___x_2306_, v_x_2281_);
return v___x_2307_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0___boxed(lean_object* v_goal_2308_, lean_object* v_x_2309_, lean_object* v_x_2310_, lean_object* v_x_2311_, lean_object* v_x_2312_){
_start:
{
size_t v_x_973__boxed_2313_; size_t v_x_974__boxed_2314_; lean_object* v_res_2315_; 
v_x_973__boxed_2313_ = lean_unbox_usize(v_x_2310_);
lean_dec(v_x_2310_);
v_x_974__boxed_2314_ = lean_unbox_usize(v_x_2311_);
lean_dec(v_x_2311_);
v_res_2315_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0(v_goal_2308_, v_x_2309_, v_x_973__boxed_2313_, v_x_974__boxed_2314_, v_x_2312_);
lean_dec_ref(v_x_2309_);
lean_dec_ref(v_goal_2308_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0(lean_object* v_goal_2316_, lean_object* v_t_2317_, lean_object* v_init_2318_, lean_object* v_start_2319_){
_start:
{
lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2320_ = lean_unsigned_to_nat(0u);
v___x_2321_ = lean_nat_dec_eq(v_start_2319_, v___x_2320_);
if (v___x_2321_ == 0)
{
lean_object* v_root_2322_; lean_object* v_tail_2323_; size_t v_shift_2324_; lean_object* v_tailOff_2325_; uint8_t v___x_2326_; 
v_root_2322_ = lean_ctor_get(v_t_2317_, 0);
v_tail_2323_ = lean_ctor_get(v_t_2317_, 1);
v_shift_2324_ = lean_ctor_get_usize(v_t_2317_, 4);
v_tailOff_2325_ = lean_ctor_get(v_t_2317_, 3);
v___x_2326_ = lean_nat_dec_le(v_tailOff_2325_, v_start_2319_);
if (v___x_2326_ == 0)
{
size_t v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; uint8_t v___x_2330_; 
v___x_2327_ = lean_usize_of_nat(v_start_2319_);
v___x_2328_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__0(v_goal_2316_, v_root_2322_, v___x_2327_, v_shift_2324_, v_init_2318_);
v___x_2329_ = lean_array_get_size(v_tail_2323_);
v___x_2330_ = lean_nat_dec_lt(v___x_2320_, v___x_2329_);
if (v___x_2330_ == 0)
{
return v___x_2328_;
}
else
{
size_t v___x_2331_; size_t v___x_2332_; lean_object* v___x_2333_; 
v___x_2331_ = ((size_t)0ULL);
v___x_2332_ = lean_usize_of_nat(v___x_2329_);
v___x_2333_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(v_goal_2316_, v_tail_2323_, v___x_2331_, v___x_2332_, v___x_2328_);
return v___x_2333_;
}
}
else
{
lean_object* v___x_2334_; lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2334_ = lean_nat_sub(v_start_2319_, v_tailOff_2325_);
v___x_2335_ = lean_array_get_size(v_tail_2323_);
v___x_2336_ = lean_nat_dec_lt(v___x_2334_, v___x_2335_);
if (v___x_2336_ == 0)
{
lean_dec(v___x_2334_);
return v_init_2318_;
}
else
{
size_t v___x_2337_; size_t v___x_2338_; lean_object* v___x_2339_; 
v___x_2337_ = lean_usize_of_nat(v___x_2334_);
lean_dec(v___x_2334_);
v___x_2338_ = lean_usize_of_nat(v___x_2335_);
v___x_2339_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(v_goal_2316_, v_tail_2323_, v___x_2337_, v___x_2338_, v_init_2318_);
return v___x_2339_;
}
}
}
else
{
lean_object* v_root_2340_; lean_object* v_tail_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; uint8_t v___x_2344_; 
v_root_2340_ = lean_ctor_get(v_t_2317_, 0);
v_tail_2341_ = lean_ctor_get(v_t_2317_, 1);
v___x_2342_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__2(v_goal_2316_, v_root_2340_, v_init_2318_);
v___x_2343_ = lean_array_get_size(v_tail_2341_);
v___x_2344_ = lean_nat_dec_lt(v___x_2320_, v___x_2343_);
if (v___x_2344_ == 0)
{
return v___x_2342_;
}
else
{
size_t v___x_2345_; size_t v___x_2346_; lean_object* v___x_2347_; 
v___x_2345_ = ((size_t)0ULL);
v___x_2346_ = lean_usize_of_nat(v___x_2343_);
v___x_2347_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0_spec__1(v_goal_2316_, v_tail_2341_, v___x_2345_, v___x_2346_, v___x_2342_);
return v___x_2347_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0___boxed(lean_object* v_goal_2348_, lean_object* v_t_2349_, lean_object* v_init_2350_, lean_object* v_start_2351_){
_start:
{
lean_object* v_res_2352_; 
v_res_2352_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0(v_goal_2348_, v_t_2349_, v_init_2350_, v_start_2351_);
lean_dec(v_start_2351_);
lean_dec_ref(v_t_2349_);
lean_dec_ref(v_goal_2348_);
return v_res_2352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getThresholdsReached(lean_object* v_goal_2368_, lean_object* v_c_2369_, lean_object* v_numBranches_2370_){
_start:
{
lean_object* v_toGoalState_2372_; lean_object* v_exprs_2373_; lean_object* v_numExtInstances_2374_; lean_object* v_ematch_2375_; lean_object* v___x_2376_; lean_object* v_maxGen_2377_; lean_object* v_branches_2378_; lean_object* v_ematch_2379_; lean_object* v_gen_2380_; lean_object* v_instances_2381_; lean_object* v_extInstances_2382_; lean_object* v_ringSteps_2383_; lean_object* v_liaSteps_2384_; lean_object* v_ts_2386_; lean_object* v_ts_2400_; lean_object* v_ts_2410_; lean_object* v_ts_2417_; lean_object* v_numInstances_2423_; lean_object* v_num_2424_; lean_object* v_ts_2426_; lean_object* v_ts_2433_; lean_object* v_ts_2439_; uint8_t v___x_2440_; 
v_toGoalState_2372_ = lean_ctor_get(v_goal_2368_, 0);
v_exprs_2373_ = lean_ctor_get(v_toGoalState_2372_, 2);
v_numExtInstances_2374_ = lean_ctor_get(v_toGoalState_2372_, 13);
v_ematch_2375_ = lean_ctor_get(v_toGoalState_2372_, 14);
v___x_2376_ = lean_unsigned_to_nat(0u);
v_maxGen_2377_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_getThresholdsReached_spec__0(v_goal_2368_, v_exprs_2373_, v___x_2376_, v___x_2376_);
v_branches_2378_ = lean_ctor_get(v_c_2369_, 0);
v_ematch_2379_ = lean_ctor_get(v_c_2369_, 2);
v_gen_2380_ = lean_ctor_get(v_c_2369_, 3);
v_instances_2381_ = lean_ctor_get(v_c_2369_, 5);
v_extInstances_2382_ = lean_ctor_get(v_c_2369_, 7);
v_ringSteps_2383_ = lean_ctor_get(v_c_2369_, 9);
v_liaSteps_2384_ = lean_ctor_get(v_c_2369_, 11);
v_numInstances_2423_ = lean_ctor_get(v_ematch_2375_, 4);
v_num_2424_ = lean_ctor_get(v_ematch_2375_, 6);
v_ts_2439_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__11));
v___x_2440_ = lean_nat_dec_le(v_instances_2381_, v_numInstances_2423_);
if (v___x_2440_ == 0)
{
v_ts_2433_ = v_ts_2439_;
goto v___jp_2432_;
}
else
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v_ts_2444_; 
v___x_2441_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__12));
v___x_2442_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__13));
lean_inc(v_instances_2381_);
v___x_2443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2441_);
lean_ctor_set(v___x_2443_, 1, v_instances_2381_);
lean_ctor_set(v___x_2443_, 2, v___x_2442_);
v_ts_2444_ = lean_array_push(v_ts_2439_, v___x_2443_);
v_ts_2433_ = v_ts_2444_;
goto v___jp_2432_;
}
v___jp_2385_:
{
lean_object* v___x_2387_; lean_object* v___y_2388_; uint8_t v___y_2389_; 
v___x_2387_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(v___x_2387_, v_goal_2368_);
v___y_2388_ = _res.v0;
v___y_2389_ = _res.v1;
}
if (v___y_2389_ == 0)
{
lean_object* v_steps_2390_; uint8_t v___x_2391_; 
v_steps_2390_ = lean_ctor_get(v___y_2388_, 15);
lean_inc(v_steps_2390_);
lean_dec(v___y_2388_);
v___x_2391_ = lean_nat_dec_le(v_liaSteps_2384_, v_steps_2390_);
lean_dec(v_steps_2390_);
if (v___x_2391_ == 0)
{
uint8_t v_tag_2392_; 
v_tag_2392_ = 0;
struct lean_results_1 _res = {v_ts_2386_, v_tag_2392_};
return _res;
}
else
{
lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; uint8_t v_tag_2397_; 
v___x_2393_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__0));
v___x_2394_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__1));
lean_inc(v_liaSteps_2384_);
v___x_2395_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2393_);
lean_ctor_set(v___x_2395_, 1, v_liaSteps_2384_);
lean_ctor_set(v___x_2395_, 2, v___x_2394_);
v___x_2396_ = lean_array_push(v_ts_2386_, v___x_2395_);
v_tag_2397_ = 0;
struct lean_results_1 _res = {v___x_2396_, v_tag_2397_};
return _res;
}
}
else
{
uint8_t v_tag_2398_; 
lean_dec_ref(v_ts_2386_);
v_tag_2398_ = 1;
struct lean_results_1 _res = {v___y_2388_, v_tag_2398_};
return _res;
}
}
v___jp_2399_:
{
lean_object* v___y_2401_; uint8_t v___y_2402_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_ringStepsReached(v_goal_2368_, v_c_2369_);
v___y_2401_ = _res.v0;
v___y_2402_ = _res.v1;
}
if (v___y_2402_ == 0)
{
uint8_t v___x_2403_; 
v___x_2403_ = lean_unbox(v___y_2401_);
lean_dec(v___y_2401_);
if (v___x_2403_ == 0)
{
v_ts_2386_ = v_ts_2400_;
goto v___jp_2385_;
}
else
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; 
v___x_2404_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__2));
v___x_2405_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__3));
lean_inc(v_ringSteps_2383_);
v___x_2406_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2406_, 0, v___x_2404_);
lean_ctor_set(v___x_2406_, 1, v_ringSteps_2383_);
lean_ctor_set(v___x_2406_, 2, v___x_2405_);
v___x_2407_ = lean_array_push(v_ts_2400_, v___x_2406_);
v_ts_2386_ = v___x_2407_;
goto v___jp_2385_;
}
}
else
{
uint8_t v_tag_2408_; 
lean_dec_ref(v_ts_2400_);
v_tag_2408_ = 1;
struct lean_results_1 _res = {v___y_2401_, v_tag_2408_};
return _res;
}
}
v___jp_2409_:
{
uint8_t v___x_2411_; 
v___x_2411_ = lean_nat_dec_le(v_gen_2380_, v_maxGen_2377_);
lean_dec(v_maxGen_2377_);
if (v___x_2411_ == 0)
{
v_ts_2400_ = v_ts_2410_;
goto v___jp_2399_;
}
else
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v_ts_2415_; 
v___x_2412_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__4));
v___x_2413_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__5));
lean_inc(v_gen_2380_);
v___x_2414_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2412_);
lean_ctor_set(v___x_2414_, 1, v_gen_2380_);
lean_ctor_set(v___x_2414_, 2, v___x_2413_);
v_ts_2415_ = lean_array_push(v_ts_2410_, v___x_2414_);
v_ts_2400_ = v_ts_2415_;
goto v___jp_2399_;
}
}
v___jp_2416_:
{
uint8_t v___x_2418_; 
v___x_2418_ = lean_nat_dec_le(v_branches_2378_, v_numBranches_2370_);
if (v___x_2418_ == 0)
{
v_ts_2410_ = v_ts_2417_;
goto v___jp_2409_;
}
else
{
lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v_ts_2422_; 
v___x_2419_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__6));
v___x_2420_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__7));
lean_inc(v_branches_2378_);
v___x_2421_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2421_, 0, v___x_2419_);
lean_ctor_set(v___x_2421_, 1, v_branches_2378_);
lean_ctor_set(v___x_2421_, 2, v___x_2420_);
v_ts_2422_ = lean_array_push(v_ts_2417_, v___x_2421_);
v_ts_2410_ = v_ts_2422_;
goto v___jp_2409_;
}
}
v___jp_2425_:
{
uint8_t v___x_2427_; 
v___x_2427_ = lean_nat_dec_le(v_ematch_2379_, v_num_2424_);
if (v___x_2427_ == 0)
{
v_ts_2417_ = v_ts_2426_;
goto v___jp_2416_;
}
else
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v_ts_2431_; 
v___x_2428_ = ((lean_object*)(l_Lean_Meta_Grind_ppEMatchTheorems___closed__0));
v___x_2429_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__8));
lean_inc(v_ematch_2379_);
v___x_2430_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2428_);
lean_ctor_set(v___x_2430_, 1, v_ematch_2379_);
lean_ctor_set(v___x_2430_, 2, v___x_2429_);
v_ts_2431_ = lean_array_push(v_ts_2426_, v___x_2430_);
v_ts_2417_ = v_ts_2431_;
goto v___jp_2416_;
}
}
v___jp_2432_:
{
uint8_t v___x_2434_; 
v___x_2434_ = lean_nat_dec_le(v_extInstances_2382_, v_numExtInstances_2374_);
if (v___x_2434_ == 0)
{
v_ts_2426_ = v_ts_2433_;
goto v___jp_2425_;
}
else
{
lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v_ts_2438_; 
v___x_2435_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__9));
v___x_2436_ = ((lean_object*)(l_Lean_Meta_Grind_getThresholdsReached___closed__10));
lean_inc(v_extInstances_2382_);
v___x_2437_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2435_);
lean_ctor_set(v___x_2437_, 1, v_extInstances_2382_);
lean_ctor_set(v___x_2437_, 2, v___x_2436_);
v_ts_2438_ = lean_array_push(v_ts_2433_, v___x_2437_);
v_ts_2426_ = v_ts_2438_;
goto v___jp_2425_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getThresholdsReached___boxed(lean_object* v_goal_2445_, lean_object* v_c_2446_, lean_object* v_numBranches_2447_, lean_object* v_a_2448_){
_start:
{
lean_object* v_res_2449_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getThresholdsReached(v_goal_2445_, v_c_2446_, v_numBranches_2447_);
v_res_2449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2449_, 0, _res.v0);
}
lean_dec(v_numBranches_2447_);
lean_dec_ref(v_c_2446_);
lean_dec_ref(v_goal_2445_);
return v_res_2449_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; 
v___x_2454_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__2));
v___x_2455_ = l_Lean_stringToMessageData(v___x_2454_);
return v___x_2455_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__5(void){
_start:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2457_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__4));
v___x_2458_ = l_Lean_stringToMessageData(v___x_2457_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0(size_t v_sz_2459_, size_t v_i_2460_, lean_object* v_bs_2461_){
_start:
{
uint8_t v___x_2462_; 
v___x_2462_ = lean_usize_dec_lt(v_i_2460_, v_sz_2459_);
if (v___x_2462_ == 0)
{
return v_bs_2461_;
}
else
{
lean_object* v_v_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; double v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v_descr_2469_; lean_object* v___x_2470_; lean_object* v_bs_x27_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; size_t v___x_2481_; size_t v___x_2482_; lean_object* v___x_2483_; 
v_v_2463_ = lean_array_uget(v_bs_2461_, v_i_2460_);
v___x_2464_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__1));
v___x_2465_ = lean_box(0);
v___x_2466_ = lean_float_of_bits(0ULL);
v___x_2467_ = ((lean_object*)(l_Lean_Meta_Grind_ppGoals___closed__0));
v___x_2468_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2468_, 0, v___x_2464_);
lean_ctor_set(v___x_2468_, 1, v___x_2465_);
lean_ctor_set(v___x_2468_, 2, v___x_2467_);
lean_ctor_set_float(v___x_2468_, sizeof(void*)*3, v___x_2466_);
lean_ctor_set_float(v___x_2468_, sizeof(void*)*3 + 8, v___x_2466_);
lean_ctor_set_uint8(v___x_2468_, sizeof(void*)*3 + 16, v___x_2462_);
v_descr_2469_ = lean_ctor_get(v_v_2463_, 2);
v___x_2470_ = lean_unsigned_to_nat(0u);
v_bs_x27_2471_ = lean_array_uset(v_bs_2461_, v_i_2460_, v___x_2470_);
v___x_2472_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__3);
lean_inc_ref(v_descr_2469_);
v___x_2473_ = l_Lean_stringToMessageData(v_descr_2469_);
v___x_2474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2472_);
lean_ctor_set(v___x_2474_, 1, v___x_2473_);
v___x_2475_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___closed__5);
v___x_2476_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2474_);
lean_ctor_set(v___x_2476_, 1, v___x_2475_);
v___x_2477_ = l_Lean_Meta_Grind_ThresholdReached_toConfigItem(v_v_2463_);
v___x_2478_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2476_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
v___x_2479_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
v___x_2480_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2468_);
lean_ctor_set(v___x_2480_, 1, v___x_2478_);
lean_ctor_set(v___x_2480_, 2, v___x_2479_);
v___x_2481_ = ((size_t)1ULL);
v___x_2482_ = lean_usize_add(v_i_2460_, v___x_2481_);
v___x_2483_ = lean_array_uset(v_bs_x27_2471_, v_i_2460_, v___x_2480_);
v_i_2460_ = v___x_2482_;
v_bs_2461_ = v___x_2483_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0___boxed(lean_object* v_sz_2485_, lean_object* v_i_2486_, lean_object* v_bs_2487_){
_start:
{
size_t v_sz_boxed_2488_; size_t v_i_boxed_2489_; lean_object* v_res_2490_; 
v_sz_boxed_2488_ = lean_unbox_usize(v_sz_2485_);
lean_dec(v_sz_2485_);
v_i_boxed_2489_ = lean_unbox_usize(v_i_2486_);
lean_dec(v_i_2486_);
v_res_2490_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0(v_sz_boxed_2488_, v_i_boxed_2489_, v_bs_2487_);
return v_res_2490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg(lean_object* v_c_2505_, lean_object* v_numBranches_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_){
_start:
{
lean_object* v_ref_2511_; lean_object* v___y_2512_; uint8_t v___y_2513_; 
v_ref_2511_ = lean_ctor_get(v_a_2509_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getThresholdsReached(v_a_2507_, v_c_2505_, v_numBranches_2506_);
v___y_2512_ = _res.v0;
v___y_2513_ = _res.v1;
}
if (v___y_2513_ == 0)
{
lean_object* v___x_2514_; lean_object* v___x_2515_; uint8_t v___x_2516_; 
v___x_2514_ = lean_array_get_size(v___y_2512_);
v___x_2515_ = lean_unsigned_to_nat(0u);
v___x_2516_ = lean_nat_dec_eq(v___x_2514_, v___x_2515_);
if (v___x_2516_ == 0)
{
size_t v_sz_2517_; size_t v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v_sz_2517_ = lean_array_size(v___y_2512_);
v___x_2518_ = ((size_t)0ULL);
v___x_2519_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds_spec__0(v_sz_2517_, v___x_2518_, v___y_2512_);
v___x_2520_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__2));
v___x_2521_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___closed__5));
v___x_2522_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2520_);
lean_ctor_set(v___x_2522_, 1, v___x_2521_);
lean_ctor_set(v___x_2522_, 2, v___x_2519_);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v___x_2522_, v_a_2508_);
}
else
{
lean_object* v___x_2525_; lean_object* v___x_2526_; uint8_t v_tag_2527_; 
lean_dec(v___y_2512_);
v___x_2525_ = lean_box(0);
v___x_2526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2526_, 0, v___x_2525_);
lean_ctor_set(v___x_2526_, 1, v_a_2508_);
v_tag_2527_ = 0;
struct lean_results_1 _res = {v___x_2526_, v_tag_2527_};
return _res;
}
}
else
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; uint8_t v_tag_2532_; 
lean_dec_ref(v_a_2508_);
v___x_2528_ = lean_io_error_to_string(v___y_2512_);
v___x_2529_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2528_);
v___x_2530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
lean_inc(v_ref_2511_);
v___x_2531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2531_, 0, v_ref_2511_);
lean_ctor_set(v___x_2531_, 1, v___x_2530_);
v_tag_2532_ = 1;
struct lean_results_1 _res = {v___x_2531_, v_tag_2532_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg___boxed(lean_object* v_c_2533_, lean_object* v_numBranches_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
lean_object* v_res_2539_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg(v_c_2533_, v_numBranches_2534_, v_a_2535_, v_a_2536_, v_a_2537_);
v_res_2539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2539_, 0, _res.v0);
}
lean_dec_ref(v_a_2537_);
lean_dec_ref(v_a_2535_);
lean_dec(v_numBranches_2534_);
lean_dec_ref(v_c_2533_);
return v_res_2539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds(lean_object* v_c_2540_, lean_object* v_numBranches_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg(v_c_2540_, v_numBranches_2541_, v_a_2542_, v_a_2543_, v_a_2546_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___boxed(lean_object* v_c_2551_, lean_object* v_numBranches_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_){
_start:
{
lean_object* v_res_2560_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds(v_c_2551_, v_numBranches_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_);
v_res_2560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2560_, 0, _res.v0);
}
lean_dec(v_a_2558_);
lean_dec_ref(v_a_2557_);
lean_dec(v_a_2556_);
lean_dec_ref(v_a_2555_);
lean_dec_ref(v_a_2553_);
lean_dec(v_numBranches_2552_);
lean_dec_ref(v_c_2551_);
return v_res_2560_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; 
v___x_2571_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__3));
v___x_2572_ = l_Lean_stringToMessageData(v___x_2571_);
return v___x_2572_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2573_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_pp_x3f_spec__1___redArg___closed__2));
v___x_2574_ = l_Lean_stringToMessageData(v___x_2573_);
return v___x_2574_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_2576_; lean_object* v___x_2577_; 
v___x_2576_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__6));
v___x_2577_ = l_Lean_stringToMessageData(v___x_2576_);
return v___x_2577_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__9(void){
_start:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2579_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__8));
v___x_2580_ = l_Lean_stringToMessageData(v___x_2579_);
return v___x_2580_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg(lean_object* v_as_x27_2581_, lean_object* v_b_2582_, lean_object* v___y_2583_){
_start:
{
if (!lean_is_scalar(v_as_x27_2581_))
{
lean_object* v_head_2587_; lean_object* v_tail_2588_; lean_object* v_expr_2589_; lean_object* v_i_2590_; lean_object* v_num_2591_; lean_object* v_source_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; 
v_head_2587_ = lean_ctor_get(v_as_x27_2581_, 0);
v_tail_2588_ = lean_ctor_get(v_as_x27_2581_, 1);
v_expr_2589_ = lean_ctor_get(v_head_2587_, 0);
v_i_2590_ = lean_ctor_get(v_head_2587_, 1);
v_num_2591_ = lean_ctor_get(v_head_2587_, 2);
v_source_2592_ = lean_ctor_get(v_head_2587_, 3);
v___x_2593_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
v___x_2594_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__2));
v___x_2595_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__4);
v___x_2596_ = lean_unsigned_to_nat(1u);
v___x_2597_ = lean_nat_add(v_i_2590_, v___x_2596_);
v___x_2598_ = l_Nat_reprFast(v___x_2597_);
lean_dec(v___x_2597_);
v___x_2599_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2599_, 0, v___x_2598_);
v___x_2600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2600_, 0, v___x_2599_);
v___x_2601_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2601_, 0, v___x_2595_);
lean_ctor_set(v___x_2601_, 1, v___x_2600_);
v___x_2602_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__5, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__5);
v___x_2603_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2603_, 0, v___x_2601_);
lean_ctor_set(v___x_2603_, 1, v___x_2602_);
v___x_2604_ = l_Nat_reprFast(v_num_2591_);
v___x_2605_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2605_, 0, v___x_2604_);
v___x_2606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2605_);
v___x_2607_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2603_);
lean_ctor_set(v___x_2607_, 1, v___x_2606_);
v___x_2608_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__7, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__7);
v___x_2609_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2609_, 0, v___x_2607_);
lean_ctor_set(v___x_2609_, 1, v___x_2608_);
lean_inc_ref(v_expr_2589_);
v___x_2610_ = l_Lean_MessageData_ofExpr(v_expr_2589_);
v___x_2611_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___x_2609_);
lean_ctor_set(v___x_2611_, 1, v___x_2610_);
v___x_2612_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__9, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__9_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__9);
lean_inc(v_source_2592_);
v___x_2613_ = l_Lean_Meta_Grind_SplitSource_toMessageData(v_source_2592_);
v___x_2614_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2612_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
v___x_2615_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2594_);
lean_ctor_set(v___x_2615_, 1, v___x_2614_);
lean_ctor_set(v___x_2615_, 2, v___x_2593_);
v___x_2616_ = lean_mk_empty_array_with_capacity(v___x_2596_);
v___x_2617_ = lean_array_push(v___x_2616_, v___x_2615_);
v___x_2618_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2594_);
lean_ctor_set(v___x_2618_, 1, v___x_2611_);
lean_ctor_set(v___x_2618_, 2, v___x_2617_);
v___x_2619_ = lean_array_push(v_b_2582_, v___x_2618_);
v_as_x27_2581_ = v_tail_2588_;
v_b_2582_ = v___x_2619_;
goto _start;
}
else
{
lean_object* v___x_2585_; uint8_t v_tag_2586_; 
v___x_2585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2585_, 0, v_b_2582_);
lean_ctor_set(v___x_2585_, 1, v___y_2583_);
v_tag_2586_ = 0;
struct lean_results_1 _res = {v___x_2585_, v_tag_2586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___boxed(lean_object* v_as_x27_2622_, lean_object* v_b_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v_res_2626_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg(v_as_x27_2622_, v_b_2623_, v___y_2624_);
v_res_2626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2626_, 0, _res.v0);
}
lean_dec(v_as_x27_2622_);
return v_res_2626_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace(lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_toGoalState_2639_; lean_object* v_split_2640_; lean_object* v_trace_2641_; uint8_t v___x_2642_; 
v_toGoalState_2639_ = lean_ctor_get(v_a_2632_, 0);
v_split_2640_ = lean_ctor_get(v_toGoalState_2639_, 16);
v_trace_2641_ = lean_ctor_get(v_split_2640_, 3);
v___x_2642_ = l_List_isEmpty___redArg(v_trace_2641_);
if (v___x_2642_ == 0)
{
lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___y_2645_; uint8_t v___y_2646_; lean_object* v_fst_2647_; lean_object* v_snd_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
v___x_2643_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
lean_inc(v_trace_2641_);
v___x_2644_ = l_List_reverse___redArg(v_trace_2641_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg(v___x_2644_, v___x_2643_, v_a_2633_);
v___y_2645_ = _res.v0;
v___y_2646_ = _res.v1;
}
lean_dec(v___x_2644_);
v_fst_2647_ = lean_ctor_get(v___y_2645_, 0);
lean_inc(v_fst_2647_);
v_snd_2648_ = lean_ctor_get(v___y_2645_, 1);
lean_inc(v_snd_2648_);
lean_dec(v___y_2645_);
v___x_2649_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg___closed__2));
v___x_2650_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___closed__2));
v___x_2651_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2651_, 0, v___x_2649_);
lean_ctor_set(v___x_2651_, 1, v___x_2650_);
lean_ctor_set(v___x_2651_, 2, v_fst_2647_);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v___x_2651_, v_snd_2648_);
}
else
{
lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v_tag_2656_; 
v___x_2654_ = lean_box(0);
v___x_2655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2655_, 0, v___x_2654_);
lean_ctor_set(v___x_2655_, 1, v_a_2633_);
v_tag_2656_ = 0;
struct lean_results_1 _res = {v___x_2655_, v_tag_2656_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace___boxed(lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_){
_start:
{
lean_object* v_res_2664_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace(v_a_2657_, v_a_2658_, v_a_2659_, v_a_2660_, v_a_2661_, v_a_2662_);
v_res_2664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2664_, 0, _res.v0);
}
lean_dec(v_a_2662_);
lean_dec_ref(v_a_2661_);
lean_dec(v_a_2660_);
lean_dec_ref(v_a_2659_);
lean_dec_ref(v_a_2657_);
return v_res_2664_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0(lean_object* v_as_2665_, lean_object* v_as_x27_2666_, lean_object* v_b_2667_, lean_object* v_a_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___redArg(v_as_x27_2666_, v_b_2667_, v___y_2670_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0___boxed(lean_object* v_as_2678_, lean_object* v_as_x27_2679_, lean_object* v_b_2680_, lean_object* v_a_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
lean_object* v_res_2689_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace_spec__0(v_as_2678_, v_as_x27_2679_, v_b_2680_, v_a_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_);
v_res_2689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2689_, 0, _res.v0);
}
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
lean_dec(v___y_2685_);
lean_dec_ref(v___y_2684_);
lean_dec_ref(v___y_2682_);
lean_dec(v_as_x27_2679_);
lean_dec(v_as_2678_);
return v_res_2689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go_spec__0(size_t v_sz_2690_, size_t v_i_2691_, lean_object* v_bs_2692_){
_start:
{
uint8_t v___x_2693_; 
v___x_2693_ = lean_usize_dec_lt(v_i_2691_, v_sz_2690_);
if (v___x_2693_ == 0)
{
return v_bs_2692_;
}
else
{
lean_object* v_v_2694_; lean_object* v_prop_2695_; lean_object* v___x_2696_; lean_object* v_bs_x27_2697_; size_t v___x_2698_; size_t v___x_2699_; lean_object* v___x_2700_; 
v_v_2694_ = lean_array_uget_borrowed(v_bs_2692_, v_i_2691_);
v_prop_2695_ = lean_ctor_get(v_v_2694_, 1);
lean_inc_ref(v_prop_2695_);
v___x_2696_ = lean_unsigned_to_nat(0u);
v_bs_x27_2697_ = lean_array_uset(v_bs_2692_, v_i_2691_, v___x_2696_);
v___x_2698_ = ((size_t)1ULL);
v___x_2699_ = lean_usize_add(v_i_2691_, v___x_2698_);
v___x_2700_ = lean_array_uset(v_bs_x27_2697_, v_i_2691_, v_prop_2695_);
v_i_2691_ = v___x_2699_;
v_bs_2692_ = v___x_2700_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go_spec__0___boxed(lean_object* v_sz_2702_, lean_object* v_i_2703_, lean_object* v_bs_2704_){
_start:
{
size_t v_sz_boxed_2705_; size_t v_i_boxed_2706_; lean_object* v_res_2707_; 
v_sz_boxed_2705_ = lean_unbox_usize(v_sz_2702_);
lean_dec(v_sz_2702_);
v_i_boxed_2706_ = lean_unbox_usize(v_i_2703_);
lean_dec(v_i_2703_);
v_res_2707_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go_spec__0(v_sz_boxed_2705_, v_i_boxed_2706_, v_bs_2704_);
return v_res_2707_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go(lean_object* v_goal_2716_, lean_object* v_config_2717_, lean_object* v_rings_2718_, lean_object* v_numBranches_2719_, uint8_t v_collapsedMain_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_){
_start:
{
lean_object* v___y_2729_; lean_object* v___y_2730_; lean_object* v___y_2731_; lean_object* v___y_2732_; lean_object* v___y_2733_; lean_object* v___y_2734_; lean_object* v_toGoalState_2758_; lean_object* v_facts_2759_; lean_object* v_relevance_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___y_2766_; uint8_t v___y_2767_; lean_object* v_snd_2768_; lean_object* v_skipped_2769_; uint8_t v___x_2770_; 
v_toGoalState_2758_ = lean_ctor_get(v_goal_2716_, 0);
lean_inc_ref(v_toGoalState_2758_);
lean_dec_ref(v_goal_2716_);
v_facts_2759_ = lean_ctor_get(v_toGoalState_2758_, 11);
lean_inc_ref(v_facts_2759_);
v_relevance_2760_ = lean_ctor_get(v_toGoalState_2758_, 21);
lean_inc_ref(v_relevance_2760_);
lean_dec_ref(v_toGoalState_2758_);
v___x_2761_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__1));
v___x_2762_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__2));
v___x_2763_ = l_Lean_PersistentArray_toArray___redArg(v_facts_2759_);
lean_dec_ref(v_facts_2759_);
v___x_2764_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs_spec__6___redArg___closed__2));
v___x_2765_ = l_Lean_Meta_Grind_ppExprArray(v___x_2761_, v___x_2762_, v___x_2763_, v___x_2764_, v_collapsedMain_2720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v___x_2765_, v_a_2722_);
v___y_2766_ = _res.v0;
v___y_2767_ = _res.v1;
}
v_snd_2768_ = lean_ctor_get(v___y_2766_, 1);
lean_inc(v_snd_2768_);
lean_dec(v___y_2766_);
v_skipped_2769_ = lean_ctor_get(v_relevance_2760_, 1);
lean_inc(v_skipped_2769_);
lean_dec_ref(v_relevance_2760_);
v___x_2770_ = l_List_isEmpty___redArg(v_skipped_2769_);
if (v___x_2770_ == 0)
{
uint8_t v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; size_t v_sz_2774_; size_t v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___y_2780_; uint8_t v___y_2781_; lean_object* v_snd_2782_; 
v___x_2771_ = 1;
v___x_2772_ = l_List_reverse___redArg(v_skipped_2769_);
v___x_2773_ = lean_array_mk(v___x_2772_);
v_sz_2774_ = lean_array_size(v___x_2773_);
v___x_2775_ = ((size_t)0ULL);
v___x_2776_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go_spec__0(v_sz_2774_, v___x_2775_, v___x_2773_);
v___x_2777_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__4));
v___x_2778_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___closed__5));
v___x_2779_ = l_Lean_Meta_Grind_ppExprArray(v___x_2777_, v___x_2778_, v___x_2776_, v___x_2764_, v___x_2771_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_pushMsg___redArg(v___x_2779_, v_snd_2768_);
v___y_2780_ = _res.v0;
v___y_2781_ = _res.v1;
}
v_snd_2782_ = lean_ctor_get(v___y_2780_, 1);
lean_inc(v_snd_2782_);
lean_dec(v___y_2780_);
v___y_2729_ = v_a_2721_;
v___y_2730_ = v_snd_2782_;
v___y_2731_ = v_a_2723_;
v___y_2732_ = v_a_2724_;
v___y_2733_ = v_a_2725_;
v___y_2734_ = v_a_2726_;
goto v___jp_2728_;
}
else
{
lean_dec(v_skipped_2769_);
v___y_2729_ = v_a_2721_;
v___y_2730_ = v_snd_2768_;
v___y_2731_ = v_a_2723_;
v___y_2732_ = v_a_2724_;
v___y_2733_ = v_a_2725_;
v___y_2734_ = v_a_2726_;
goto v___jp_2728_;
}
v___jp_2728_:
{
lean_object* v___y_2735_; uint8_t v___y_2736_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppEqcs(v_collapsedMain_2720_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2735_ = _res.v0;
v___y_2736_ = _res.v1;
}
if (v___y_2736_ == 0)
{
lean_object* v_snd_2737_; lean_object* v___y_2738_; uint8_t v___y_2739_; 
v_snd_2737_ = lean_ctor_get(v___y_2735_, 1);
lean_inc(v_snd_2737_);
lean_dec(v___y_2735_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCasesTrace(v___y_2729_, v_snd_2737_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2738_ = _res.v0;
v___y_2739_ = _res.v1;
}
if (v___y_2739_ == 0)
{
lean_object* v_snd_2740_; lean_object* v___y_2741_; uint8_t v___y_2742_; 
v_snd_2740_ = lean_ctor_get(v___y_2738_, 1);
lean_inc(v_snd_2740_);
lean_dec(v___y_2738_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppActiveTheoremPatterns(v___y_2729_, v_snd_2740_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2741_ = _res.v0;
v___y_2742_ = _res.v1;
}
if (v___y_2742_ == 0)
{
lean_object* v_snd_2743_; lean_object* v___y_2744_; uint8_t v___y_2745_; 
v_snd_2743_ = lean_ctor_get(v___y_2741_, 1);
lean_inc(v_snd_2743_);
lean_dec(v___y_2741_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCutsat(v___y_2729_, v_snd_2743_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2744_ = _res.v0;
v___y_2745_ = _res.v1;
}
if (v___y_2745_ == 0)
{
lean_object* v_snd_2746_; lean_object* v___y_2747_; uint8_t v___y_2748_; 
v_snd_2746_ = lean_ctor_get(v___y_2744_, 1);
lean_inc(v_snd_2746_);
lean_dec(v___y_2744_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppLinarith(v___y_2729_, v_snd_2746_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2747_ = _res.v0;
v___y_2748_ = _res.v1;
}
if (v___y_2748_ == 0)
{
lean_object* v_snd_2749_; lean_object* v___y_2750_; uint8_t v___y_2751_; 
v_snd_2749_ = lean_ctor_get(v___y_2747_, 1);
lean_inc(v_snd_2749_);
lean_dec(v___y_2747_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppCommRing(v_rings_2718_, v___y_2729_, v_snd_2749_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2750_ = _res.v0;
v___y_2751_ = _res.v1;
}
if (v___y_2751_ == 0)
{
lean_object* v_snd_2752_; lean_object* v___y_2753_; uint8_t v___y_2754_; 
v_snd_2752_ = lean_ctor_get(v___y_2750_, 1);
lean_inc(v_snd_2752_);
lean_dec(v___y_2750_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppAC(v___y_2729_, v_snd_2752_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2753_ = _res.v0;
v___y_2754_ = _res.v1;
}
if (v___y_2754_ == 0)
{
lean_object* v_snd_2755_; 
v_snd_2755_ = lean_ctor_get(v___y_2753_, 1);
lean_inc(v_snd_2755_);
lean_dec(v___y_2753_);
return l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_ppThresholds___redArg(v_config_2717_, v_numBranches_2719_, v___y_2729_, v_snd_2755_, v___y_2733_);
}
else
{
struct lean_results_1 _res = {v___y_2753_, v___y_2754_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2750_, v___y_2751_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2747_, v___y_2748_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2744_, v___y_2745_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2741_, v___y_2742_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2738_, v___y_2739_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2735_, v___y_2736_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go___boxed(lean_object* v_goal_2783_, lean_object* v_config_2784_, lean_object* v_rings_2785_, lean_object* v_numBranches_2786_, lean_object* v_collapsedMain_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_){
_start:
{
uint8_t v_collapsedMain_boxed_2795_; lean_object* v_res_2796_; 
v_collapsedMain_boxed_2795_ = lean_unbox(v_collapsedMain_2787_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go(v_goal_2783_, v_config_2784_, v_rings_2785_, v_numBranches_2786_, v_collapsedMain_boxed_2795_, v_a_2788_, v_a_2789_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_);
v_res_2796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2796_, 0, _res.v0);
}
lean_dec(v_a_2793_);
lean_dec_ref(v_a_2792_);
lean_dec(v_a_2791_);
lean_dec_ref(v_a_2790_);
lean_dec_ref(v_a_2788_);
lean_dec(v_numBranches_2786_);
lean_dec_ref(v_rings_2785_);
lean_dec_ref(v_config_2784_);
return v_res_2796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_goalDiagToMessageData(lean_object* v_goal_2806_, lean_object* v_config_2807_, lean_object* v_rings_2808_, lean_object* v_numBranches_2809_, lean_object* v_header_2810_, uint8_t v_collapsedMain_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_){
_start:
{
lean_object* v___x_2817_; lean_object* v___y_2818_; uint8_t v___y_2819_; 
v___x_2817_ = ((lean_object*)(l_Lean_toTraceElem___at___00Lean_Meta_Grind_ppExprArray_spec__0___closed__0));
lean_inc_ref(v_goal_2806_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_goalDiagToMessageData_go(v_goal_2806_, v_config_2807_, v_rings_2808_, v_numBranches_2809_, v_collapsedMain_2811_, v_goal_2806_, v___x_2817_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_);
v___y_2818_ = _res.v0;
v___y_2819_ = _res.v1;
}
lean_dec_ref(v_goal_2806_);
if (v___y_2819_ == 0)
{
lean_object* v_snd_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; uint8_t v_tag_2825_; 
v_snd_2820_ = lean_ctor_get(v___y_2818_, 1);
lean_inc(v_snd_2820_);
lean_dec(v___y_2818_);
v___x_2821_ = ((lean_object*)(l_Lean_Meta_Grind_goalDiagToMessageData___closed__2));
v___x_2822_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2822_, 0, v_header_2810_);
v___x_2823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2823_, 0, v___x_2822_);
v___x_2824_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2821_);
lean_ctor_set(v___x_2824_, 1, v___x_2823_);
lean_ctor_set(v___x_2824_, 2, v_snd_2820_);
v_tag_2825_ = 0;
struct lean_results_1 _res = {v___x_2824_, v_tag_2825_};
return _res;
}
else
{
uint8_t v_tag_2826_; 
lean_dec_ref(v_header_2810_);
v_tag_2826_ = 1;
struct lean_results_1 _res = {v___y_2818_, v_tag_2826_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_goalDiagToMessageData___boxed(lean_object* v_goal_2827_, lean_object* v_config_2828_, lean_object* v_rings_2829_, lean_object* v_numBranches_2830_, lean_object* v_header_2831_, lean_object* v_collapsedMain_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_){
_start:
{
uint8_t v_collapsedMain_boxed_2838_; lean_object* v_res_2839_; 
v_collapsedMain_boxed_2838_ = lean_unbox(v_collapsedMain_2832_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_goalDiagToMessageData(v_goal_2827_, v_config_2828_, v_rings_2829_, v_numBranches_2830_, v_header_2831_, v_collapsedMain_boxed_2838_, v_a_2833_, v_a_2834_, v_a_2835_, v_a_2836_);
v_res_2839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2839_, 0, _res.v0);
}
lean_dec(v_a_2836_);
lean_dec_ref(v_a_2835_);
lean_dec(v_a_2834_);
lean_dec_ref(v_a_2833_);
lean_dec(v_numBranches_2830_);
lean_dec_ref(v_rings_2829_);
lean_dec_ref(v_config_2828_);
return v_res_2839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Meta_Grind_goalToMessageData_spec__0(lean_object* v_msgData_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_){
_start:
{
lean_object* v___x_2846_; lean_object* v_env_2847_; uint8_t v___x_2848_; lean_object* v_env_2849_; lean_object* v___x_2850_; lean_object* v_toCold_2851_; lean_object* v_mctx_2852_; lean_object* v_lctx_2853_; lean_object* v_options_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; uint8_t v_tag_2857_; 
v___x_2846_ = lean_st_ref_get(v___y_2844_);
v_env_2847_ = lean_ctor_get(v___x_2846_, 0);
lean_inc_ref(v_env_2847_);
lean_dec(v___x_2846_);
v___x_2848_ = 0;
v_env_2849_ = l_Lean_Environment_setRecordingDeps(v_env_2847_, v___x_2848_);
v___x_2850_ = lean_st_ref_get(v___y_2842_);
v_toCold_2851_ = lean_ctor_get(v___y_2843_, 0);
v_mctx_2852_ = lean_ctor_get(v___x_2850_, 0);
lean_inc_ref(v_mctx_2852_);
lean_dec(v___x_2850_);
v_lctx_2853_ = lean_ctor_get(v___y_2841_, 2);
v_options_2854_ = lean_ctor_get(v_toCold_2851_, 2);
lean_inc_ref(v_options_2854_);
lean_inc_ref(v_lctx_2853_);
v___x_2855_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2855_, 0, v_env_2849_);
lean_ctor_set(v___x_2855_, 1, v_mctx_2852_);
lean_ctor_set(v___x_2855_, 2, v_lctx_2853_);
lean_ctor_set(v___x_2855_, 3, v_options_2854_);
v___x_2856_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2856_, 0, v___x_2855_);
lean_ctor_set(v___x_2856_, 1, v_msgData_2840_);
v_tag_2857_ = 0;
struct lean_results_1 _res = {v___x_2856_, v_tag_2857_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Meta_Grind_goalToMessageData_spec__0___boxed(lean_object* v_msgData_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_){
_start:
{
lean_object* v_res_2864_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Grind_goalToMessageData_spec__0(v_msgData_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_);
v_res_2864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2864_, 0, _res.v0);
}
lean_dec(v___y_2862_);
lean_dec_ref(v___y_2861_);
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
return v_res_2864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___redArg(lean_object* v_mvarId_2865_, lean_object* v_x_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_){
_start:
{
lean_object* v___y_2872_; uint8_t v___y_2873_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2865_, v_x_2866_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
if (v___y_2873_ == 0)
{
uint8_t v_tag_2874_; 
v_tag_2874_ = 0;
struct lean_results_1 _res = {v___y_2872_, v_tag_2874_};
return _res;
}
else
{
uint8_t v_tag_2875_; 
v_tag_2875_ = 1;
struct lean_results_1 _res = {v___y_2872_, v_tag_2875_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___redArg___boxed(lean_object* v_mvarId_2876_, lean_object* v_x_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_){
_start:
{
lean_object* v_res_2883_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___redArg(v_mvarId_2876_, v_x_2877_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_);
v_res_2883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2883_, 0, _res.v0);
}
lean_dec(v___y_2881_);
lean_dec_ref(v___y_2880_);
lean_dec(v___y_2879_);
lean_dec_ref(v___y_2878_);
return v_res_2883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1(lean_object* v_00_u03b1_2884_, lean_object* v_mvarId_2885_, lean_object* v_x_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___redArg(v_mvarId_2885_, v_x_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___boxed(lean_object* v_00_u03b1_2894_, lean_object* v_mvarId_2895_, lean_object* v_x_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
lean_object* v_res_2902_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1(v_00_u03b1_2894_, v_mvarId_2895_, v_x_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v_res_2902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2902_, 0, _res.v0);
}
lean_dec(v___y_2900_);
lean_dec_ref(v___y_2899_);
lean_dec(v___y_2898_);
lean_dec_ref(v___y_2897_);
return v_res_2902_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2904_; lean_object* v___x_2905_; 
v___x_2904_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Goal_ppState_spec__2___redArg___closed__0));
v___x_2905_ = l_Lean_stringToMessageData(v___x_2904_);
return v___x_2905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_goalToMessageData___lam__0(uint8_t v_verbose_2906_, lean_object* v_mvarId_2907_, lean_object* v_goal_2908_, lean_object* v_config_2909_, lean_object* v_rings_2910_, lean_object* v_numBranches_2911_, uint8_t v___x_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_){
_start:
{
if (v_verbose_2906_ == 0)
{
lean_object* v___x_2918_; uint8_t v_tag_2919_; 
lean_dec_ref(v_goal_2908_);
v___x_2918_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2918_, 0, v_mvarId_2907_);
v_tag_2919_ = 0;
struct lean_results_1 _res = {v___x_2918_, v_tag_2919_};
return _res;
}
else
{
lean_object* v___x_2920_; lean_object* v___y_2921_; uint8_t v___y_2922_; 
v___x_2920_ = ((lean_object*)(l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_goalDiagToMessageData(v_goal_2908_, v_config_2909_, v_rings_2910_, v_numBranches_2911_, v___x_2920_, v___x_2912_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_);
v___y_2921_ = _res.v0;
v___y_2922_ = _res.v1;
}
if (v___y_2922_ == 0)
{
lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
v___x_2923_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2923_, 0, v_mvarId_2907_);
v___x_2924_ = lean_obj_once(&l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__1, &l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_goalToMessageData___lam__0___closed__1);
v___x_2925_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2923_);
lean_ctor_set(v___x_2925_, 1, v___x_2924_);
v___x_2926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2926_, 0, v___x_2925_);
lean_ctor_set(v___x_2926_, 1, v___y_2921_);
return l_Lean_addMessageContextFull___at___00Lean_Meta_Grind_goalToMessageData_spec__0(v___x_2926_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_);
}
else
{
lean_dec(v_mvarId_2907_);
struct lean_results_1 _res = {v___y_2921_, v___y_2922_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_goalToMessageData___lam__0___boxed(lean_object* v_verbose_2929_, lean_object* v_mvarId_2930_, lean_object* v_goal_2931_, lean_object* v_config_2932_, lean_object* v_rings_2933_, lean_object* v_numBranches_2934_, lean_object* v___x_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_){
_start:
{
uint8_t v_verbose_boxed_2941_; uint8_t v___x_824__boxed_2942_; lean_object* v_res_2943_; 
v_verbose_boxed_2941_ = lean_unbox(v_verbose_2929_);
v___x_824__boxed_2942_ = lean_unbox(v___x_2935_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_goalToMessageData___lam__0(v_verbose_boxed_2941_, v_mvarId_2930_, v_goal_2931_, v_config_2932_, v_rings_2933_, v_numBranches_2934_, v___x_824__boxed_2942_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
v_res_2943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2943_, 0, _res.v0);
}
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec(v_numBranches_2934_);
lean_dec_ref(v_rings_2933_);
lean_dec_ref(v_config_2932_);
return v_res_2943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_goalToMessageData(lean_object* v_goal_2944_, lean_object* v_config_2945_, lean_object* v_rings_2946_, lean_object* v_numBranches_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_){
_start:
{
uint8_t v_verbose_2953_; lean_object* v_mvarId_2954_; uint8_t v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___y_2958_; 
v_verbose_2953_ = lean_ctor_get_uint8(v_config_2945_, sizeof(void*)*19 + 16);
v_mvarId_2954_ = lean_ctor_get(v_goal_2944_, 1);
lean_inc_n(v_mvarId_2954_, 2);
v___x_2955_ = 1;
v___x_2956_ = lean_box(v_verbose_2953_);
v___x_2957_ = lean_box(v___x_2955_);
v___y_2958_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_goalToMessageData___lam__0___boxed), 12, 7);
lean_closure_set(v___y_2958_, 0, v___x_2956_);
lean_closure_set(v___y_2958_, 1, v_mvarId_2954_);
lean_closure_set(v___y_2958_, 2, v_goal_2944_);
lean_closure_set(v___y_2958_, 3, v_config_2945_);
lean_closure_set(v___y_2958_, 4, v_rings_2946_);
lean_closure_set(v___y_2958_, 5, v_numBranches_2947_);
lean_closure_set(v___y_2958_, 6, v___x_2957_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Grind_goalToMessageData_spec__1___redArg(v_mvarId_2954_, v___y_2958_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_goalToMessageData___boxed(lean_object* v_goal_2961_, lean_object* v_config_2962_, lean_object* v_rings_2963_, lean_object* v_numBranches_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_){
_start:
{
lean_object* v_res_2970_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_goalToMessageData(v_goal_2961_, v_config_2962_, v_rings_2963_, v_numBranches_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_);
v_res_2970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2970_, 0, _res.v0);
}
lean_dec(v_a_2968_);
lean_dec_ref(v_a_2967_);
lean_dec(v_a_2966_);
lean_dec_ref(v_a_2965_);
return v_res_2970_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Injective(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_PP(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_PP(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PP(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_AC_PP(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_CastLike(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PP(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_AC_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_CastLike(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_instInhabitedResult_default = _init_l_Lean_Meta_Grind_instInhabitedResult_default();
l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_instInhabitedResult = _init_l___private_Lean_Meta_Tactic_Grind_PP_0__Lean_Meta_Grind_instInhabitedResult();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_PP(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Init_Grind_Injective(uint8_t builtin);
lean_object* initialize_Init_Grind_PP(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_PP(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PP(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_AC_PP(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_CastLike(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_PP(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_AC_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_CastLike(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_PP(builtin);
}
#ifdef __cplusplus
}
#endif
