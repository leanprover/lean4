// Lean compiler output
// Module: Lean.Elab.Do.Control
// Imports: import Lean.Meta.ProdN public import Lean.Elab.Do.Basic import Init.Control.Do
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_mkFreshResultType___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_mkInstMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_mkMonadApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Do_getReturnCont___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_MutVar_stateType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Meta_mkProdN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getBreakCont___redArg(lean_object*);
lean_object* l_Lean_Elab_Do_MutVar_getId(lean_object*);
struct lean_results_1 l_Lean_Meta_getFVarFromUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addTermInfo_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_MutVar_stateValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_bindMutVarsFromTuple(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getContinueCont___redArg(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkProdMkN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getReturnCont___redArg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Do_ContInfo_toContInfoRefImpl(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_unStM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "α"};
static const lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_unStM___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_unStM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_unStM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 24, 27, 80, 217, 159, 184, 13)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_unStM___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_unStM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Could not take apart "};
static const lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_unStM___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_unStM___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__3;
static const lean_string_object l_Lean_Elab_Do_ControlStack_unStM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " as a `"};
static const lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__4 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_unStM___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_unStM___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__5;
static const lean_string_object l_Lean_Elab_Do_ControlStack_unStM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "`. This is a bug in the `do` elaborator."};
static const lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__6 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_unStM___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_unStM___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_unStM___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_unStM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_unStM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_base___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_base___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_base___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "base"};
static const lean_object* l_Lean_Elab_Do_ControlStack_base___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_base___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_base___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_base___lam__2___closed__0_value)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_base___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_base___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_base___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_base___lam__2___closed__1_value)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_base___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_base___lam__2___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_base___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Do_ControlStack_base___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_ControlStack_base___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_ControlStack_base___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_base___closed__0_value;
static const lean_closure_object l_Lean_Elab_Do_ControlStack_base___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_ControlStack_base___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_ControlStack_base___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_base___closed__1_value;
static const lean_closure_object l_Lean_Elab_Do_ControlStack_base___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_ControlStack_base___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_ControlStack_base___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_base___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "StateT "};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__1;
static const lean_string_object l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " over "};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 153, 146, 175, 179, 220, 230, 134)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "State tuple type mismatch: expected "};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__1;
static const lean_string_object l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ", got "};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__3;
static const lean_string_object l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = ". This is a bug in the `do` elaborator."};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__4 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "StateT"};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(126, 164, 216, 239, 139, 104, 41, 209)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "OptionT"};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "run"};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 175, 92, 88, 165, 100, 98, 9)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(54, 193, 54, 32, 53, 52, 46, 31)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "OptionT over "};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 206, 29, 183, 206, 15, 98, 41)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__3 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "e"};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(26, 154, 90, 102, 217, 192, 49, 255)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Except"};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 113, 136, 33, 237, 151, 233, 210)}};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ExceptT ("};
static const lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__1;
static const lean_string_object l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ") over "};
static const lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ExceptT"};
static const lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 219, 228, 211, 167, 227, 255, 114)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(108, 127, 229, 252, 62, 92, 31, 84)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "EarlyReturnT"};
static const lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 141, 108, 71, 55, 35, 133, 242)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "EarlyReturn"};
static const lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "runK"};
static const lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__3 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__2_value),LEAN_SCALAR_PTR_LITERAL(131, 234, 189, 49, 36, 80, 19, 98)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__3_value),LEAN_SCALAR_PTR_LITERAL(118, 43, 100, 225, 193, 181, 173, 166)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__4 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__4_value;
static const lean_closure_object l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_getReturnCont___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__5 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "`break` must be nested inside a loop"};
static const lean_object* l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_breakT___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_breakT___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Do_ControlStack_breakT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_ControlStack_breakT___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_ControlStack_breakT___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_breakT___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BreakT"};
static const lean_object* l_Lean_Elab_Do_ControlStack_breakT___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_breakT___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 200, 41, 193, 137, 83, 48, 97)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_breakT___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_breakT___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Break"};
static const lean_object* l_Lean_Elab_Do_ControlStack_breakT___closed__3 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_breakT___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__3_value),LEAN_SCALAR_PTR_LITERAL(25, 204, 143, 3, 84, 67, 92, 151)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_breakT___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 178, 64, 100, 79, 118, 122, 28)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_breakT___closed__4 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_breakT(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "`continue` must be nested inside a loop"};
static const lean_object* l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_continueT___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_continueT___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Do_ControlStack_continueT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_ControlStack_continueT___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_ControlStack_continueT___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_continueT___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ContinueT"};
static const lean_object* l_Lean_Elab_Do_ControlStack_continueT___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_continueT___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__1_value),LEAN_SCALAR_PTR_LITERAL(86, 192, 244, 91, 192, 8, 248, 69)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_continueT___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_continueT___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Continue"};
static const lean_object* l_Lean_Elab_Do_ControlStack_continueT___closed__3 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_continueT___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 20, 42, 129, 129, 78, 218, 176)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_continueT___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__3_value),LEAN_SCALAR_PTR_LITERAL(119, 220, 172, 113, 164, 208, 2, 169)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_continueT___closed__4 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_continueT(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Monad"};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 218, 3, 131, 37, 173, 20, 218)}};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Failed to synthesize "};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__1;
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ". "};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__3;
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = " is not definitionally equal to "};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__5;
static const lean_string_object l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__6 = (const lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkBreak___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "break"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkBreak___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkBreak___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkBreak___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_breakT___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 200, 41, 193, 137, 83, 48, 97)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkBreak___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_mkBreak___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkBreak___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 247, 27, 233, 96, 191, 74, 131)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkBreak___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkBreak___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkBreak___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "break result type"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkBreak___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkBreak___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkBreak(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkBreak___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkContinue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "continue"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkContinue___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkContinue___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkContinue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_continueT___closed__1_value),LEAN_SCALAR_PTR_LITERAL(86, 192, 244, 91, 192, 8, 248, 69)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkContinue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_mkContinue___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkContinue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(96, 178, 162, 181, 231, 51, 24, 56)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkContinue___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkContinue___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkContinue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "continue result type"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkContinue___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkContinue___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkContinue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkContinue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkReturn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "δ"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkReturn___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkReturn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 55, 229, 44, 20, 64, 135, 12)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkReturn___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkReturn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "early return result type"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkReturn___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkReturn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "return"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkReturn___closed__3 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkReturn___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 141, 108, 71, 55, 35, 133, 242)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkReturn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__3_value),LEAN_SCALAR_PTR_LITERAL(48, 121, 197, 158, 207, 131, 123, 195)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkReturn___closed__4 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkReturn___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkReturn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Applicative"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__0 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkPure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toPure"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__1 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkPure___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 21, 170, 15, 195, 130, 155, 116)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkPure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(222, 75, 18, 17, 200, 253, 193, 106)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__2 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkPure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "toApplicative"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__3 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkPure___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 218, 3, 131, 37, 173, 20, 218)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkPure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__3_value),LEAN_SCALAR_PTR_LITERAL(163, 196, 23, 87, 4, 45, 131, 42)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__4 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__4_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkPure___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Pure"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__5 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__5_value;
static const lean_string_object l_Lean_Elab_Do_ControlStack_mkPure___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pure"};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__6 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkPure___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__5_value),LEAN_SCALAR_PTR_LITERAL(121, 135, 27, 238, 232, 181, 75, 85)}};
static const lean_ctor_object l_Lean_Elab_Do_ControlStack_mkPure___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__6_value),LEAN_SCALAR_PTR_LITERAL(204, 106, 105, 165, 210, 13, 14, 1)}};
static const lean_object* l_Lean_Elab_Do_ControlStack_mkPure___closed__7 = (const lean_object*)&l_Lean_Elab_Do_ControlStack_mkPure___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkPure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkPure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_EffectForwarder_ofCont_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_EffectForwarder_ofCont_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Do_EffectForwarder_ofCont___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Do_EffectForwarder_ofCont___closed__0 = (const lean_object*)&l_Lean_Elab_Do_EffectForwarder_ofCont___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_EffectForwarder_ofCont(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_EffectForwarder_ofCont___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_EffectForwarder_lift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_EffectForwarder_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_EffectForwarder_restoreCont(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_EffectForwarder_restoreCont___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
uint32_t v_idx_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v_idx_7_ = 0;
v_env_8_ = lean_st_ref_get_field(v___y_5_, v_idx_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_unStM___closed__3(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_unStM___closed__2));
v___x_49_ = l_Lean_stringToMessageData(v___x_48_);
return v___x_49_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_unStM___closed__5(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_unStM___closed__4));
v___x_52_ = l_Lean_stringToMessageData(v___x_51_);
return v___x_52_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_unStM___closed__7(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_unStM___closed__6));
v___x_55_ = l_Lean_stringToMessageData(v___x_54_);
return v___x_55_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_unStM(lean_object* v_m_56_, lean_object* v_stM_u03b1_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v___x_66_; uint8_t v___x_67_; lean_object* v___y_68_; uint8_t v___y_69_; 
v___x_66_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_unStM___closed__1));
v___x_67_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkFreshResultType___redArg(v___x_66_, v___x_67_, v_a_58_, v_a_61_, v_a_62_, v_a_63_, v_a_64_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
if (v___y_69_ == 0)
{
lean_object* v_stM_70_; lean_object* v___x_71_; 
v_stM_70_ = lean_ctor_get(v_m_56_, 2);
lean_inc_ref(v_stM_70_);
lean_dec_ref(v_m_56_);
lean_inc(v_a_64_);
lean_inc_ref(v_a_63_);
lean_inc(v_a_62_);
lean_inc_ref(v_a_61_);
lean_inc(v_a_60_);
lean_inc_ref(v_a_59_);
lean_inc_ref(v_a_58_);
lean_inc(v___y_68_);
v___x_71_ = lean_apply_9(v_stM_70_, v___y_68_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, lean_box(0));
if (lean_ptr_tag(v___x_71_) == 0)
{
lean_object* v_a_72_; lean_object* v___y_73_; uint8_t v___y_74_; 
v_a_72_ = lean_ctor_get(v___x_71_, 0);
lean_inc_n(v_a_72_, 2);
lean_dec_ref_known(v___x_71_, 1);
lean_inc_ref(v_stM_u03b1_57_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_stM_u03b1_57_, v_a_72_, v_a_61_, v_a_62_, v_a_63_, v_a_64_);
v___y_73_ = _res.v0;
v___y_74_ = _res.v1;
}
if (v___y_74_ == 0)
{
uint8_t v___x_75_; 
v___x_75_ = lean_unbox(v___y_73_);
lean_dec(v___y_73_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___y_85_; uint8_t v___y_86_; uint8_t v_tag_87_; 
lean_dec(v___y_68_);
v___x_76_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_unStM___closed__3, &l_Lean_Elab_Do_ControlStack_unStM___closed__3_once, _init_l_Lean_Elab_Do_ControlStack_unStM___closed__3);
v___x_77_ = l_Lean_MessageData_ofExpr(v_stM_u03b1_57_);
v___x_78_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_76_);
lean_ctor_set(v___x_78_, 1, v___x_77_);
v___x_79_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_unStM___closed__5, &l_Lean_Elab_Do_ControlStack_unStM___closed__5_once, _init_l_Lean_Elab_Do_ControlStack_unStM___closed__5);
v___x_80_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_78_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = l_Lean_MessageData_ofExpr(v_a_72_);
v___x_82_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_80_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
v___x_83_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_unStM___closed__7, &l_Lean_Elab_Do_ControlStack_unStM___closed__7_once, _init_l_Lean_Elab_Do_ControlStack_unStM___closed__7);
v___x_84_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_82_);
lean_ctor_set(v___x_84_, 1, v___x_83_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(v___x_84_, v_a_61_, v_a_62_, v_a_63_, v_a_64_);
v___y_85_ = _res.v0;
v___y_86_ = _res.v1;
}
v_tag_87_ = 1;
struct lean_results_1 _res = {v___y_85_, v_tag_87_};
return _res;
}
else
{
uint8_t v_tag_88_; 
lean_dec(v_a_72_);
lean_dec_ref(v_stM_u03b1_57_);
v_tag_88_ = 0;
struct lean_results_1 _res = {v___y_68_, v_tag_88_};
return _res;
}
}
else
{
uint8_t v_tag_89_; 
lean_dec(v_a_72_);
lean_dec(v___y_68_);
lean_dec_ref(v_stM_u03b1_57_);
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_73_, v_tag_89_};
return _res;
}
}
else
{
lean_dec(v___y_68_);
lean_dec_ref(v_stM_u03b1_57_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_71_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_71_);
lean_dec_ref(v___x_71_);
return _res;
}
}
else
{
lean_dec_ref(v_stM_u03b1_57_);
lean_dec_ref(v_m_56_);
struct lean_results_1 _res = {v___y_68_, v___y_69_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_unStM___boxed(lean_object* v_m_90_, lean_object* v_stM_u03b1_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
lean_object* v_res_100_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_unStM(v_m_90_, v_stM_u03b1_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec_ref(v_a_92_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0(lean_object* v_00_u03b1_101_, lean_object* v_msg_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(v_msg_102_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___boxed(lean_object* v_00_u03b1_113_, lean_object* v_msg_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0(v_00_u03b1_113_, v_msg_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v___y_121_);
lean_dec_ref(v___y_120_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec_ref(v___y_115_);
return v_res_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_base___lam__0(lean_object* v_dec_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
uint8_t v_tag_133_; 
v_tag_133_ = 0;
struct lean_results_1 _res = {v_dec_124_, v_tag_133_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__0___boxed(lean_object* v_dec_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_){
_start:
{
lean_object* v_res_143_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_base___lam__0(v_dec_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_);
v_res_143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_143_, 0, _res.v0);
}
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec_ref(v___y_135_);
return v_res_143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_base___lam__1(lean_object* v_00_u03b1_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_){
_start:
{
uint8_t v_tag_153_; 
v_tag_153_ = 0;
struct lean_results_1 _res = {v_00_u03b1_144_, v_tag_153_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__1___boxed(lean_object* v_00_u03b1_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
lean_object* v_res_163_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_base___lam__1(v_00_u03b1_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
v_res_163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_163_, 0, _res.v0);
}
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
lean_dec_ref(v___y_155_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__2(lean_object* v_x_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_base___lam__2___closed__2));
return v___x_170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_base___lam__3(lean_object* v_m_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
uint8_t v_tag_180_; 
v_tag_180_ = 0;
struct lean_results_1 _res = {v_m_171_, v_tag_180_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base___lam__3___boxed(lean_object* v_m_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v_res_190_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_base___lam__3(v_m_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec_ref(v___y_182_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_base(lean_object* v_mi_194_){
_start:
{
lean_object* v_m_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_206_; 
v_m_195_ = lean_ctor_get(v_mi_194_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v_mi_194_);
if (v_isSharedCheck_206_ == 0)
{
lean_object* v_unused_207_; lean_object* v_unused_208_; lean_object* v_unused_209_; lean_object* v_unused_210_; 
v_unused_207_ = lean_ctor_get(v_mi_194_, 4);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_mi_194_, 3);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_mi_194_, 2);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_mi_194_, 1);
lean_dec(v_unused_210_);
v___x_197_ = v_mi_194_;
v_isShared_198_ = v_isSharedCheck_206_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_m_195_);
lean_dec(v_mi_194_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_206_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___f_199_; lean_object* v___f_200_; lean_object* v___f_201_; lean_object* v___f_202_; lean_object* v___x_204_; 
v___f_199_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_base___closed__0));
v___f_200_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_base___closed__1));
v___f_201_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_base___closed__2));
v___f_202_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_base___lam__3___boxed), 9, 1);
lean_closure_set(v___f_202_, 0, v_m_195_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 4, v___f_199_);
lean_ctor_set(v___x_197_, 3, v___f_200_);
lean_ctor_set(v___x_197_, 2, v___f_200_);
lean_ctor_set(v___x_197_, 1, v___f_202_);
lean_ctor_set(v___x_197_, 0, v___f_201_);
v___x_204_ = v___x_197_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___f_201_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___f_202_);
lean_ctor_set(v_reuseFailAlloc_205_, 2, v___f_200_);
lean_ctor_set(v_reuseFailAlloc_205_, 3, v___f_200_);
lean_ctor_set(v_reuseFailAlloc_205_, 4, v___f_199_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames_spec__0(size_t v_sz_211_, size_t v_i_212_, lean_object* v_bs_213_){
_start:
{
uint8_t v___x_214_; 
v___x_214_ = lean_usize_dec_lt(v_i_212_, v_sz_211_);
if (v___x_214_ == 0)
{
return v_bs_213_;
}
else
{
lean_object* v_v_215_; lean_object* v___x_216_; lean_object* v_bs_x27_217_; lean_object* v___x_218_; size_t v___x_219_; size_t v___x_220_; lean_object* v___x_221_; 
v_v_215_ = lean_array_uget(v_bs_213_, v_i_212_);
v___x_216_ = lean_unsigned_to_nat(0u);
v_bs_x27_217_ = lean_array_uset(v_bs_213_, v_i_212_, v___x_216_);
v___x_218_ = l_Lean_Elab_Do_MutVar_getId(v_v_215_);
lean_dec(v_v_215_);
v___x_219_ = ((size_t)1ULL);
v___x_220_ = lean_usize_add(v_i_212_, v___x_219_);
v___x_221_ = lean_array_uset(v_bs_x27_217_, v_i_212_, v___x_218_);
v_i_212_ = v___x_220_;
v_bs_213_ = v___x_221_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames_spec__0___boxed(lean_object* v_sz_223_, lean_object* v_i_224_, lean_object* v_bs_225_){
_start:
{
size_t v_sz_boxed_226_; size_t v_i_boxed_227_; lean_object* v_res_228_; 
v_sz_boxed_226_ = lean_unbox_usize(v_sz_223_);
lean_dec(v_sz_223_);
v_i_boxed_227_ = lean_unbox_usize(v_i_224_);
lean_dec(v_i_224_);
v_res_228_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames_spec__0(v_sz_boxed_226_, v_i_boxed_227_, v_bs_225_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames(lean_object* v_muts_229_){
_start:
{
size_t v_sz_230_; size_t v___x_231_; lean_object* v___x_232_; 
v_sz_230_ = lean_array_size(v_muts_229_);
v___x_231_ = ((size_t)0ULL);
v___x_232_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames_spec__0(v_sz_230_, v___x_231_, v_muts_229_);
return v___x_232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg(size_t v_sz_233_, size_t v_i_234_, lean_object* v_bs_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
uint8_t v___x_241_; 
v___x_241_ = lean_usize_dec_lt(v_i_234_, v_sz_233_);
if (v___x_241_ == 0)
{
uint8_t v_tag_242_; 
v_tag_242_ = 0;
struct lean_results_1 _res = {v_bs_235_, v_tag_242_};
return _res;
}
else
{
lean_object* v_v_243_; lean_object* v___x_244_; lean_object* v_bs_x27_245_; lean_object* v___y_246_; uint8_t v___y_247_; 
v_v_243_ = lean_array_uget(v_bs_235_, v_i_234_);
v___x_244_ = lean_unsigned_to_nat(0u);
v_bs_x27_245_ = lean_array_uset(v_bs_235_, v_i_234_, v___x_244_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_MutVar_stateType(v_v_243_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_246_ = _res.v0;
v___y_247_ = _res.v1;
}
lean_dec(v_v_243_);
if (v___y_247_ == 0)
{
size_t v___x_248_; size_t v___x_249_; lean_object* v___x_250_; 
v___x_248_ = ((size_t)1ULL);
v___x_249_ = lean_usize_add(v_i_234_, v___x_248_);
v___x_250_ = lean_array_uset(v_bs_x27_245_, v_i_234_, v___y_246_);
v_i_234_ = v___x_249_;
v_bs_235_ = v___x_250_;
goto _start;
}
else
{
uint8_t v_tag_253_; 
lean_dec_ref(v_bs_x27_245_);
v_tag_253_ = 1;
struct lean_results_1 _res = {v___y_246_, v_tag_253_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg___boxed(lean_object* v_sz_254_, lean_object* v_i_255_, lean_object* v_bs_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_){
_start:
{
size_t v_sz_boxed_262_; size_t v_i_boxed_263_; lean_object* v_res_264_; 
v_sz_boxed_262_ = lean_unbox_usize(v_sz_254_);
lean_dec(v_sz_254_);
v_i_boxed_263_ = lean_unbox_usize(v_i_255_);
lean_dec(v_i_255_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg(v_sz_boxed_262_, v_i_boxed_263_, v_bs_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3(lean_object* v_baseMonadInfo_265_, lean_object* v_muts_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
size_t v_sz_275_; size_t v___x_276_; lean_object* v___y_277_; uint8_t v___y_278_; 
v_sz_275_ = lean_array_size(v_muts_266_);
v___x_276_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg(v_sz_275_, v___x_276_, v_muts_266_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
v___y_277_ = _res.v0;
v___y_278_ = _res.v1;
}
if (v___y_278_ == 0)
{
lean_object* v_u_279_; 
v_u_279_ = lean_ctor_get(v_baseMonadInfo_265_, 1);
lean_inc(v_u_279_);
lean_dec_ref(v_baseMonadInfo_265_);
return l_Lean_Meta_mkProdN(v___y_277_, v_u_279_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
}
else
{
uint8_t v_tag_282_; 
lean_dec_ref(v_baseMonadInfo_265_);
v_tag_282_ = 1;
struct lean_results_1 _res = {v___y_277_, v_tag_282_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3___boxed(lean_object* v_baseMonadInfo_283_, lean_object* v_muts_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
lean_object* v_res_293_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3(v_baseMonadInfo_283_, v_muts_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_);
v_res_293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_293_, 0, _res.v0);
}
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec_ref(v_a_285_);
return v_res_293_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0(size_t v_sz_294_, size_t v_i_295_, lean_object* v_bs_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg(v_sz_294_, v_i_295_, v_bs_296_, v___y_300_, v___y_301_, v___y_302_, v___y_303_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___boxed(lean_object* v_sz_307_, lean_object* v_i_308_, lean_object* v_bs_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_){
_start:
{
size_t v_sz_boxed_318_; size_t v_i_boxed_319_; lean_object* v_res_320_; 
v_sz_boxed_318_ = lean_unbox_usize(v_sz_307_);
lean_dec(v_sz_307_);
v_i_boxed_319_ = lean_unbox_usize(v_i_308_);
lean_dec(v_i_308_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0(v_sz_boxed_318_, v_i_boxed_319_, v_bs_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
v_res_320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_320_, 0, _res.v0);
}
lean_dec(v___y_316_);
lean_dec_ref(v___y_315_);
lean_dec(v___y_314_);
lean_dec_ref(v___y_313_);
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec_ref(v___y_310_);
return v_res_320_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM(lean_object* v_baseMonadInfo_324_, lean_object* v_muts_325_, lean_object* v_00_u03b1_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_){
_start:
{
lean_object* v___y_335_; uint8_t v___y_336_; 
lean_inc_ref(v_baseMonadInfo_324_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3(v_baseMonadInfo_324_, v_muts_325_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_);
v___y_335_ = _res.v0;
v___y_336_ = _res.v1;
}
if (v___y_336_ == 0)
{
lean_object* v_u_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v_tag_344_; 
v_u_337_ = lean_ctor_get(v_baseMonadInfo_324_, 1);
lean_inc_n(v_u_337_, 2);
lean_dec_ref(v_baseMonadInfo_324_);
v___x_338_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___closed__1));
v___x_339_ = lean_box(0);
v___x_340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_340_, 0, v_u_337_);
lean_ctor_set(v___x_340_, 1, v___x_339_);
v___x_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_341_, 0, v_u_337_);
lean_ctor_set(v___x_341_, 1, v___x_340_);
v___x_342_ = l_Lean_mkConst(v___x_338_, v___x_341_);
v___x_343_ = l_Lean_mkAppB(v___x_342_, v_00_u03b1_326_, v___y_335_);
v_tag_344_ = 0;
struct lean_results_1 _res = {v___x_343_, v_tag_344_};
return _res;
}
else
{
lean_dec_ref(v_00_u03b1_326_);
lean_dec_ref(v_baseMonadInfo_324_);
struct lean_results_1 _res = {v___y_335_, v___y_336_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM___boxed(lean_object* v_baseMonadInfo_345_, lean_object* v_muts_346_, lean_object* v_00_u03b1_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_res_356_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM(v_baseMonadInfo_345_, v_muts_346_, v_00_u03b1_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec(v_a_354_);
lean_dec_ref(v_a_353_);
lean_dec(v_a_352_);
lean_dec_ref(v_a_351_);
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
lean_dec_ref(v_a_348_);
return v_res_356_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__1(void){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__0));
v___x_359_ = l_Lean_stringToMessageData(v___x_358_);
return v___x_359_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__3(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__2));
v___x_362_ = l_Lean_stringToMessageData(v___x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__0(lean_object* v_base_363_, lean_object* v_00_u03c3_364_, lean_object* v_x_365_){
_start:
{
lean_object* v_description_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v_description_366_ = lean_ctor_get(v_base_363_, 0);
lean_inc_ref(v_description_366_);
lean_dec_ref(v_base_363_);
v___x_367_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__1, &l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__1_once, _init_l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__1);
v___x_368_ = l_Lean_MessageData_ofExpr(v_00_u03c3_364_);
v___x_369_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_369_, 0, v___x_367_);
lean_ctor_set(v___x_369_, 1, v___x_368_);
v___x_370_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__3, &l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__3_once, _init_l_Lean_Elab_Do_ControlStack_stateT___lam__0___closed__3);
v___x_371_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_371_, 0, v___x_369_);
lean_ctor_set(v___x_371_, 1, v___x_370_);
v___x_372_ = lean_box(0);
v___x_373_ = lean_apply_1(v_description_366_, v___x_372_);
v___x_374_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_374_, 0, v___x_371_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
return v___x_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__1(lean_object* v_base_375_, lean_object* v_baseMonadInfo_376_, lean_object* v_muts_377_, lean_object* v_00_u03b1_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_stM_387_; lean_object* v___y_388_; uint8_t v___y_389_; 
v_stM_387_ = lean_ctor_get(v_base_375_, 2);
lean_inc_ref(v_stM_387_);
lean_dec_ref(v_base_375_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM(v_baseMonadInfo_376_, v_muts_377_, v_00_u03b1_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
v___y_388_ = _res.v0;
v___y_389_ = _res.v1;
}
if (v___y_389_ == 0)
{
lean_object* v___x_390_; 
lean_inc(v___y_385_);
lean_inc_ref(v___y_384_);
lean_inc(v___y_383_);
lean_inc_ref(v___y_382_);
lean_inc(v___y_381_);
lean_inc_ref(v___y_380_);
lean_inc_ref(v___y_379_);
v___x_390_ = lean_apply_9(v_stM_387_, v___y_388_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_390_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_390_);
lean_dec_ref(v___x_390_);
return _res;
}
else
{
lean_dec_ref(v_stM_387_);
struct lean_results_1 _res = {v___y_388_, v___y_389_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__1___boxed(lean_object* v_base_391_, lean_object* v_baseMonadInfo_392_, lean_object* v_muts_393_, lean_object* v_00_u03b1_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_stateT___lam__1(v_base_391_, v_baseMonadInfo_392_, v_muts_393_, v_00_u03b1_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec_ref(v___y_395_);
return v_res_403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__2(lean_object* v_a_404_, lean_object* v_muts_405_, lean_object* v_resultName_406_, lean_object* v_k_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v___y_416_; uint8_t v___y_417_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v_a_404_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 0)
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_418_ = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_mutVarNames(v_muts_405_);
v___x_419_ = lean_array_to_list(v___x_418_);
v___x_420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_420_, 0, v_resultName_406_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
v___x_421_ = l_Lean_Expr_fvarId_x21(v___y_416_);
lean_dec(v___y_416_);
return l_Lean_Elab_Do_bindMutVarsFromTuple(v___x_420_, v___x_421_, v_k_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
}
else
{
lean_dec_ref(v_k_407_);
lean_dec(v_resultName_406_);
lean_dec_ref(v_muts_405_);
struct lean_results_1 _res = {v___y_416_, v___y_417_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__2___boxed(lean_object* v_a_424_, lean_object* v_muts_425_, lean_object* v_resultName_426_, lean_object* v_k_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_stateT___lam__2(v_a_424_, v_muts_425_, v_resultName_426_, v_k_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec_ref(v___y_428_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__3(lean_object* v_muts_440_, lean_object* v_baseMonadInfo_441_, lean_object* v_base_442_, lean_object* v_dec_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_){
_start:
{
lean_object* v___x_452_; lean_object* v___y_453_; uint8_t v___y_454_; 
v___x_452_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_stateT___lam__3___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_452_, v___y_449_, v___y_450_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
lean_object* v_resultName_455_; lean_object* v_resultType_456_; lean_object* v_k_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_471_; 
v_resultName_455_ = lean_ctor_get(v_dec_443_, 0);
v_resultType_456_ = lean_ctor_get(v_dec_443_, 1);
v_k_457_ = lean_ctor_get(v_dec_443_, 2);
v_isSharedCheck_471_ = !lean_is_exclusive(v_dec_443_);
if (v_isSharedCheck_471_ == 0)
{
v___x_459_ = v_dec_443_;
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_k_457_);
lean_inc(v_resultType_456_);
lean_inc(v_resultName_455_);
lean_dec(v_dec_443_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v___f_461_; lean_object* v___y_462_; uint8_t v___y_463_; 
lean_inc_ref(v_muts_440_);
lean_inc(v___y_453_);
v___f_461_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_stateT___lam__2___boxed), 12, 4);
lean_closure_set(v___f_461_, 0, v___y_453_);
lean_closure_set(v___f_461_, 1, v_muts_440_);
lean_closure_set(v___f_461_, 2, v_resultName_455_);
lean_closure_set(v___f_461_, 3, v_k_457_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_stM(v_baseMonadInfo_441_, v_muts_440_, v_resultType_456_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
if (v___y_463_ == 0)
{
lean_object* v_restoreCont_464_; uint8_t v___x_465_; lean_object* v___x_467_; 
v_restoreCont_464_ = lean_ctor_get(v_base_442_, 4);
lean_inc_ref(v_restoreCont_464_);
lean_dec_ref(v_base_442_);
v___x_465_ = 0;
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 2, v___f_461_);
lean_ctor_set(v___x_459_, 1, v___y_462_);
lean_ctor_set(v___x_459_, 0, v___y_453_);
v___x_467_ = v___x_459_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___y_453_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v___y_462_);
lean_ctor_set(v_reuseFailAlloc_469_, 2, v___f_461_);
v___x_467_ = v_reuseFailAlloc_469_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
lean_object* v___x_468_; 
lean_ctor_set_uint8(v___x_467_, sizeof(void*)*3, v___x_465_);
lean_inc(v___y_450_);
lean_inc_ref(v___y_449_);
lean_inc(v___y_448_);
lean_inc_ref(v___y_447_);
lean_inc(v___y_446_);
lean_inc_ref(v___y_445_);
lean_inc_ref(v___y_444_);
v___x_468_ = lean_apply_9(v_restoreCont_464_, v___x_467_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_468_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_468_);
lean_dec_ref(v___x_468_);
return _res;
}
}
else
{
uint8_t v_tag_470_; 
lean_dec_ref(v___f_461_);
lean_del_object(v___x_459_);
lean_dec(v___y_453_);
lean_dec_ref(v_base_442_);
v_tag_470_ = 1;
struct lean_results_1 _res = {v___y_462_, v_tag_470_};
return _res;
}
}
}
else
{
uint8_t v_tag_472_; 
lean_dec_ref(v_dec_443_);
lean_dec_ref(v_base_442_);
lean_dec_ref(v_baseMonadInfo_441_);
lean_dec_ref(v_muts_440_);
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_453_, v_tag_472_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__3___boxed(lean_object* v_muts_473_, lean_object* v_baseMonadInfo_474_, lean_object* v_base_475_, lean_object* v_dec_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_res_485_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_stateT___lam__3(v_muts_473_, v_baseMonadInfo_474_, v_base_475_, v_dec_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v_res_485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_485_, 0, _res.v0);
}
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec_ref(v___y_477_);
return v_res_485_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___redArg(size_t v_sz_486_, size_t v_i_487_, lean_object* v_bs_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
uint8_t v___x_496_; 
v___x_496_ = lean_usize_dec_lt(v_i_487_, v_sz_486_);
if (v___x_496_ == 0)
{
uint8_t v_tag_497_; 
v_tag_497_ = 0;
struct lean_results_1 _res = {v_bs_488_, v_tag_497_};
return _res;
}
else
{
lean_object* v_v_498_; lean_object* v___x_499_; lean_object* v_bs_x27_500_; lean_object* v___x_501_; lean_object* v___y_502_; uint8_t v___y_503_; 
v_v_498_ = lean_array_uget(v_bs_488_, v_i_487_);
v___x_499_ = lean_unsigned_to_nat(0u);
v_bs_x27_500_ = lean_array_uset(v_bs_488_, v_i_487_, v___x_499_);
v___x_501_ = l_Lean_Elab_Do_MutVar_getId(v_v_498_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v___x_501_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v_ident_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; lean_object* v___y_508_; uint8_t v___y_509_; 
v_ident_504_ = lean_ctor_get(v_v_498_, 0);
v___x_505_ = lean_box(0);
v___x_506_ = lean_box(0);
v___x_507_ = 0;
lean_inc(v_ident_504_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_ident_504_, v___y_502_, v___x_505_, v___x_505_, v___x_506_, v___x_507_, v___x_507_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v___y_508_ = _res.v0;
v___y_509_ = _res.v1;
}
if (v___y_509_ == 0)
{
lean_object* v___y_510_; uint8_t v___y_511_; 
lean_dec(v___y_508_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_MutVar_stateValue(v_v_498_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
lean_dec(v_v_498_);
if (v___y_511_ == 0)
{
size_t v___x_512_; size_t v___x_513_; lean_object* v___x_514_; 
v___x_512_ = ((size_t)1ULL);
v___x_513_ = lean_usize_add(v_i_487_, v___x_512_);
v___x_514_ = lean_array_uset(v_bs_x27_500_, v_i_487_, v___y_510_);
v_i_487_ = v___x_513_;
v_bs_488_ = v___x_514_;
goto _start;
}
else
{
uint8_t v_tag_517_; 
lean_dec_ref(v_bs_x27_500_);
v_tag_517_ = 1;
struct lean_results_1 _res = {v___y_510_, v_tag_517_};
return _res;
}
}
else
{
uint8_t v_tag_518_; 
lean_dec_ref(v_bs_x27_500_);
lean_dec(v_v_498_);
v_tag_518_ = 1;
struct lean_results_1 _res = {v___y_508_, v_tag_518_};
return _res;
}
}
else
{
uint8_t v_tag_519_; 
lean_dec_ref(v_bs_x27_500_);
lean_dec(v_v_498_);
v_tag_519_ = 1;
struct lean_results_1 _res = {v___y_502_, v_tag_519_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___redArg___boxed(lean_object* v_sz_520_, lean_object* v_i_521_, lean_object* v_bs_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
size_t v_sz_boxed_530_; size_t v_i_boxed_531_; lean_object* v_res_532_; 
v_sz_boxed_530_ = lean_unbox_usize(v_sz_520_);
lean_dec(v_sz_520_);
v_i_boxed_531_ = lean_unbox_usize(v_i_521_);
lean_dec(v_i_521_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___redArg(v_sz_boxed_530_, v_i_boxed_531_, v_bs_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
v_res_532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_532_, 0, _res.v0);
}
lean_dec(v___y_528_);
lean_dec_ref(v___y_527_);
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
return v_res_532_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__1(void){
_start:
{
lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_534_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__0));
v___x_535_ = l_Lean_stringToMessageData(v___x_534_);
return v___x_535_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__3(void){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__2));
v___x_538_ = l_Lean_stringToMessageData(v___x_537_);
return v___x_538_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__5(void){
_start:
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__4));
v___x_541_ = l_Lean_stringToMessageData(v___x_540_);
return v___x_541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__4(lean_object* v_muts_542_, lean_object* v_baseMonadInfo_543_, lean_object* v_base_544_, lean_object* v_00_u03c3_545_, lean_object* v_e_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
size_t v_sz_555_; size_t v___x_556_; lean_object* v___y_557_; uint8_t v___y_558_; 
v_sz_555_ = lean_array_size(v_muts_542_);
v___x_556_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___redArg(v_sz_555_, v___x_556_, v_muts_542_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_557_ = _res.v0;
v___y_558_ = _res.v1;
}
if (v___y_558_ == 0)
{
lean_object* v_u_559_; lean_object* v___y_560_; uint8_t v___y_561_; 
v_u_559_ = lean_ctor_get(v_baseMonadInfo_543_, 1);
lean_inc(v_u_559_);
lean_dec_ref(v_baseMonadInfo_543_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProdMkN(v___y_557_, v_u_559_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_560_ = _res.v0;
v___y_561_ = _res.v1;
}
if (v___y_561_ == 0)
{
lean_object* v_fst_562_; lean_object* v_snd_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_596_; 
v_fst_562_ = lean_ctor_get(v___y_560_, 0);
v_snd_563_ = lean_ctor_get(v___y_560_, 1);
v_isSharedCheck_596_ = !lean_is_exclusive(v___y_560_);
if (v_isSharedCheck_596_ == 0)
{
v___x_565_ = v___y_560_;
v_isShared_566_ = v_isSharedCheck_596_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_snd_563_);
lean_inc(v_fst_562_);
lean_dec(v___y_560_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_596_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_578_; uint8_t v___y_579_; 
lean_inc_ref(v_00_u03c3_545_);
lean_inc(v_snd_563_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_snd_563_, v_00_u03c3_545_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
uint8_t v___x_580_; 
v___x_580_ = lean_unbox(v___y_578_);
lean_dec(v___y_578_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_584_; 
lean_dec(v_fst_562_);
lean_dec_ref(v_e_546_);
lean_dec_ref(v_base_544_);
v___x_581_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__1, &l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__1_once, _init_l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__1);
v___x_582_ = l_Lean_MessageData_ofExpr(v_00_u03c3_545_);
if (v_isShared_566_ == 0)
{
lean_ctor_set_tag(v___x_565_, 8);
lean_ctor_set(v___x_565_, 1, v___x_582_);
lean_ctor_set(v___x_565_, 0, v___x_581_);
v___x_584_ = v___x_565_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v___x_581_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v___x_582_);
v___x_584_ = v_reuseFailAlloc_594_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___y_591_; uint8_t v___y_592_; uint8_t v_tag_593_; 
v___x_585_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__3, &l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__3_once, _init_l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__3);
v___x_586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_584_);
lean_ctor_set(v___x_586_, 1, v___x_585_);
v___x_587_ = l_Lean_MessageData_ofExpr(v_snd_563_);
v___x_588_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_586_);
lean_ctor_set(v___x_588_, 1, v___x_587_);
v___x_589_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__5, &l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__5_once, _init_l_Lean_Elab_Do_ControlStack_stateT___lam__4___closed__5);
v___x_590_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_588_);
lean_ctor_set(v___x_590_, 1, v___x_589_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(v___x_590_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
v___y_591_ = _res.v0;
v___y_592_ = _res.v1;
}
v_tag_593_ = 1;
struct lean_results_1 _res = {v___y_591_, v_tag_593_};
return _res;
}
}
else
{
lean_del_object(v___x_565_);
lean_dec(v_snd_563_);
lean_dec_ref(v_00_u03c3_545_);
v___y_568_ = v___y_547_;
v___y_569_ = v___y_548_;
v___y_570_ = v___y_549_;
v___y_571_ = v___y_550_;
v___y_572_ = v___y_551_;
v___y_573_ = v___y_552_;
v___y_574_ = v___y_553_;
goto v___jp_567_;
}
}
else
{
uint8_t v_tag_595_; 
lean_del_object(v___x_565_);
lean_dec(v_snd_563_);
lean_dec(v_fst_562_);
lean_dec_ref(v_e_546_);
lean_dec_ref(v_00_u03c3_545_);
lean_dec_ref(v_base_544_);
v_tag_595_ = 1;
struct lean_results_1 _res = {v___y_578_, v_tag_595_};
return _res;
}
v___jp_567_:
{
lean_object* v_runInBase_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v_runInBase_575_ = lean_ctor_get(v_base_544_, 3);
lean_inc_ref(v_runInBase_575_);
lean_dec_ref(v_base_544_);
v___x_576_ = l_Lean_Expr_app___override(v_e_546_, v_fst_562_);
lean_inc(v___y_574_);
lean_inc_ref(v___y_573_);
lean_inc(v___y_572_);
lean_inc_ref(v___y_571_);
lean_inc(v___y_570_);
lean_inc_ref(v___y_569_);
lean_inc_ref(v___y_568_);
v___x_577_ = lean_apply_9(v_runInBase_575_, v___x_576_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_577_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_577_);
lean_dec_ref(v___x_577_);
return _res;
}
}
}
else
{
uint8_t v_tag_597_; 
lean_dec_ref(v_e_546_);
lean_dec_ref(v_00_u03c3_545_);
lean_dec_ref(v_base_544_);
v_tag_597_ = 1;
struct lean_results_1 _res = {v___y_560_, v_tag_597_};
return _res;
}
}
else
{
uint8_t v_tag_598_; 
lean_dec_ref(v_e_546_);
lean_dec_ref(v_00_u03c3_545_);
lean_dec_ref(v_base_544_);
lean_dec_ref(v_baseMonadInfo_543_);
v_tag_598_ = 1;
struct lean_results_1 _res = {v___y_557_, v_tag_598_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__4___boxed(lean_object* v_muts_599_, lean_object* v_baseMonadInfo_600_, lean_object* v_base_601_, lean_object* v_00_u03c3_602_, lean_object* v_e_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
lean_object* v_res_612_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_stateT___lam__4(v_muts_599_, v_baseMonadInfo_600_, v_base_601_, v_00_u03c3_602_, v_e_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
v_res_612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_612_, 0, _res.v0);
}
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
lean_dec(v___y_606_);
lean_dec_ref(v___y_605_);
lean_dec_ref(v___y_604_);
return v_res_612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_stateT___lam__5(lean_object* v_baseMonadInfo_616_, lean_object* v_muts_617_, lean_object* v_base_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v___y_627_; uint8_t v___y_628_; 
lean_inc_ref(v_baseMonadInfo_616_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3(v_baseMonadInfo_616_, v_muts_617_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
lean_object* v_m_629_; lean_object* v___x_630_; 
v_m_629_ = lean_ctor_get(v_base_618_, 1);
lean_inc_ref(v_m_629_);
lean_dec_ref(v_base_618_);
lean_inc(v___y_625_);
lean_inc_ref(v___y_624_);
lean_inc(v___y_623_);
lean_inc_ref(v___y_622_);
lean_inc(v___y_621_);
lean_inc_ref(v___y_620_);
lean_inc_ref(v___y_619_);
v___x_630_ = lean_apply_8(v_m_629_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, lean_box(0));
if (lean_ptr_tag(v___x_630_) == 0)
{
lean_object* v_a_631_; lean_object* v_u_632_; lean_object* v_v_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v_tag_640_; 
v_a_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc(v_a_631_);
lean_dec_ref_known(v___x_630_, 1);
v_u_632_ = lean_ctor_get(v_baseMonadInfo_616_, 1);
lean_inc(v_u_632_);
v_v_633_ = lean_ctor_get(v_baseMonadInfo_616_, 2);
lean_inc(v_v_633_);
lean_dec_ref(v_baseMonadInfo_616_);
v___x_634_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_stateT___lam__5___closed__1));
v___x_635_ = lean_box(0);
v___x_636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_636_, 0, v_v_633_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
v___x_637_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_637_, 0, v_u_632_);
lean_ctor_set(v___x_637_, 1, v___x_636_);
v___x_638_ = l_Lean_mkConst(v___x_634_, v___x_637_);
v___x_639_ = l_Lean_mkAppB(v___x_638_, v___y_627_, v_a_631_);
v_tag_640_ = 0;
struct lean_results_1 _res = {v___x_639_, v_tag_640_};
return _res;
}
else
{
lean_dec(v___y_627_);
lean_dec_ref(v_baseMonadInfo_616_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_630_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_630_);
lean_dec_ref(v___x_630_);
return _res;
}
}
else
{
lean_dec_ref(v_base_618_);
lean_dec_ref(v_baseMonadInfo_616_);
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT___lam__5___boxed(lean_object* v_baseMonadInfo_641_, lean_object* v_muts_642_, lean_object* v_base_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_stateT___lam__5(v_baseMonadInfo_641_, v_muts_642_, v_base_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec_ref(v___y_644_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_stateT(lean_object* v_baseMonadInfo_653_, lean_object* v_muts_654_, lean_object* v_00_u03c3_655_, lean_object* v_base_656_){
_start:
{
lean_object* v___f_657_; lean_object* v___f_658_; lean_object* v___f_659_; lean_object* v___f_660_; lean_object* v___f_661_; lean_object* v___x_662_; 
lean_inc_ref(v_00_u03c3_655_);
lean_inc_ref_n(v_base_656_, 4);
v___f_657_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_stateT___lam__0), 3, 2);
lean_closure_set(v___f_657_, 0, v_base_656_);
lean_closure_set(v___f_657_, 1, v_00_u03c3_655_);
lean_inc_ref_n(v_muts_654_, 3);
lean_inc_ref_n(v_baseMonadInfo_653_, 3);
v___f_658_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_stateT___lam__1___boxed), 12, 3);
lean_closure_set(v___f_658_, 0, v_base_656_);
lean_closure_set(v___f_658_, 1, v_baseMonadInfo_653_);
lean_closure_set(v___f_658_, 2, v_muts_654_);
v___f_659_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_stateT___lam__3___boxed), 12, 3);
lean_closure_set(v___f_659_, 0, v_muts_654_);
lean_closure_set(v___f_659_, 1, v_baseMonadInfo_653_);
lean_closure_set(v___f_659_, 2, v_base_656_);
v___f_660_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_stateT___lam__4___boxed), 13, 4);
lean_closure_set(v___f_660_, 0, v_muts_654_);
lean_closure_set(v___f_660_, 1, v_baseMonadInfo_653_);
lean_closure_set(v___f_660_, 2, v_base_656_);
lean_closure_set(v___f_660_, 3, v_00_u03c3_655_);
v___f_661_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_stateT___lam__5___boxed), 11, 3);
lean_closure_set(v___f_661_, 0, v_baseMonadInfo_653_);
lean_closure_set(v___f_661_, 1, v_muts_654_);
lean_closure_set(v___f_661_, 2, v_base_656_);
v___x_662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_662_, 0, v___f_657_);
lean_ctor_set(v___x_662_, 1, v___f_661_);
lean_ctor_set(v___x_662_, 2, v___f_658_);
lean_ctor_set(v___x_662_, 3, v___f_660_);
lean_ctor_set(v___x_662_, 4, v___f_659_);
return v___x_662_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0(size_t v_sz_663_, size_t v_i_664_, lean_object* v_bs_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___redArg(v_sz_663_, v_i_664_, v_bs_665_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0___boxed(lean_object* v_sz_676_, lean_object* v_i_677_, lean_object* v_bs_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
size_t v_sz_boxed_687_; size_t v_i_boxed_688_; lean_object* v_res_689_; 
v_sz_boxed_687_ = lean_unbox_usize(v_sz_676_);
lean_dec(v_sz_676_);
v_i_boxed_688_ = lean_unbox_usize(v_i_677_);
lean_dec(v_i_677_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_ControlStack_stateT_spec__0(v_sz_boxed_687_, v_i_boxed_688_, v_bs_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
v_res_689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_689_, 0, _res.v0);
}
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec_ref(v___y_679_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM(lean_object* v_baseMonadInfo_693_, lean_object* v_00_u03b1_694_){
_start:
{
lean_object* v_u_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v_u_695_ = lean_ctor_get(v_baseMonadInfo_693_, 1);
v___x_696_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__1));
v___x_697_ = lean_box(0);
lean_inc(v_u_695_);
v___x_698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_698_, 0, v_u_695_);
lean_ctor_set(v___x_698_, 1, v___x_697_);
v___x_699_ = l_Lean_mkConst(v___x_696_, v___x_698_);
v___x_700_ = l_Lean_Expr_app___override(v___x_699_, v_00_u03b1_694_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___boxed(lean_object* v_baseMonadInfo_701_, lean_object* v_00_u03b1_702_){
_start:
{
lean_object* v_res_703_; 
v_res_703_ = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM(v_baseMonadInfo_701_, v_00_u03b1_702_);
lean_dec_ref(v_baseMonadInfo_701_);
return v_res_703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__0(lean_object* v_runInBase_709_, lean_object* v_e_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
v___x_719_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_optionT___lam__0___closed__2));
v___x_720_ = lean_unsigned_to_nat(1u);
v___x_721_ = lean_mk_empty_array_with_capacity(v___x_720_);
v___x_722_ = lean_array_push(v___x_721_, v_e_710_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_719_, v___x_722_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
lean_object* v___x_725_; 
lean_inc(v___y_717_);
lean_inc_ref(v___y_716_);
lean_inc(v___y_715_);
lean_inc_ref(v___y_714_);
lean_inc(v___y_713_);
lean_inc_ref(v___y_712_);
lean_inc_ref(v___y_711_);
v___x_725_ = lean_apply_9(v_runInBase_709_, v___y_723_, v___y_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_725_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_725_);
lean_dec_ref(v___x_725_);
return _res;
}
else
{
lean_dec_ref(v_runInBase_709_);
struct lean_results_1 _res = {v___y_723_, v___y_724_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__0___boxed(lean_object* v_runInBase_726_, lean_object* v_e_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
lean_object* v_res_736_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_optionT___lam__0(v_runInBase_726_, v_e_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
v_res_736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_736_, 0, _res.v0);
}
lean_dec(v___y_734_);
lean_dec_ref(v___y_733_);
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
lean_dec_ref(v___y_728_);
return v_res_736_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__1(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__0));
v___x_739_ = l_Lean_stringToMessageData(v___x_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__1(lean_object* v_description_740_, lean_object* v_x_741_){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v___x_742_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__1, &l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__1_once, _init_l_Lean_Elab_Do_ControlStack_optionT___lam__1___closed__1);
v___x_743_ = lean_box(0);
v___x_744_ = lean_apply_1(v_description_740_, v___x_743_);
v___x_745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_742_);
lean_ctor_set(v___x_745_, 1, v___x_744_);
return v___x_745_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__2(lean_object* v_dec_746_, lean_object* v_r_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v_k_756_; lean_object* v___x_757_; 
v_k_756_ = lean_ctor_get(v_dec_746_, 2);
lean_inc_ref(v_k_756_);
lean_dec_ref(v_dec_746_);
lean_inc(v___y_754_);
lean_inc_ref(v___y_753_);
lean_inc(v___y_752_);
lean_inc_ref(v___y_751_);
lean_inc(v___y_750_);
lean_inc_ref(v___y_749_);
lean_inc_ref(v___y_748_);
v___x_757_ = lean_apply_8(v_k_756_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, lean_box(0));
if (lean_ptr_tag(v___x_757_) == 0)
{
lean_object* v_a_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; uint8_t v___x_763_; uint8_t v___x_764_; lean_object* v___y_765_; uint8_t v___y_766_; 
v_a_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc(v_a_758_);
lean_dec_ref_known(v___x_757_, 1);
v___x_759_ = lean_unsigned_to_nat(1u);
v___x_760_ = lean_mk_empty_array_with_capacity(v___x_759_);
v___x_761_ = lean_array_push(v___x_760_, v_r_747_);
v___x_762_ = 0;
v___x_763_ = 1;
v___x_764_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_761_, v_a_758_, v___x_762_, v___x_763_, v___x_762_, v___x_763_, v___x_764_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
lean_dec_ref(v___x_761_);
struct lean_results_1 _res = {v___y_765_, v___y_766_};
return _res;
}
else
{
lean_dec_ref(v_r_747_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_757_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_757_);
lean_dec_ref(v___x_757_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__2___boxed(lean_object* v_dec_767_, lean_object* v_r_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_optionT___lam__2(v_dec_767_, v_r_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec_ref(v___y_769_);
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__3(lean_object* v_a_778_, lean_object* v_r_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v___x_788_; 
lean_inc(v___y_786_);
lean_inc_ref(v___y_785_);
lean_inc(v___y_784_);
lean_inc_ref(v___y_783_);
lean_inc(v___y_782_);
lean_inc_ref(v___y_781_);
lean_inc_ref(v___y_780_);
v___x_788_ = lean_apply_8(v_a_778_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, lean_box(0));
if (lean_ptr_tag(v___x_788_) == 0)
{
lean_object* v_a_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; uint8_t v___x_793_; uint8_t v___x_794_; uint8_t v___x_795_; lean_object* v___y_796_; uint8_t v___y_797_; 
v_a_789_ = lean_ctor_get(v___x_788_, 0);
lean_inc(v_a_789_);
lean_dec_ref_known(v___x_788_, 1);
v___x_790_ = lean_unsigned_to_nat(1u);
v___x_791_ = lean_mk_empty_array_with_capacity(v___x_790_);
v___x_792_ = lean_array_push(v___x_791_, v_r_779_);
v___x_793_ = 0;
v___x_794_ = 1;
v___x_795_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_792_, v_a_789_, v___x_793_, v___x_794_, v___x_793_, v___x_794_, v___x_795_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v___y_796_ = _res.v0;
v___y_797_ = _res.v1;
}
lean_dec_ref(v___x_792_);
struct lean_results_1 _res = {v___y_796_, v___y_797_};
return _res;
}
else
{
lean_dec_ref(v_r_779_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_788_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_788_);
lean_dec_ref(v___x_788_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__3___boxed(lean_object* v_a_798_, lean_object* v_r_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v_res_808_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_optionT___lam__3(v_a_798_, v_r_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec_ref(v___y_800_);
return v_res_808_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___lam__0(lean_object* v_k_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v_b_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_){
_start:
{
lean_object* v___x_819_; 
lean_inc(v___y_817_);
lean_inc_ref(v___y_816_);
lean_inc(v___y_815_);
lean_inc_ref(v___y_814_);
lean_inc(v___y_812_);
lean_inc_ref(v___y_811_);
lean_inc_ref(v___y_810_);
v___x_819_ = lean_apply_9(v_k_809_, v_b_813_, v___y_810_, v___y_811_, v___y_812_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_819_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_819_);
lean_dec_ref(v___x_819_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v_b_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
lean_object* v_res_830_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___lam__0(v_k_820_, v___y_821_, v___y_822_, v___y_823_, v_b_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_);
v_res_830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_830_, 0, _res.v0);
}
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec(v___y_826_);
lean_dec_ref(v___y_825_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec_ref(v___y_821_);
return v_res_830_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg(lean_object* v_name_831_, uint8_t v_bi_832_, lean_object* v_type_833_, lean_object* v_k_834_, uint8_t v_kind_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
lean_object* v___f_844_; lean_object* v___y_845_; uint8_t v___y_846_; 
lean_inc(v___y_838_);
lean_inc_ref(v___y_837_);
lean_inc_ref(v___y_836_);
v___f_844_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_844_, 0, v_k_834_);
lean_closure_set(v___f_844_, 1, v___y_836_);
lean_closure_set(v___f_844_, 2, v___y_837_);
lean_closure_set(v___f_844_, 3, v___y_838_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_831_, v_bi_832_, v_type_833_, v___f_844_, v_kind_835_, v___y_839_, v___y_840_, v___y_841_, v___y_842_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
struct lean_results_1 _res = {v___y_845_, v___y_846_};
return _res;
}
else
{
uint8_t v_tag_847_; 
v_tag_847_ = 1;
struct lean_results_1 _res = {v___y_845_, v_tag_847_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg___boxed(lean_object* v_name_848_, lean_object* v_bi_849_, lean_object* v_type_850_, lean_object* v_k_851_, lean_object* v_kind_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
uint8_t v_bi_boxed_861_; uint8_t v_kind_boxed_862_; lean_object* v_res_863_; 
v_bi_boxed_861_ = lean_unbox(v_bi_849_);
v_kind_boxed_862_ = lean_unbox(v_kind_852_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg(v_name_848_, v_bi_boxed_861_, v_type_850_, v_k_851_, v_kind_boxed_862_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec_ref(v___y_853_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(lean_object* v_name_864_, lean_object* v_type_865_, lean_object* v_k_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_){
_start:
{
uint8_t v___x_875_; uint8_t v___x_876_; 
v___x_875_ = 0;
v___x_876_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg(v_name_864_, v___x_875_, v_type_865_, v_k_866_, v___x_876_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg___boxed(lean_object* v_name_879_, lean_object* v_type_880_, lean_object* v_k_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
lean_object* v_res_890_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(v_name_879_, v_type_880_, v_k_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_);
v_res_890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_890_, 0, _res.v0);
}
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec_ref(v___y_882_);
return v_res_890_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__4(void){
_start:
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_897_ = lean_box(0);
v___x_898_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__3));
v___x_899_ = l_Lean_mkConst(v___x_898_, v___x_897_);
return v___x_899_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__4(lean_object* v_a_900_, lean_object* v_getCont_901_, lean_object* v_resultName_902_, lean_object* v_resultType_903_, lean_object* v___f_904_, lean_object* v_baseMonadInfo_905_, lean_object* v_casesOnWrapper_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
lean_object* v___y_915_; uint8_t v___y_916_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v_a_900_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
if (v___y_916_ == 0)
{
lean_object* v___x_917_; 
lean_inc(v___y_913_);
lean_inc_ref(v___y_912_);
lean_inc(v___y_911_);
lean_inc_ref(v___y_910_);
lean_inc(v___y_909_);
lean_inc_ref(v___y_908_);
lean_inc_ref(v___y_907_);
v___x_917_ = lean_apply_8(v_getCont_901_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, lean_box(0));
if (lean_ptr_tag(v___x_917_) == 0)
{
lean_object* v_a_918_; lean_object* v___f_919_; lean_object* v___x_920_; lean_object* v___y_921_; uint8_t v___y_922_; 
v_a_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_a_918_);
lean_dec_ref_known(v___x_917_, 1);
v___f_919_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__3___boxed), 10, 1);
lean_closure_set(v___f_919_, 0, v_a_918_);
v___x_920_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_920_, v___y_912_, v___y_913_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___y_925_; uint8_t v___y_926_; 
v___x_923_ = lean_box(0);
v___x_924_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__4, &l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__4_once, _init_l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__4);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(v___y_921_, v___x_924_, v___f_919_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
lean_object* v___y_927_; uint8_t v___y_928_; 
lean_inc_ref(v_resultType_903_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(v_resultName_902_, v_resultType_903_, v___f_904_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
lean_object* v_doBlockResultType_929_; lean_object* v___y_930_; uint8_t v___y_931_; 
v_doBlockResultType_929_ = lean_ctor_get(v___y_907_, 3);
lean_inc_ref(v_doBlockResultType_929_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkMonadApp(v_doBlockResultType_929_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_930_ = _res.v0;
v___y_931_ = _res.v1;
}
if (v___y_931_ == 0)
{
lean_object* v_u_932_; lean_object* v_v_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; uint8_t v_tag_938_; 
v_u_932_ = lean_ctor_get(v_baseMonadInfo_905_, 1);
v_v_933_ = lean_ctor_get(v_baseMonadInfo_905_, 2);
lean_inc(v_v_933_);
v___x_934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_934_, 0, v_v_933_);
lean_ctor_set(v___x_934_, 1, v___x_923_);
lean_inc(v_u_932_);
v___x_935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_935_, 0, v_u_932_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = l_Lean_mkConst(v_casesOnWrapper_906_, v___x_935_);
v___x_937_ = l_Lean_mkApp5(v___x_936_, v_resultType_903_, v___y_930_, v___y_915_, v___y_925_, v___y_927_);
v_tag_938_ = 0;
struct lean_results_1 _res = {v___x_937_, v_tag_938_};
return _res;
}
else
{
lean_dec(v___y_927_);
lean_dec(v___y_925_);
lean_dec(v___y_915_);
lean_dec(v_casesOnWrapper_906_);
lean_dec_ref(v_resultType_903_);
struct lean_results_1 _res = {v___y_930_, v___y_931_};
return _res;
}
}
else
{
lean_dec(v___y_925_);
lean_dec(v___y_915_);
lean_dec(v_casesOnWrapper_906_);
lean_dec_ref(v_resultType_903_);
struct lean_results_1 _res = {v___y_927_, v___y_928_};
return _res;
}
}
else
{
lean_dec(v___y_915_);
lean_dec(v_casesOnWrapper_906_);
lean_dec_ref(v___f_904_);
lean_dec_ref(v_resultType_903_);
lean_dec(v_resultName_902_);
struct lean_results_1 _res = {v___y_925_, v___y_926_};
return _res;
}
}
else
{
uint8_t v_tag_939_; 
lean_dec_ref(v___f_919_);
lean_dec(v___y_915_);
lean_dec(v_casesOnWrapper_906_);
lean_dec_ref(v___f_904_);
lean_dec_ref(v_resultType_903_);
lean_dec(v_resultName_902_);
v_tag_939_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_939_};
return _res;
}
}
else
{
lean_object* v_a_940_; uint8_t v_tag_941_; 
lean_dec(v___y_915_);
lean_dec(v_casesOnWrapper_906_);
lean_dec_ref(v___f_904_);
lean_dec_ref(v_resultType_903_);
lean_dec(v_resultName_902_);
v_a_940_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_a_940_);
lean_dec_ref_known(v___x_917_, 1);
v_tag_941_ = 1;
struct lean_results_1 _res = {v_a_940_, v_tag_941_};
return _res;
}
}
else
{
lean_dec(v_casesOnWrapper_906_);
lean_dec_ref(v___f_904_);
lean_dec_ref(v_resultType_903_);
lean_dec(v_resultName_902_);
lean_dec_ref(v_getCont_901_);
struct lean_results_1 _res = {v___y_915_, v___y_916_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__4___boxed(lean_object* v_a_942_, lean_object* v_getCont_943_, lean_object* v_resultName_944_, lean_object* v_resultType_945_, lean_object* v___f_946_, lean_object* v_baseMonadInfo_947_, lean_object* v_casesOnWrapper_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v_res_957_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_optionT___lam__4(v_a_942_, v_getCont_943_, v_resultName_944_, v_resultType_945_, v___f_946_, v_baseMonadInfo_947_, v_casesOnWrapper_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
v_res_957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_957_, 0, _res.v0);
}
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
lean_dec(v___y_951_);
lean_dec_ref(v___y_950_);
lean_dec_ref(v___y_949_);
lean_dec_ref(v_baseMonadInfo_947_);
return v_res_957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__5(lean_object* v_getCont_961_, lean_object* v_baseMonadInfo_962_, lean_object* v_casesOnWrapper_963_, lean_object* v_restoreCont_964_, lean_object* v_dec_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_){
_start:
{
lean_object* v___f_974_; lean_object* v___x_975_; lean_object* v___y_976_; uint8_t v___y_977_; 
lean_inc_ref(v_dec_965_);
v___f_974_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__2___boxed), 10, 1);
lean_closure_set(v___f_974_, 0, v_dec_965_);
v___x_975_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_975_, v___y_971_, v___y_972_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
if (v___y_977_ == 0)
{
lean_object* v_resultName_978_; lean_object* v_resultType_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_990_; 
v_resultName_978_ = lean_ctor_get(v_dec_965_, 0);
v_resultType_979_ = lean_ctor_get(v_dec_965_, 1);
v_isSharedCheck_990_ = !lean_is_exclusive(v_dec_965_);
if (v_isSharedCheck_990_ == 0)
{
lean_object* v_unused_991_; 
v_unused_991_ = lean_ctor_get(v_dec_965_, 2);
lean_dec(v_unused_991_);
v___x_981_ = v_dec_965_;
v_isShared_982_ = v_isSharedCheck_990_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_resultType_979_);
lean_inc(v_resultName_978_);
lean_dec(v_dec_965_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_990_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___f_983_; lean_object* v___x_984_; uint8_t v___x_985_; lean_object* v___x_987_; 
lean_inc_ref(v_baseMonadInfo_962_);
lean_inc_ref(v_resultType_979_);
lean_inc(v___y_976_);
v___f_983_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__4___boxed), 15, 7);
lean_closure_set(v___f_983_, 0, v___y_976_);
lean_closure_set(v___f_983_, 1, v_getCont_961_);
lean_closure_set(v___f_983_, 2, v_resultName_978_);
lean_closure_set(v___f_983_, 3, v_resultType_979_);
lean_closure_set(v___f_983_, 4, v___f_974_);
lean_closure_set(v___f_983_, 5, v_baseMonadInfo_962_);
lean_closure_set(v___f_983_, 6, v_casesOnWrapper_963_);
v___x_984_ = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM(v_baseMonadInfo_962_, v_resultType_979_);
lean_dec_ref(v_baseMonadInfo_962_);
v___x_985_ = 0;
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 2, v___f_983_);
lean_ctor_set(v___x_981_, 1, v___x_984_);
lean_ctor_set(v___x_981_, 0, v___y_976_);
v___x_987_ = v___x_981_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v___y_976_);
lean_ctor_set(v_reuseFailAlloc_989_, 1, v___x_984_);
lean_ctor_set(v_reuseFailAlloc_989_, 2, v___f_983_);
v___x_987_ = v_reuseFailAlloc_989_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
lean_object* v___x_988_; 
lean_ctor_set_uint8(v___x_987_, sizeof(void*)*3, v___x_985_);
lean_inc(v___y_972_);
lean_inc_ref(v___y_971_);
lean_inc(v___y_970_);
lean_inc_ref(v___y_969_);
lean_inc(v___y_968_);
lean_inc_ref(v___y_967_);
lean_inc_ref(v___y_966_);
v___x_988_ = lean_apply_9(v_restoreCont_964_, v___x_987_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_988_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_988_);
lean_dec_ref(v___x_988_);
return _res;
}
}
}
else
{
uint8_t v_tag_992_; 
lean_dec_ref(v___f_974_);
lean_dec_ref(v_dec_965_);
lean_dec_ref(v_restoreCont_964_);
lean_dec(v_casesOnWrapper_963_);
lean_dec_ref(v_baseMonadInfo_962_);
lean_dec_ref(v_getCont_961_);
v_tag_992_ = 1;
struct lean_results_1 _res = {v___y_976_, v_tag_992_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__5___boxed(lean_object* v_getCont_993_, lean_object* v_baseMonadInfo_994_, lean_object* v_casesOnWrapper_995_, lean_object* v_restoreCont_996_, lean_object* v_dec_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
lean_object* v_res_1006_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_optionT___lam__5(v_getCont_993_, v_baseMonadInfo_994_, v_casesOnWrapper_995_, v_restoreCont_996_, v_dec_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
v_res_1006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1006_, 0, _res.v0);
}
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec_ref(v___y_998_);
return v_res_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__6(lean_object* v_baseMonadInfo_1007_, lean_object* v_stM_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM(v_baseMonadInfo_1007_, v___y_1009_);
lean_inc(v___y_1016_);
lean_inc_ref(v___y_1015_);
lean_inc(v___y_1014_);
lean_inc_ref(v___y_1013_);
lean_inc(v___y_1012_);
lean_inc_ref(v___y_1011_);
lean_inc_ref(v___y_1010_);
v___x_1019_ = lean_apply_9(v_stM_1008_, v___x_1018_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1019_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1019_);
lean_dec_ref(v___x_1019_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__6___boxed(lean_object* v_baseMonadInfo_1020_, lean_object* v_stM_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v_res_1031_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_optionT___lam__6(v_baseMonadInfo_1020_, v_stM_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec_ref(v_baseMonadInfo_1020_);
return v_res_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_optionT___lam__7(lean_object* v_m_1032_, lean_object* v_baseMonadInfo_1033_, lean_object* v_optionTWrapper_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v___x_1043_; 
lean_inc(v___y_1041_);
lean_inc_ref(v___y_1040_);
lean_inc(v___y_1039_);
lean_inc_ref(v___y_1038_);
lean_inc(v___y_1037_);
lean_inc_ref(v___y_1036_);
lean_inc_ref(v___y_1035_);
v___x_1043_ = lean_apply_8(v_m_1032_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, lean_box(0));
if (lean_ptr_tag(v___x_1043_) == 0)
{
lean_object* v_a_1044_; lean_object* v_u_1045_; lean_object* v_v_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; uint8_t v_tag_1052_; 
v_a_1044_ = lean_ctor_get(v___x_1043_, 0);
lean_inc(v_a_1044_);
lean_dec_ref_known(v___x_1043_, 1);
v_u_1045_ = lean_ctor_get(v_baseMonadInfo_1033_, 1);
v_v_1046_ = lean_ctor_get(v_baseMonadInfo_1033_, 2);
v___x_1047_ = lean_box(0);
lean_inc(v_v_1046_);
v___x_1048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1048_, 0, v_v_1046_);
lean_ctor_set(v___x_1048_, 1, v___x_1047_);
lean_inc(v_u_1045_);
v___x_1049_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1049_, 0, v_u_1045_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
v___x_1050_ = l_Lean_mkConst(v_optionTWrapper_1034_, v___x_1049_);
v___x_1051_ = l_Lean_Expr_app___override(v___x_1050_, v_a_1044_);
v_tag_1052_ = 0;
struct lean_results_1 _res = {v___x_1051_, v_tag_1052_};
return _res;
}
else
{
lean_dec(v_optionTWrapper_1034_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1043_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1043_);
lean_dec_ref(v___x_1043_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT___lam__7___boxed(lean_object* v_m_1053_, lean_object* v_baseMonadInfo_1054_, lean_object* v_optionTWrapper_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v_res_1064_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_optionT___lam__7(v_m_1053_, v_baseMonadInfo_1054_, v_optionTWrapper_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec_ref(v_baseMonadInfo_1054_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_optionT(lean_object* v_baseMonadInfo_1065_, lean_object* v_optionTWrapper_1066_, lean_object* v_casesOnWrapper_1067_, lean_object* v_getCont_1068_, lean_object* v_base_1069_){
_start:
{
lean_object* v_description_1070_; lean_object* v_m_1071_; lean_object* v_stM_1072_; lean_object* v_runInBase_1073_; lean_object* v_restoreCont_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1086_; 
v_description_1070_ = lean_ctor_get(v_base_1069_, 0);
v_m_1071_ = lean_ctor_get(v_base_1069_, 1);
v_stM_1072_ = lean_ctor_get(v_base_1069_, 2);
v_runInBase_1073_ = lean_ctor_get(v_base_1069_, 3);
v_restoreCont_1074_ = lean_ctor_get(v_base_1069_, 4);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_base_1069_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1076_ = v_base_1069_;
v_isShared_1077_ = v_isSharedCheck_1086_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_restoreCont_1074_);
lean_inc(v_runInBase_1073_);
lean_inc(v_stM_1072_);
lean_inc(v_m_1071_);
lean_inc(v_description_1070_);
lean_dec(v_base_1069_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1086_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___f_1078_; lean_object* v___f_1079_; lean_object* v___f_1080_; lean_object* v___f_1081_; lean_object* v___f_1082_; lean_object* v___x_1084_; 
v___f_1078_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__0___boxed), 10, 1);
lean_closure_set(v___f_1078_, 0, v_runInBase_1073_);
v___f_1079_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__1), 2, 1);
lean_closure_set(v___f_1079_, 0, v_description_1070_);
lean_inc_ref_n(v_baseMonadInfo_1065_, 2);
v___f_1080_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__5___boxed), 13, 4);
lean_closure_set(v___f_1080_, 0, v_getCont_1068_);
lean_closure_set(v___f_1080_, 1, v_baseMonadInfo_1065_);
lean_closure_set(v___f_1080_, 2, v_casesOnWrapper_1067_);
lean_closure_set(v___f_1080_, 3, v_restoreCont_1074_);
v___f_1081_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__6___boxed), 11, 2);
lean_closure_set(v___f_1081_, 0, v_baseMonadInfo_1065_);
lean_closure_set(v___f_1081_, 1, v_stM_1072_);
v___f_1082_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_optionT___lam__7___boxed), 11, 3);
lean_closure_set(v___f_1082_, 0, v_m_1071_);
lean_closure_set(v___f_1082_, 1, v_baseMonadInfo_1065_);
lean_closure_set(v___f_1082_, 2, v_optionTWrapper_1066_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 4, v___f_1080_);
lean_ctor_set(v___x_1076_, 3, v___f_1078_);
lean_ctor_set(v___x_1076_, 2, v___f_1081_);
lean_ctor_set(v___x_1076_, 1, v___f_1082_);
lean_ctor_set(v___x_1076_, 0, v___f_1079_);
v___x_1084_ = v___x_1076_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v___f_1079_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v___f_1082_);
lean_ctor_set(v_reuseFailAlloc_1085_, 2, v___f_1081_);
lean_ctor_set(v_reuseFailAlloc_1085_, 3, v___f_1078_);
lean_ctor_set(v_reuseFailAlloc_1085_, 4, v___f_1080_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
return v___x_1084_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0(lean_object* v_00_u03b1_1087_, lean_object* v_name_1088_, uint8_t v_bi_1089_, lean_object* v_type_1090_, lean_object* v_k_1091_, uint8_t v_kind_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___redArg(v_name_1088_, v_bi_1089_, v_type_1090_, v_k_1091_, v_kind_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1103_, lean_object* v_name_1104_, lean_object* v_bi_1105_, lean_object* v_type_1106_, lean_object* v_k_1107_, lean_object* v_kind_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
uint8_t v_bi_boxed_1117_; uint8_t v_kind_boxed_1118_; lean_object* v_res_1119_; 
v_bi_boxed_1117_ = lean_unbox(v_bi_1105_);
v_kind_boxed_1118_ = lean_unbox(v_kind_1108_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0_spec__0(v_00_u03b1_1103_, v_name_1104_, v_bi_boxed_1117_, v_type_1106_, v_k_1107_, v_kind_boxed_1118_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
lean_dec_ref(v___y_1109_);
return v_res_1119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0(lean_object* v_00_u03b1_1120_, lean_object* v_name_1121_, lean_object* v_type_1122_, lean_object* v_k_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(v_name_1121_, v_type_1122_, v_k_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_name_1135_, lean_object* v_type_1136_, lean_object* v_k_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v_res_1146_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0(v_00_u03b1_1134_, v_name_1135_, v_type_1136_, v_k_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_);
v_res_1146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1146_, 0, _res.v0);
}
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec_ref(v___y_1138_);
return v_res_1146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM(lean_object* v_baseMonadInfo_1150_, lean_object* v_getCont_1151_, lean_object* v_00_u03b1_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v___x_1161_; 
lean_inc(v_a_1159_);
lean_inc_ref(v_a_1158_);
lean_inc(v_a_1157_);
lean_inc_ref(v_a_1156_);
lean_inc(v_a_1155_);
lean_inc_ref(v_a_1154_);
lean_inc_ref(v_a_1153_);
v___x_1161_ = lean_apply_8(v_getCont_1151_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_, lean_box(0));
if (lean_ptr_tag(v___x_1161_) == 0)
{
lean_object* v_a_1162_; lean_object* v_u_1163_; lean_object* v_resultType_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1177_; 
v_a_1162_ = lean_ctor_get(v___x_1161_, 0);
lean_inc(v_a_1162_);
lean_dec_ref_known(v___x_1161_, 1);
v_u_1163_ = lean_ctor_get(v_baseMonadInfo_1150_, 1);
v_resultType_1164_ = lean_ctor_get(v_a_1162_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v_a_1162_);
if (v_isSharedCheck_1177_ == 0)
{
lean_object* v_unused_1178_; 
v_unused_1178_ = lean_ctor_get(v_a_1162_, 1);
lean_dec(v_unused_1178_);
v___x_1166_ = v_a_1162_;
v_isShared_1167_ = v_isSharedCheck_1177_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_resultType_1164_);
lean_dec(v_a_1162_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1177_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1168_; lean_object* v___x_1170_; 
v___x_1168_ = lean_box(0);
lean_inc(v_u_1163_);
if (v_isShared_1167_ == 0)
{
lean_ctor_set_tag(v___x_1166_, 1);
lean_ctor_set(v___x_1166_, 1, v___x_1168_);
lean_ctor_set(v___x_1166_, 0, v_u_1163_);
v___x_1170_ = v___x_1166_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_u_1163_);
lean_ctor_set(v_reuseFailAlloc_1176_, 1, v___x_1168_);
v___x_1170_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v_tag_1175_; 
v___x_1171_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__1));
lean_inc(v_u_1163_);
v___x_1172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1172_, 0, v_u_1163_);
lean_ctor_set(v___x_1172_, 1, v___x_1170_);
v___x_1173_ = l_Lean_mkConst(v___x_1171_, v___x_1172_);
v___x_1174_ = l_Lean_mkAppB(v___x_1173_, v_resultType_1164_, v_00_u03b1_1152_);
v_tag_1175_ = 0;
struct lean_results_1 _res = {v___x_1174_, v_tag_1175_};
return _res;
}
}
}
else
{
lean_object* v_a_1179_; uint8_t v_tag_1180_; 
lean_dec_ref(v_00_u03b1_1152_);
v_a_1179_ = lean_ctor_get(v___x_1161_, 0);
lean_inc(v_a_1179_);
lean_dec_ref_known(v___x_1161_, 1);
v_tag_1180_ = 1;
struct lean_results_1 _res = {v_a_1179_, v_tag_1180_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___boxed(lean_object* v_baseMonadInfo_1181_, lean_object* v_getCont_1182_, lean_object* v_00_u03b1_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v_res_1192_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM(v_baseMonadInfo_1181_, v_getCont_1182_, v_00_u03b1_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_);
v_res_1192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1192_, 0, _res.v0);
}
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
lean_dec(v_a_1186_);
lean_dec_ref(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec_ref(v_baseMonadInfo_1181_);
return v_res_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__0(lean_object* v_dec_1193_, lean_object* v_r_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_k_1203_; lean_object* v___x_1204_; 
v_k_1203_ = lean_ctor_get(v_dec_1193_, 2);
lean_inc_ref(v_k_1203_);
lean_dec_ref(v_dec_1193_);
lean_inc(v___y_1201_);
lean_inc_ref(v___y_1200_);
lean_inc(v___y_1199_);
lean_inc_ref(v___y_1198_);
lean_inc(v___y_1197_);
lean_inc_ref(v___y_1196_);
lean_inc_ref(v___y_1195_);
v___x_1204_ = lean_apply_8(v_k_1203_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, lean_box(0));
if (lean_ptr_tag(v___x_1204_) == 0)
{
lean_object* v_a_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; uint8_t v___x_1210_; uint8_t v___x_1211_; lean_object* v___y_1212_; uint8_t v___y_1213_; 
v_a_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc_n(v_a_1205_, 2);
lean_dec_ref_known(v___x_1204_, 1);
v___x_1206_ = lean_unsigned_to_nat(1u);
v___x_1207_ = lean_mk_empty_array_with_capacity(v___x_1206_);
v___x_1208_ = lean_array_push(v___x_1207_, v_r_1194_);
v___x_1209_ = 0;
v___x_1210_ = 1;
v___x_1211_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1208_, v_a_1205_, v___x_1209_, v___x_1210_, v___x_1209_, v___x_1210_, v___x_1211_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
v___y_1212_ = _res.v0;
v___y_1213_ = _res.v1;
}
lean_dec_ref(v___x_1208_);
if (v___y_1213_ == 0)
{
lean_object* v___x_1214_; 
v___x_1214_ = lean_infer_type(v_a_1205_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
if (lean_ptr_tag(v___x_1214_) == 0)
{
lean_object* v_a_1215_; lean_object* v___x_1216_; uint8_t v_tag_1217_; 
v_a_1215_ = lean_ctor_get(v___x_1214_, 0);
lean_inc(v_a_1215_);
lean_dec_ref_known(v___x_1214_, 1);
v___x_1216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1216_, 0, v___y_1212_);
lean_ctor_set(v___x_1216_, 1, v_a_1215_);
v_tag_1217_ = 0;
struct lean_results_1 _res = {v___x_1216_, v_tag_1217_};
return _res;
}
else
{
lean_object* v_a_1218_; uint8_t v_tag_1219_; 
lean_dec(v___y_1212_);
v_a_1218_ = lean_ctor_get(v___x_1214_, 0);
lean_inc(v_a_1218_);
lean_dec_ref_known(v___x_1214_, 1);
v_tag_1219_ = 1;
struct lean_results_1 _res = {v_a_1218_, v_tag_1219_};
return _res;
}
}
else
{
uint8_t v_tag_1220_; 
lean_dec(v_a_1205_);
v_tag_1220_ = 1;
struct lean_results_1 _res = {v___y_1212_, v_tag_1220_};
return _res;
}
}
else
{
lean_object* v_a_1221_; uint8_t v_tag_1222_; 
lean_dec_ref(v_r_1194_);
v_a_1221_ = lean_ctor_get(v___x_1204_, 0);
lean_inc(v_a_1221_);
lean_dec_ref_known(v___x_1204_, 1);
v_tag_1222_ = 1;
struct lean_results_1 _res = {v_a_1221_, v_tag_1222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__0___boxed(lean_object* v_dec_1223_, lean_object* v_r_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v_res_1233_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_exceptT___lam__0(v_dec_1223_, v_r_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v_res_1233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1233_, 0, _res.v0);
}
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec_ref(v___y_1226_);
lean_dec_ref(v___y_1225_);
return v_res_1233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__1(lean_object* v_a_1234_, lean_object* v_r_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_k_1244_; lean_object* v___x_1245_; 
v_k_1244_ = lean_ctor_get(v_a_1234_, 1);
lean_inc_ref(v_k_1244_);
lean_dec_ref(v_a_1234_);
lean_inc(v___y_1242_);
lean_inc_ref(v___y_1241_);
lean_inc(v___y_1240_);
lean_inc_ref(v___y_1239_);
lean_inc(v___y_1238_);
lean_inc_ref(v___y_1237_);
lean_inc_ref(v___y_1236_);
lean_inc_ref(v_r_1235_);
v___x_1245_ = lean_apply_9(v_k_1244_, v_r_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, lean_box(0));
if (lean_ptr_tag(v___x_1245_) == 0)
{
lean_object* v_a_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; uint8_t v___x_1251_; uint8_t v___x_1252_; lean_object* v___y_1253_; uint8_t v___y_1254_; 
v_a_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1245_, 1);
v___x_1247_ = lean_unsigned_to_nat(1u);
v___x_1248_ = lean_mk_empty_array_with_capacity(v___x_1247_);
v___x_1249_ = lean_array_push(v___x_1248_, v_r_1235_);
v___x_1250_ = 0;
v___x_1251_ = 1;
v___x_1252_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1249_, v_a_1246_, v___x_1250_, v___x_1251_, v___x_1250_, v___x_1251_, v___x_1252_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
v___y_1253_ = _res.v0;
v___y_1254_ = _res.v1;
}
lean_dec_ref(v___x_1249_);
struct lean_results_1 _res = {v___y_1253_, v___y_1254_};
return _res;
}
else
{
lean_dec_ref(v_r_1235_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1245_);
lean_dec_ref(v___x_1245_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__1___boxed(lean_object* v_a_1255_, lean_object* v_r_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
lean_object* v_res_1265_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_exceptT___lam__1(v_a_1255_, v_r_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v_res_1265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1265_, 0, _res.v0);
}
lean_dec(v___y_1263_);
lean_dec_ref(v___y_1262_);
lean_dec(v___y_1261_);
lean_dec_ref(v___y_1260_);
lean_dec(v___y_1259_);
lean_dec_ref(v___y_1258_);
lean_dec_ref(v___y_1257_);
return v_res_1265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__2(lean_object* v_a_1266_, lean_object* v_getCont_1267_, lean_object* v_resultName_1268_, lean_object* v_resultType_1269_, lean_object* v___f_1270_, lean_object* v_baseMonadInfo_1271_, lean_object* v_casesOnWrapper_1272_, lean_object* v_00_u03b5_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
lean_object* v___y_1282_; uint8_t v___y_1283_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v_a_1266_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
if (v___y_1283_ == 0)
{
lean_object* v___x_1284_; 
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc_ref(v___y_1277_);
lean_inc(v___y_1276_);
lean_inc_ref(v___y_1275_);
lean_inc_ref(v___y_1274_);
v___x_1284_ = lean_apply_8(v_getCont_1267_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, lean_box(0));
if (lean_ptr_tag(v___x_1284_) == 0)
{
lean_object* v_a_1285_; lean_object* v___f_1286_; lean_object* v___x_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; 
v_a_1285_ = lean_ctor_get(v___x_1284_, 0);
lean_inc_n(v_a_1285_, 2);
lean_dec_ref_known(v___x_1284_, 1);
v___f_1286_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__1___boxed), 10, 1);
lean_closure_set(v___f_1286_, 0, v_a_1285_);
v___x_1287_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_optionT___lam__4___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1287_, v___y_1279_, v___y_1280_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
if (v___y_1289_ == 0)
{
lean_object* v_resultType_1290_; lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1317_; 
v_resultType_1290_ = lean_ctor_get(v_a_1285_, 0);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_a_1285_);
if (v_isSharedCheck_1317_ == 0)
{
lean_object* v_unused_1318_; 
v_unused_1318_ = lean_ctor_get(v_a_1285_, 1);
lean_dec(v_unused_1318_);
v___x_1292_ = v_a_1285_;
v_isShared_1293_ = v_isSharedCheck_1317_;
goto v_resetjp_1291_;
}
else
{
lean_inc(v_resultType_1290_);
lean_dec(v_a_1285_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1317_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v___y_1294_; uint8_t v___y_1295_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(v___y_1288_, v_resultType_1290_, v___f_1286_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v___y_1294_ = _res.v0;
v___y_1295_ = _res.v1;
}
if (v___y_1295_ == 0)
{
lean_object* v___y_1296_; uint8_t v___y_1297_; 
lean_inc_ref(v_resultType_1269_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_ControlStack_optionT_spec__0___redArg(v_resultName_1268_, v_resultType_1269_, v___f_1270_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
lean_object* v_fst_1298_; lean_object* v_snd_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1315_; 
v_fst_1298_ = lean_ctor_get(v___y_1296_, 0);
v_snd_1299_ = lean_ctor_get(v___y_1296_, 1);
v_isSharedCheck_1315_ = !lean_is_exclusive(v___y_1296_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1301_ = v___y_1296_;
v_isShared_1302_ = v_isSharedCheck_1315_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_snd_1299_);
lean_inc(v_fst_1298_);
lean_dec(v___y_1296_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1315_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v_u_1303_; lean_object* v_v_1304_; lean_object* v___x_1305_; lean_object* v___x_1307_; 
v_u_1303_ = lean_ctor_get(v_baseMonadInfo_1271_, 1);
v_v_1304_ = lean_ctor_get(v_baseMonadInfo_1271_, 2);
v___x_1305_ = lean_box(0);
lean_inc(v_v_1304_);
if (v_isShared_1302_ == 0)
{
lean_ctor_set_tag(v___x_1301_, 1);
lean_ctor_set(v___x_1301_, 1, v___x_1305_);
lean_ctor_set(v___x_1301_, 0, v_v_1304_);
v___x_1307_ = v___x_1301_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_v_1304_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v___x_1305_);
v___x_1307_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
lean_object* v___x_1309_; 
lean_inc(v_u_1303_);
if (v_isShared_1293_ == 0)
{
lean_ctor_set_tag(v___x_1292_, 1);
lean_ctor_set(v___x_1292_, 1, v___x_1307_);
lean_ctor_set(v___x_1292_, 0, v_u_1303_);
v___x_1309_ = v___x_1292_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_u_1303_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v___x_1307_);
v___x_1309_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v_tag_1312_; 
v___x_1310_ = l_Lean_mkConst(v_casesOnWrapper_1272_, v___x_1309_);
v___x_1311_ = l_Lean_mkApp6(v___x_1310_, v_00_u03b5_1273_, v_resultType_1269_, v_snd_1299_, v___y_1282_, v___y_1294_, v_fst_1298_);
v_tag_1312_ = 0;
struct lean_results_1 _res = {v___x_1311_, v_tag_1312_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1316_; 
lean_dec(v___y_1294_);
lean_del_object(v___x_1292_);
lean_dec(v___y_1282_);
lean_dec_ref(v_00_u03b5_1273_);
lean_dec(v_casesOnWrapper_1272_);
lean_dec_ref(v_resultType_1269_);
v_tag_1316_ = 1;
struct lean_results_1 _res = {v___y_1296_, v_tag_1316_};
return _res;
}
}
else
{
lean_del_object(v___x_1292_);
lean_dec(v___y_1282_);
lean_dec_ref(v_00_u03b5_1273_);
lean_dec(v_casesOnWrapper_1272_);
lean_dec_ref(v___f_1270_);
lean_dec_ref(v_resultType_1269_);
lean_dec(v_resultName_1268_);
struct lean_results_1 _res = {v___y_1294_, v___y_1295_};
return _res;
}
}
}
else
{
uint8_t v_tag_1319_; 
lean_dec_ref(v___f_1286_);
lean_dec(v_a_1285_);
lean_dec(v___y_1282_);
lean_dec_ref(v_00_u03b5_1273_);
lean_dec(v_casesOnWrapper_1272_);
lean_dec_ref(v___f_1270_);
lean_dec_ref(v_resultType_1269_);
lean_dec(v_resultName_1268_);
v_tag_1319_ = 1;
struct lean_results_1 _res = {v___y_1288_, v_tag_1319_};
return _res;
}
}
else
{
lean_object* v_a_1320_; uint8_t v_tag_1321_; 
lean_dec(v___y_1282_);
lean_dec_ref(v_00_u03b5_1273_);
lean_dec(v_casesOnWrapper_1272_);
lean_dec_ref(v___f_1270_);
lean_dec_ref(v_resultType_1269_);
lean_dec(v_resultName_1268_);
v_a_1320_ = lean_ctor_get(v___x_1284_, 0);
lean_inc(v_a_1320_);
lean_dec_ref_known(v___x_1284_, 1);
v_tag_1321_ = 1;
struct lean_results_1 _res = {v_a_1320_, v_tag_1321_};
return _res;
}
}
else
{
lean_dec_ref(v_00_u03b5_1273_);
lean_dec(v_casesOnWrapper_1272_);
lean_dec_ref(v___f_1270_);
lean_dec_ref(v_resultType_1269_);
lean_dec(v_resultName_1268_);
lean_dec_ref(v_getCont_1267_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__2___boxed(lean_object* v_a_1322_, lean_object* v_getCont_1323_, lean_object* v_resultName_1324_, lean_object* v_resultType_1325_, lean_object* v___f_1326_, lean_object* v_baseMonadInfo_1327_, lean_object* v_casesOnWrapper_1328_, lean_object* v_00_u03b5_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
lean_object* v_res_1338_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_exceptT___lam__2(v_a_1322_, v_getCont_1323_, v_resultName_1324_, v_resultType_1325_, v___f_1326_, v_baseMonadInfo_1327_, v_casesOnWrapper_1328_, v_00_u03b5_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_);
v_res_1338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1338_, 0, _res.v0);
}
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec_ref(v___y_1330_);
lean_dec_ref(v_baseMonadInfo_1327_);
return v_res_1338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__3(lean_object* v_getCont_1339_, lean_object* v_baseMonadInfo_1340_, lean_object* v_casesOnWrapper_1341_, lean_object* v_00_u03b5_1342_, lean_object* v_restoreCont_1343_, lean_object* v_dec_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_){
_start:
{
lean_object* v___f_1353_; lean_object* v___x_1354_; lean_object* v___y_1355_; uint8_t v___y_1356_; 
lean_inc_ref(v_dec_1344_);
v___f_1353_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__0___boxed), 10, 1);
lean_closure_set(v___f_1353_, 0, v_dec_1344_);
v___x_1354_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_optionT___lam__5___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1354_, v___y_1350_, v___y_1351_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
lean_object* v_resultName_1357_; lean_object* v_resultType_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1371_; 
v_resultName_1357_ = lean_ctor_get(v_dec_1344_, 0);
v_resultType_1358_ = lean_ctor_get(v_dec_1344_, 1);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_dec_1344_);
if (v_isSharedCheck_1371_ == 0)
{
lean_object* v_unused_1372_; 
v_unused_1372_ = lean_ctor_get(v_dec_1344_, 2);
lean_dec(v_unused_1372_);
v___x_1360_ = v_dec_1344_;
v_isShared_1361_ = v_isSharedCheck_1371_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_resultType_1358_);
lean_inc(v_resultName_1357_);
lean_dec(v_dec_1344_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1371_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___f_1362_; lean_object* v___y_1363_; uint8_t v___y_1364_; 
lean_inc_ref(v_baseMonadInfo_1340_);
lean_inc_ref(v_resultType_1358_);
lean_inc_ref(v_getCont_1339_);
lean_inc(v___y_1355_);
v___f_1362_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__2___boxed), 16, 8);
lean_closure_set(v___f_1362_, 0, v___y_1355_);
lean_closure_set(v___f_1362_, 1, v_getCont_1339_);
lean_closure_set(v___f_1362_, 2, v_resultName_1357_);
lean_closure_set(v___f_1362_, 3, v_resultType_1358_);
lean_closure_set(v___f_1362_, 4, v___f_1353_);
lean_closure_set(v___f_1362_, 5, v_baseMonadInfo_1340_);
lean_closure_set(v___f_1362_, 6, v_casesOnWrapper_1341_);
lean_closure_set(v___f_1362_, 7, v_00_u03b5_1342_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM(v_baseMonadInfo_1340_, v_getCont_1339_, v_resultType_1358_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
lean_dec_ref(v_baseMonadInfo_1340_);
if (v___y_1364_ == 0)
{
uint8_t v___x_1365_; lean_object* v___x_1367_; 
v___x_1365_ = 0;
if (v_isShared_1361_ == 0)
{
lean_ctor_set(v___x_1360_, 2, v___f_1362_);
lean_ctor_set(v___x_1360_, 1, v___y_1363_);
lean_ctor_set(v___x_1360_, 0, v___y_1355_);
v___x_1367_ = v___x_1360_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v___y_1355_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v___y_1363_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v___f_1362_);
v___x_1367_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
lean_object* v___x_1368_; 
lean_ctor_set_uint8(v___x_1367_, sizeof(void*)*3, v___x_1365_);
lean_inc(v___y_1351_);
lean_inc_ref(v___y_1350_);
lean_inc(v___y_1349_);
lean_inc_ref(v___y_1348_);
lean_inc(v___y_1347_);
lean_inc_ref(v___y_1346_);
lean_inc_ref(v___y_1345_);
v___x_1368_ = lean_apply_9(v_restoreCont_1343_, v___x_1367_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1368_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1368_);
lean_dec_ref(v___x_1368_);
return _res;
}
}
else
{
uint8_t v_tag_1370_; 
lean_dec_ref(v___f_1362_);
lean_del_object(v___x_1360_);
lean_dec(v___y_1355_);
lean_dec_ref(v_restoreCont_1343_);
v_tag_1370_ = 1;
struct lean_results_1 _res = {v___y_1363_, v_tag_1370_};
return _res;
}
}
}
else
{
uint8_t v_tag_1373_; 
lean_dec_ref(v___f_1353_);
lean_dec_ref(v_dec_1344_);
lean_dec_ref(v_restoreCont_1343_);
lean_dec_ref(v_00_u03b5_1342_);
lean_dec(v_casesOnWrapper_1341_);
lean_dec_ref(v_baseMonadInfo_1340_);
lean_dec_ref(v_getCont_1339_);
v_tag_1373_ = 1;
struct lean_results_1 _res = {v___y_1355_, v_tag_1373_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__3___boxed(lean_object* v_getCont_1374_, lean_object* v_baseMonadInfo_1375_, lean_object* v_casesOnWrapper_1376_, lean_object* v_00_u03b5_1377_, lean_object* v_restoreCont_1378_, lean_object* v_dec_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
lean_object* v_res_1388_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_exceptT___lam__3(v_getCont_1374_, v_baseMonadInfo_1375_, v_casesOnWrapper_1376_, v_00_u03b5_1377_, v_restoreCont_1378_, v_dec_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_);
v_res_1388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1388_, 0, _res.v0);
}
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec_ref(v___y_1380_);
return v_res_1388_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__1(void){
_start:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1390_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__0));
v___x_1391_ = l_Lean_stringToMessageData(v___x_1390_);
return v___x_1391_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__3(void){
_start:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; 
v___x_1393_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__2));
v___x_1394_ = l_Lean_stringToMessageData(v___x_1393_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__4(lean_object* v_00_u03b5_1395_, lean_object* v_description_1396_, lean_object* v_x_1397_){
_start:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1398_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__1, &l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__1_once, _init_l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__1);
v___x_1399_ = l_Lean_MessageData_ofExpr(v_00_u03b5_1395_);
v___x_1400_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1398_);
lean_ctor_set(v___x_1400_, 1, v___x_1399_);
v___x_1401_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__3, &l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__3_once, _init_l_Lean_Elab_Do_ControlStack_exceptT___lam__4___closed__3);
v___x_1402_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1400_);
lean_ctor_set(v___x_1402_, 1, v___x_1401_);
v___x_1403_ = lean_box(0);
v___x_1404_ = lean_apply_1(v_description_1396_, v___x_1403_);
v___x_1405_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1402_);
lean_ctor_set(v___x_1405_, 1, v___x_1404_);
return v___x_1405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__5(lean_object* v_baseMonadInfo_1406_, lean_object* v_getCont_1407_, lean_object* v_stM_1408_, lean_object* v_00_u03b1_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_){
_start:
{
lean_object* v___y_1418_; uint8_t v___y_1419_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM(v_baseMonadInfo_1406_, v_getCont_1407_, v_00_u03b1_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
lean_object* v___x_1420_; 
lean_inc(v___y_1416_);
lean_inc_ref(v___y_1415_);
lean_inc(v___y_1414_);
lean_inc_ref(v___y_1413_);
lean_inc(v___y_1412_);
lean_inc_ref(v___y_1411_);
lean_inc_ref(v___y_1410_);
v___x_1420_ = lean_apply_9(v_stM_1408_, v___y_1418_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1420_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1420_);
lean_dec_ref(v___x_1420_);
return _res;
}
else
{
lean_dec_ref(v_stM_1408_);
struct lean_results_1 _res = {v___y_1418_, v___y_1419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__5___boxed(lean_object* v_baseMonadInfo_1421_, lean_object* v_getCont_1422_, lean_object* v_stM_1423_, lean_object* v_00_u03b1_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_){
_start:
{
lean_object* v_res_1433_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_exceptT___lam__5(v_baseMonadInfo_1421_, v_getCont_1422_, v_stM_1423_, v_00_u03b1_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v_res_1433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1433_, 0, _res.v0);
}
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec_ref(v_baseMonadInfo_1421_);
return v_res_1433_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__6(lean_object* v_runInBase_1438_, lean_object* v_e_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_){
_start:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___y_1452_; uint8_t v___y_1453_; 
v___x_1448_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__6___closed__1));
v___x_1449_ = lean_unsigned_to_nat(1u);
v___x_1450_ = lean_mk_empty_array_with_capacity(v___x_1449_);
v___x_1451_ = lean_array_push(v___x_1450_, v_e_1439_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_1448_, v___x_1451_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
lean_object* v___x_1454_; 
lean_inc(v___y_1446_);
lean_inc_ref(v___y_1445_);
lean_inc(v___y_1444_);
lean_inc_ref(v___y_1443_);
lean_inc(v___y_1442_);
lean_inc_ref(v___y_1441_);
lean_inc_ref(v___y_1440_);
v___x_1454_ = lean_apply_9(v_runInBase_1438_, v___y_1452_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1454_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1454_);
lean_dec_ref(v___x_1454_);
return _res;
}
else
{
lean_dec_ref(v_runInBase_1438_);
struct lean_results_1 _res = {v___y_1452_, v___y_1453_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__6___boxed(lean_object* v_runInBase_1455_, lean_object* v_e_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
lean_object* v_res_1465_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_exceptT___lam__6(v_runInBase_1455_, v_e_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
v_res_1465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1465_, 0, _res.v0);
}
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec_ref(v___y_1457_);
return v_res_1465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_exceptT___lam__7(lean_object* v_m_1466_, lean_object* v_baseMonadInfo_1467_, lean_object* v_exceptTWrapper_1468_, lean_object* v_00_u03b5_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
lean_object* v___x_1478_; 
lean_inc(v___y_1476_);
lean_inc_ref(v___y_1475_);
lean_inc(v___y_1474_);
lean_inc_ref(v___y_1473_);
lean_inc(v___y_1472_);
lean_inc_ref(v___y_1471_);
lean_inc_ref(v___y_1470_);
v___x_1478_ = lean_apply_8(v_m_1466_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, lean_box(0));
if (lean_ptr_tag(v___x_1478_) == 0)
{
lean_object* v_a_1479_; lean_object* v_u_1480_; lean_object* v_v_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; uint8_t v_tag_1487_; 
v_a_1479_ = lean_ctor_get(v___x_1478_, 0);
lean_inc(v_a_1479_);
lean_dec_ref_known(v___x_1478_, 1);
v_u_1480_ = lean_ctor_get(v_baseMonadInfo_1467_, 1);
v_v_1481_ = lean_ctor_get(v_baseMonadInfo_1467_, 2);
v___x_1482_ = lean_box(0);
lean_inc(v_v_1481_);
v___x_1483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1483_, 0, v_v_1481_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
lean_inc(v_u_1480_);
v___x_1484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1484_, 0, v_u_1480_);
lean_ctor_set(v___x_1484_, 1, v___x_1483_);
v___x_1485_ = l_Lean_mkConst(v_exceptTWrapper_1468_, v___x_1484_);
v___x_1486_ = l_Lean_mkAppB(v___x_1485_, v_00_u03b5_1469_, v_a_1479_);
v_tag_1487_ = 0;
struct lean_results_1 _res = {v___x_1486_, v_tag_1487_};
return _res;
}
else
{
lean_dec_ref(v_00_u03b5_1469_);
lean_dec(v_exceptTWrapper_1468_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1478_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1478_);
lean_dec_ref(v___x_1478_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT___lam__7___boxed(lean_object* v_m_1488_, lean_object* v_baseMonadInfo_1489_, lean_object* v_exceptTWrapper_1490_, lean_object* v_00_u03b5_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v_res_1500_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_exceptT___lam__7(v_m_1488_, v_baseMonadInfo_1489_, v_exceptTWrapper_1490_, v_00_u03b5_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
v_res_1500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1500_, 0, _res.v0);
}
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec_ref(v_baseMonadInfo_1489_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_exceptT(lean_object* v_baseMonadInfo_1501_, lean_object* v_exceptTWrapper_1502_, lean_object* v_casesOnWrapper_1503_, lean_object* v_getCont_1504_, lean_object* v_00_u03b5_1505_, lean_object* v_base_1506_){
_start:
{
lean_object* v_description_1507_; lean_object* v_m_1508_; lean_object* v_stM_1509_; lean_object* v_runInBase_1510_; lean_object* v_restoreCont_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1523_; 
v_description_1507_ = lean_ctor_get(v_base_1506_, 0);
v_m_1508_ = lean_ctor_get(v_base_1506_, 1);
v_stM_1509_ = lean_ctor_get(v_base_1506_, 2);
v_runInBase_1510_ = lean_ctor_get(v_base_1506_, 3);
v_restoreCont_1511_ = lean_ctor_get(v_base_1506_, 4);
v_isSharedCheck_1523_ = !lean_is_exclusive(v_base_1506_);
if (v_isSharedCheck_1523_ == 0)
{
v___x_1513_ = v_base_1506_;
v_isShared_1514_ = v_isSharedCheck_1523_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_restoreCont_1511_);
lean_inc(v_runInBase_1510_);
lean_inc(v_stM_1509_);
lean_inc(v_m_1508_);
lean_inc(v_description_1507_);
lean_dec(v_base_1506_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1523_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___f_1515_; lean_object* v___f_1516_; lean_object* v___f_1517_; lean_object* v___f_1518_; lean_object* v___f_1519_; lean_object* v___x_1521_; 
lean_inc_ref_n(v_00_u03b5_1505_, 2);
lean_inc_ref_n(v_baseMonadInfo_1501_, 2);
lean_inc_ref(v_getCont_1504_);
v___f_1515_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__3___boxed), 14, 5);
lean_closure_set(v___f_1515_, 0, v_getCont_1504_);
lean_closure_set(v___f_1515_, 1, v_baseMonadInfo_1501_);
lean_closure_set(v___f_1515_, 2, v_casesOnWrapper_1503_);
lean_closure_set(v___f_1515_, 3, v_00_u03b5_1505_);
lean_closure_set(v___f_1515_, 4, v_restoreCont_1511_);
v___f_1516_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__4), 3, 2);
lean_closure_set(v___f_1516_, 0, v_00_u03b5_1505_);
lean_closure_set(v___f_1516_, 1, v_description_1507_);
v___f_1517_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__5___boxed), 12, 3);
lean_closure_set(v___f_1517_, 0, v_baseMonadInfo_1501_);
lean_closure_set(v___f_1517_, 1, v_getCont_1504_);
lean_closure_set(v___f_1517_, 2, v_stM_1509_);
v___f_1518_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__6___boxed), 10, 1);
lean_closure_set(v___f_1518_, 0, v_runInBase_1510_);
v___f_1519_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_exceptT___lam__7___boxed), 12, 4);
lean_closure_set(v___f_1519_, 0, v_m_1508_);
lean_closure_set(v___f_1519_, 1, v_baseMonadInfo_1501_);
lean_closure_set(v___f_1519_, 2, v_exceptTWrapper_1502_);
lean_closure_set(v___f_1519_, 3, v_00_u03b5_1505_);
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 4, v___f_1515_);
lean_ctor_set(v___x_1513_, 3, v___f_1518_);
lean_ctor_set(v___x_1513_, 2, v___f_1517_);
lean_ctor_set(v___x_1513_, 1, v___f_1519_);
lean_ctor_set(v___x_1513_, 0, v___f_1516_);
v___x_1521_ = v___x_1513_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v___f_1516_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v___f_1519_);
lean_ctor_set(v_reuseFailAlloc_1522_, 2, v___f_1517_);
lean_ctor_set(v_reuseFailAlloc_1522_, 3, v___f_1518_);
lean_ctor_set(v_reuseFailAlloc_1522_, 4, v___f_1515_);
v___x_1521_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
return v___x_1521_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_earlyReturnT(lean_object* v_baseMonadInfo_1533_, lean_object* v_00_u03c1_1534_, lean_object* v_m_1535_){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; 
v___x_1536_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__1));
v___x_1537_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__4));
v___x_1538_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_earlyReturnT___closed__5));
v___x_1539_ = l_Lean_Elab_Do_ControlStack_exceptT(v_baseMonadInfo_1533_, v___x_1536_, v___x_1537_, v___x_1538_, v_00_u03c1_1534_, v_m_1535_);
return v___x_1539_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; 
v___x_1541_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__0));
v___x_1542_ = l_Lean_stringToMessageData(v___x_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_breakT___lam__0(lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v___y_1551_; uint8_t v___y_1552_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getBreakCont___redArg(v___y_1543_);
v___y_1551_ = _res.v0;
v___y_1552_ = _res.v1;
}
if (v___y_1552_ == 0)
{
if (!lean_is_scalar(v___y_1551_))
{
lean_object* v_val_1556_; uint8_t v_tag_1557_; 
v_val_1556_ = lean_ctor_get(v___y_1551_, 0);
lean_inc(v_val_1556_);
lean_dec_ref_known(v___y_1551_, 1);
v_tag_1557_ = 0;
struct lean_results_1 _res = {v_val_1556_, v_tag_1557_};
return _res;
}
else
{
lean_object* v___x_1553_; 
v___x_1553_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__1, &l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__1_once, _init_l_Lean_Elab_Do_ControlStack_breakT___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(v___x_1553_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
}
}
else
{
uint8_t v_tag_1558_; 
v_tag_1558_ = 1;
struct lean_results_1 _res = {v___y_1551_, v_tag_1558_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_breakT___lam__0___boxed(lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_){
_start:
{
lean_object* v_res_1567_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_breakT___lam__0(v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v_res_1567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1567_, 0, _res.v0);
}
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
lean_dec(v___y_1563_);
lean_dec_ref(v___y_1562_);
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec_ref(v___y_1559_);
return v_res_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_breakT(lean_object* v_baseMonadInfo_1576_, lean_object* v_m_1577_){
_start:
{
lean_object* v_getCont_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v_getCont_1578_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_breakT___closed__0));
v___x_1579_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_breakT___closed__2));
v___x_1580_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_breakT___closed__4));
v___x_1581_ = l_Lean_Elab_Do_ControlStack_optionT(v_baseMonadInfo_1576_, v___x_1579_, v___x_1580_, v_getCont_1578_, v_m_1577_);
return v___x_1581_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__0));
v___x_1584_ = l_Lean_stringToMessageData(v___x_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_continueT___lam__0(lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v___y_1593_; uint8_t v___y_1594_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getContinueCont___redArg(v___y_1585_);
v___y_1593_ = _res.v0;
v___y_1594_ = _res.v1;
}
if (v___y_1594_ == 0)
{
if (!lean_is_scalar(v___y_1593_))
{
lean_object* v_val_1598_; uint8_t v_tag_1599_; 
v_val_1598_ = lean_ctor_get(v___y_1593_, 0);
lean_inc(v_val_1598_);
lean_dec_ref_known(v___y_1593_, 1);
v_tag_1599_ = 0;
struct lean_results_1 _res = {v_val_1598_, v_tag_1599_};
return _res;
}
else
{
lean_object* v___x_1595_; 
v___x_1595_ = lean_obj_once(&l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__1, &l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__1_once, _init_l_Lean_Elab_Do_ControlStack_continueT___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(v___x_1595_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
}
}
else
{
uint8_t v_tag_1600_; 
v_tag_1600_ = 1;
struct lean_results_1 _res = {v___y_1593_, v_tag_1600_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_continueT___lam__0___boxed(lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v_res_1609_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_continueT___lam__0(v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_);
v_res_1609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1609_, 0, _res.v0);
}
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec_ref(v___y_1601_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_continueT(lean_object* v_baseMonadInfo_1618_, lean_object* v_m_1619_){
_start:
{
lean_object* v_getCont_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v_getCont_1620_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_continueT___closed__0));
v___x_1621_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_continueT___closed__2));
v___x_1622_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_continueT___closed__4));
v___x_1623_ = l_Lean_Elab_Do_ControlStack_optionT(v_baseMonadInfo_1618_, v___x_1621_, v___x_1622_, v_getCont_1620_, v_m_1619_);
return v___x_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad(lean_object* v_mi_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_){
_start:
{
lean_object* v_m_1635_; lean_object* v_u_1636_; lean_object* v_v_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v_m_1635_ = lean_ctor_get(v_mi_1627_, 0);
lean_inc_ref(v_m_1635_);
v_u_1636_ = lean_ctor_get(v_mi_1627_, 1);
lean_inc(v_u_1636_);
v_v_1637_ = lean_ctor_get(v_mi_1627_, 2);
lean_inc(v_v_1637_);
lean_dec_ref(v_mi_1627_);
v___x_1638_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___closed__1));
v___x_1639_ = lean_box(0);
v___x_1640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1640_, 0, v_v_1637_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
v___x_1641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1641_, 0, v_u_1636_);
lean_ctor_set(v___x_1641_, 1, v___x_1640_);
v___x_1642_ = l_Lean_mkConst(v___x_1638_, v___x_1641_);
v___x_1643_ = l_Lean_Expr_app___override(v___x_1642_, v_m_1635_);
v___x_1644_ = lean_box(0);
return l_Lean_Elab_Term_mkInstMVar(v___x_1643_, v___x_1644_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad___boxed(lean_object* v_mi_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_){
_start:
{
lean_object* v_res_1655_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad(v_mi_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_, v_a_1652_, v_a_1653_);
v_res_1655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1655_, 0, _res.v0);
}
lean_dec(v_a_1653_);
lean_dec_ref(v_a_1652_);
lean_dec(v_a_1651_);
lean_dec_ref(v_a_1650_);
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
return v_res_1655_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__1(void){
_start:
{
lean_object* v___x_1657_; lean_object* v___x_1658_; 
v___x_1657_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__0));
v___x_1658_ = l_Lean_stringToMessageData(v___x_1657_);
return v___x_1658_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__3(void){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___x_1660_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__2));
v___x_1661_ = l_Lean_stringToMessageData(v___x_1660_);
return v___x_1661_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__5(void){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__4));
v___x_1664_ = l_Lean_stringToMessageData(v___x_1663_);
return v___x_1664_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__7(void){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__6));
v___x_1667_ = l_Lean_stringToMessageData(v___x_1666_);
return v___x_1667_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg(lean_object* v_msg_1668_, lean_object* v_expected_1669_, lean_object* v_actual_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_){
_start:
{
lean_object* v___y_1676_; uint8_t v___y_1677_; 
lean_inc_ref(v_actual_1670_);
lean_inc_ref(v_expected_1669_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expected_1669_, v_actual_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_);
v___y_1676_ = _res.v0;
v___y_1677_ = _res.v1;
}
if (v___y_1677_ == 0)
{
uint8_t v___x_1678_; 
v___x_1678_ = lean_unbox(v___y_1676_);
lean_dec(v___y_1676_);
if (v___x_1678_ == 0)
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1679_ = lean_obj_once(&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__1, &l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__1_once, _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__1);
v___x_1680_ = l_Lean_stringToMessageData(v_msg_1668_);
v___x_1681_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1679_);
lean_ctor_set(v___x_1681_, 1, v___x_1680_);
v___x_1682_ = lean_obj_once(&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__3, &l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__3_once, _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__3);
v___x_1683_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1681_);
lean_ctor_set(v___x_1683_, 1, v___x_1682_);
v___x_1684_ = l_Lean_MessageData_ofExpr(v_expected_1669_);
v___x_1685_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1683_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = lean_obj_once(&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__5, &l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__5_once, _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__5);
v___x_1687_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1685_);
lean_ctor_set(v___x_1687_, 1, v___x_1686_);
v___x_1688_ = l_Lean_MessageData_ofExpr(v_actual_1670_);
v___x_1689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1687_);
lean_ctor_set(v___x_1689_, 1, v___x_1688_);
v___x_1690_ = lean_obj_once(&l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__7, &l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__7_once, _init_l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___closed__7);
v___x_1691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1689_);
lean_ctor_set(v___x_1691_, 1, v___x_1690_);
return l_Lean_throwError___at___00Lean_Elab_Do_ControlStack_unStM_spec__0___redArg(v___x_1691_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_);
}
else
{
lean_object* v___x_1694_; uint8_t v_tag_1695_; 
lean_dec_ref(v_actual_1670_);
lean_dec_ref(v_expected_1669_);
lean_dec_ref(v_msg_1668_);
v___x_1694_ = lean_box(0);
v_tag_1695_ = 0;
struct lean_results_1 _res = {v___x_1694_, v_tag_1695_};
return _res;
}
}
else
{
uint8_t v_tag_1696_; 
lean_dec_ref(v_actual_1670_);
lean_dec_ref(v_expected_1669_);
lean_dec_ref(v_msg_1668_);
v_tag_1696_ = 1;
struct lean_results_1 _res = {v___y_1676_, v_tag_1696_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg___boxed(lean_object* v_msg_1697_, lean_object* v_expected_1698_, lean_object* v_actual_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_){
_start:
{
lean_object* v_res_1705_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg(v_msg_1697_, v_expected_1698_, v_actual_1699_, v_a_1700_, v_a_1701_, v_a_1702_, v_a_1703_);
v_res_1705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1705_, 0, _res.v0);
}
lean_dec(v_a_1703_);
lean_dec_ref(v_a_1702_);
lean_dec(v_a_1701_);
lean_dec_ref(v_a_1700_);
return v_res_1705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq(lean_object* v_msg_1706_, lean_object* v_expected_1707_, lean_object* v_actual_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_){
_start:
{
return l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg(v_msg_1706_, v_expected_1707_, v_actual_1708_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___boxed(lean_object* v_msg_1719_, lean_object* v_expected_1720_, lean_object* v_actual_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq(v_msg_1719_, v_expected_1720_, v_actual_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec(v_a_1728_);
lean_dec_ref(v_a_1727_);
lean_dec(v_a_1726_);
lean_dec_ref(v_a_1725_);
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
lean_dec_ref(v_a_1722_);
return v_res_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkBreak(lean_object* v_base_1736_, uint8_t v_hasContinue_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v_m_1746_; lean_object* v_runInBase_1747_; lean_object* v___x_1749_; uint8_t v_isShared_1750_; uint8_t v_isSharedCheck_1792_; 
v_m_1746_ = lean_ctor_get(v_base_1736_, 1);
v_runInBase_1747_ = lean_ctor_get(v_base_1736_, 3);
v_isSharedCheck_1792_ = !lean_is_exclusive(v_base_1736_);
if (v_isSharedCheck_1792_ == 0)
{
lean_object* v_unused_1793_; lean_object* v_unused_1794_; lean_object* v_unused_1795_; 
v_unused_1793_ = lean_ctor_get(v_base_1736_, 4);
lean_dec(v_unused_1793_);
v_unused_1794_ = lean_ctor_get(v_base_1736_, 2);
lean_dec(v_unused_1794_);
v_unused_1795_ = lean_ctor_get(v_base_1736_, 0);
lean_dec(v_unused_1795_);
v___x_1749_ = v_base_1736_;
v_isShared_1750_ = v_isSharedCheck_1792_;
goto v_resetjp_1748_;
}
else
{
lean_inc(v_runInBase_1747_);
lean_inc(v_m_1746_);
lean_dec(v_base_1736_);
v___x_1749_ = lean_box(0);
v_isShared_1750_ = v_isSharedCheck_1792_;
goto v_resetjp_1748_;
}
v_resetjp_1748_:
{
lean_object* v___x_1751_; 
lean_inc(v_a_1744_);
lean_inc_ref(v_a_1743_);
lean_inc(v_a_1742_);
lean_inc_ref(v_a_1741_);
lean_inc(v_a_1740_);
lean_inc_ref(v_a_1739_);
lean_inc_ref(v_a_1738_);
v___x_1751_ = lean_apply_8(v_m_1746_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, lean_box(0));
if (lean_ptr_tag(v___x_1751_) == 0)
{
lean_object* v_monadInfo_1752_; lean_object* v_a_1753_; lean_object* v_doBlockResultType_1754_; lean_object* v_u_1755_; lean_object* v_v_1756_; lean_object* v_cachedPUnit_1757_; lean_object* v_cachedPUnitUnit_1758_; lean_object* v___x_1760_; 
v_monadInfo_1752_ = lean_ctor_get(v_a_1738_, 0);
v_a_1753_ = lean_ctor_get(v___x_1751_, 0);
lean_inc_n(v_a_1753_, 2);
lean_dec_ref_known(v___x_1751_, 1);
v_doBlockResultType_1754_ = lean_ctor_get(v_a_1738_, 3);
v_u_1755_ = lean_ctor_get(v_monadInfo_1752_, 1);
v_v_1756_ = lean_ctor_get(v_monadInfo_1752_, 2);
v_cachedPUnit_1757_ = lean_ctor_get(v_monadInfo_1752_, 3);
v_cachedPUnitUnit_1758_ = lean_ctor_get(v_monadInfo_1752_, 4);
lean_inc_ref(v_cachedPUnitUnit_1758_);
lean_inc_ref(v_cachedPUnit_1757_);
lean_inc(v_v_1756_);
lean_inc(v_u_1755_);
if (v_isShared_1750_ == 0)
{
lean_ctor_set(v___x_1749_, 4, v_cachedPUnitUnit_1758_);
lean_ctor_set(v___x_1749_, 3, v_cachedPUnit_1757_);
lean_ctor_set(v___x_1749_, 2, v_v_1756_);
lean_ctor_set(v___x_1749_, 1, v_u_1755_);
lean_ctor_set(v___x_1749_, 0, v_a_1753_);
v___x_1760_ = v___x_1749_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v_a_1753_);
lean_ctor_set(v_reuseFailAlloc_1791_, 1, v_u_1755_);
lean_ctor_set(v_reuseFailAlloc_1791_, 2, v_v_1756_);
lean_ctor_set(v_reuseFailAlloc_1791_, 3, v_cachedPUnit_1757_);
lean_ctor_set(v_reuseFailAlloc_1791_, 4, v_cachedPUnitUnit_1758_);
v___x_1760_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___y_1761_; uint8_t v___y_1762_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad(v___x_1760_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
if (v___y_1762_ == 0)
{
lean_object* v___x_1763_; uint8_t v___x_1764_; lean_object* v___y_1765_; uint8_t v___y_1766_; 
v___x_1763_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_unStM___closed__1));
v___x_1764_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkFreshResultType___redArg(v___x_1763_, v___x_1764_, v_a_1738_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
if (v___y_1766_ == 0)
{
lean_object* v___y_1768_; 
if (v_hasContinue_1737_ == 0)
{
v___y_1768_ = v___y_1765_;
goto v___jp_1767_;
}
else
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; 
v___x_1786_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_optionT_stM___closed__1));
v___x_1787_ = lean_box(0);
lean_inc(v_u_1755_);
v___x_1788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1788_, 0, v_u_1755_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
v___x_1789_ = l_Lean_mkConst(v___x_1786_, v___x_1788_);
v___x_1790_ = l_Lean_Expr_app___override(v___x_1789_, v___y_1765_);
v___y_1768_ = v___x_1790_;
goto v___jp_1767_;
}
v___jp_1767_:
{
lean_object* v___y_1769_; uint8_t v___y_1770_; 
lean_inc_ref(v_doBlockResultType_1754_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkMonadApp(v_doBlockResultType_1754_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1769_ = _res.v0;
v___y_1770_ = _res.v1;
}
if (v___y_1770_ == 0)
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1771_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkBreak___closed__1));
v___x_1772_ = lean_box(0);
lean_inc(v_v_1756_);
v___x_1773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1773_, 0, v_v_1756_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
lean_inc(v_u_1755_);
v___x_1774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1774_, 0, v_u_1755_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
v___x_1775_ = l_Lean_mkConst(v___x_1771_, v___x_1774_);
v___x_1776_ = l_Lean_mkApp3(v___x_1775_, v___y_1768_, v_a_1753_, v___y_1761_);
lean_inc(v_a_1744_);
lean_inc_ref(v_a_1743_);
lean_inc(v_a_1742_);
lean_inc_ref(v_a_1741_);
lean_inc(v_a_1740_);
lean_inc_ref(v_a_1739_);
lean_inc_ref(v_a_1738_);
v___x_1777_ = lean_apply_9(v_runInBase_1747_, v___x_1776_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, lean_box(0));
if (lean_ptr_tag(v___x_1777_) == 0)
{
lean_object* v_a_1778_; lean_object* v___x_1779_; 
v_a_1778_ = lean_ctor_get(v___x_1777_, 0);
lean_inc_n(v_a_1778_, 2);
lean_dec_ref_known(v___x_1777_, 1);
v___x_1779_ = lean_infer_type(v_a_1778_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
if (lean_ptr_tag(v___x_1779_) == 0)
{
lean_object* v_a_1780_; lean_object* v___x_1781_; lean_object* v___y_1782_; uint8_t v___y_1783_; 
v_a_1780_ = lean_ctor_get(v___x_1779_, 0);
lean_inc(v_a_1780_);
lean_dec_ref_known(v___x_1779_, 1);
v___x_1781_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkBreak___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg(v___x_1781_, v___y_1769_, v_a_1780_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1782_ = _res.v0;
v___y_1783_ = _res.v1;
}
if (v___y_1783_ == 0)
{
uint8_t v_tag_1784_; 
lean_dec(v___y_1782_);
v_tag_1784_ = 0;
struct lean_results_1 _res = {v_a_1778_, v_tag_1784_};
return _res;
}
else
{
uint8_t v_tag_1785_; 
lean_dec(v_a_1778_);
v_tag_1785_ = 1;
struct lean_results_1 _res = {v___y_1782_, v_tag_1785_};
return _res;
}
}
else
{
lean_dec(v_a_1778_);
lean_dec(v___y_1769_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1779_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1779_);
lean_dec_ref(v___x_1779_);
return _res;
}
}
else
{
lean_dec(v___y_1769_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1777_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1777_);
lean_dec_ref(v___x_1777_);
return _res;
}
}
else
{
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1761_);
lean_dec(v_a_1753_);
lean_dec_ref(v_runInBase_1747_);
struct lean_results_1 _res = {v___y_1769_, v___y_1770_};
return _res;
}
}
}
else
{
lean_dec(v___y_1761_);
lean_dec(v_a_1753_);
lean_dec_ref(v_runInBase_1747_);
struct lean_results_1 _res = {v___y_1765_, v___y_1766_};
return _res;
}
}
else
{
lean_dec(v_a_1753_);
lean_dec_ref(v_runInBase_1747_);
struct lean_results_1 _res = {v___y_1761_, v___y_1762_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1749_);
lean_dec_ref(v_runInBase_1747_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1751_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1751_);
lean_dec_ref(v___x_1751_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkBreak___boxed(lean_object* v_base_1796_, lean_object* v_hasContinue_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_){
_start:
{
uint8_t v_hasContinue_boxed_1806_; lean_object* v_res_1807_; 
v_hasContinue_boxed_1806_ = lean_unbox(v_hasContinue_1797_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_mkBreak(v_base_1796_, v_hasContinue_boxed_1806_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_);
v_res_1807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1807_, 0, _res.v0);
}
lean_dec(v_a_1804_);
lean_dec_ref(v_a_1803_);
lean_dec(v_a_1802_);
lean_dec_ref(v_a_1801_);
lean_dec(v_a_1800_);
lean_dec_ref(v_a_1799_);
lean_dec_ref(v_a_1798_);
return v_res_1807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkContinue(lean_object* v_base_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_){
_start:
{
lean_object* v_m_1822_; lean_object* v_runInBase_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1861_; 
v_m_1822_ = lean_ctor_get(v_base_1813_, 1);
v_runInBase_1823_ = lean_ctor_get(v_base_1813_, 3);
v_isSharedCheck_1861_ = !lean_is_exclusive(v_base_1813_);
if (v_isSharedCheck_1861_ == 0)
{
lean_object* v_unused_1862_; lean_object* v_unused_1863_; lean_object* v_unused_1864_; 
v_unused_1862_ = lean_ctor_get(v_base_1813_, 4);
lean_dec(v_unused_1862_);
v_unused_1863_ = lean_ctor_get(v_base_1813_, 2);
lean_dec(v_unused_1863_);
v_unused_1864_ = lean_ctor_get(v_base_1813_, 0);
lean_dec(v_unused_1864_);
v___x_1825_ = v_base_1813_;
v_isShared_1826_ = v_isSharedCheck_1861_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_runInBase_1823_);
lean_inc(v_m_1822_);
lean_dec(v_base_1813_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1861_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1827_; 
lean_inc(v_a_1820_);
lean_inc_ref(v_a_1819_);
lean_inc(v_a_1818_);
lean_inc_ref(v_a_1817_);
lean_inc(v_a_1816_);
lean_inc_ref(v_a_1815_);
lean_inc_ref(v_a_1814_);
v___x_1827_ = lean_apply_8(v_m_1822_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, lean_box(0));
if (lean_ptr_tag(v___x_1827_) == 0)
{
lean_object* v_monadInfo_1828_; lean_object* v_a_1829_; lean_object* v_doBlockResultType_1830_; lean_object* v_u_1831_; lean_object* v_v_1832_; lean_object* v_cachedPUnit_1833_; lean_object* v_cachedPUnitUnit_1834_; lean_object* v___x_1836_; 
v_monadInfo_1828_ = lean_ctor_get(v_a_1814_, 0);
v_a_1829_ = lean_ctor_get(v___x_1827_, 0);
lean_inc_n(v_a_1829_, 2);
lean_dec_ref_known(v___x_1827_, 1);
v_doBlockResultType_1830_ = lean_ctor_get(v_a_1814_, 3);
v_u_1831_ = lean_ctor_get(v_monadInfo_1828_, 1);
v_v_1832_ = lean_ctor_get(v_monadInfo_1828_, 2);
v_cachedPUnit_1833_ = lean_ctor_get(v_monadInfo_1828_, 3);
v_cachedPUnitUnit_1834_ = lean_ctor_get(v_monadInfo_1828_, 4);
lean_inc_ref(v_cachedPUnitUnit_1834_);
lean_inc_ref(v_cachedPUnit_1833_);
lean_inc(v_v_1832_);
lean_inc(v_u_1831_);
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 4, v_cachedPUnitUnit_1834_);
lean_ctor_set(v___x_1825_, 3, v_cachedPUnit_1833_);
lean_ctor_set(v___x_1825_, 2, v_v_1832_);
lean_ctor_set(v___x_1825_, 1, v_u_1831_);
lean_ctor_set(v___x_1825_, 0, v_a_1829_);
v___x_1836_ = v___x_1825_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v_a_1829_);
lean_ctor_set(v_reuseFailAlloc_1860_, 1, v_u_1831_);
lean_ctor_set(v_reuseFailAlloc_1860_, 2, v_v_1832_);
lean_ctor_set(v_reuseFailAlloc_1860_, 3, v_cachedPUnit_1833_);
lean_ctor_set(v_reuseFailAlloc_1860_, 4, v_cachedPUnitUnit_1834_);
v___x_1836_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
lean_object* v___y_1837_; uint8_t v___y_1838_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad(v___x_1836_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
if (v___y_1838_ == 0)
{
lean_object* v___x_1839_; uint8_t v___x_1840_; lean_object* v___y_1841_; uint8_t v___y_1842_; 
v___x_1839_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_unStM___closed__1));
v___x_1840_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkFreshResultType___redArg(v___x_1839_, v___x_1840_, v_a_1814_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
lean_object* v___y_1843_; uint8_t v___y_1844_; 
lean_inc_ref(v_doBlockResultType_1830_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkMonadApp(v_doBlockResultType_1830_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_);
v___y_1843_ = _res.v0;
v___y_1844_ = _res.v1;
}
if (v___y_1844_ == 0)
{
lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1845_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkContinue___closed__1));
v___x_1846_ = lean_box(0);
lean_inc(v_v_1832_);
v___x_1847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1847_, 0, v_v_1832_);
lean_ctor_set(v___x_1847_, 1, v___x_1846_);
lean_inc(v_u_1831_);
v___x_1848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1848_, 0, v_u_1831_);
lean_ctor_set(v___x_1848_, 1, v___x_1847_);
v___x_1849_ = l_Lean_mkConst(v___x_1845_, v___x_1848_);
v___x_1850_ = l_Lean_mkApp3(v___x_1849_, v___y_1841_, v_a_1829_, v___y_1837_);
lean_inc(v_a_1820_);
lean_inc_ref(v_a_1819_);
lean_inc(v_a_1818_);
lean_inc_ref(v_a_1817_);
lean_inc(v_a_1816_);
lean_inc_ref(v_a_1815_);
lean_inc_ref(v_a_1814_);
v___x_1851_ = lean_apply_9(v_runInBase_1823_, v___x_1850_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, lean_box(0));
if (lean_ptr_tag(v___x_1851_) == 0)
{
lean_object* v_a_1852_; lean_object* v___x_1853_; 
v_a_1852_ = lean_ctor_get(v___x_1851_, 0);
lean_inc_n(v_a_1852_, 2);
lean_dec_ref_known(v___x_1851_, 1);
v___x_1853_ = lean_infer_type(v_a_1852_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_);
if (lean_ptr_tag(v___x_1853_) == 0)
{
lean_object* v_a_1854_; lean_object* v___x_1855_; lean_object* v___y_1856_; uint8_t v___y_1857_; 
v_a_1854_ = lean_ctor_get(v___x_1853_, 0);
lean_inc(v_a_1854_);
lean_dec_ref_known(v___x_1853_, 1);
v___x_1855_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkContinue___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg(v___x_1855_, v___y_1843_, v_a_1854_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_);
v___y_1856_ = _res.v0;
v___y_1857_ = _res.v1;
}
if (v___y_1857_ == 0)
{
uint8_t v_tag_1858_; 
lean_dec(v___y_1856_);
v_tag_1858_ = 0;
struct lean_results_1 _res = {v_a_1852_, v_tag_1858_};
return _res;
}
else
{
uint8_t v_tag_1859_; 
lean_dec(v_a_1852_);
v_tag_1859_ = 1;
struct lean_results_1 _res = {v___y_1856_, v_tag_1859_};
return _res;
}
}
else
{
lean_dec(v_a_1852_);
lean_dec(v___y_1843_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1853_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1853_);
lean_dec_ref(v___x_1853_);
return _res;
}
}
else
{
lean_dec(v___y_1843_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1851_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1851_);
lean_dec_ref(v___x_1851_);
return _res;
}
}
else
{
lean_dec(v___y_1841_);
lean_dec(v___y_1837_);
lean_dec(v_a_1829_);
lean_dec_ref(v_runInBase_1823_);
struct lean_results_1 _res = {v___y_1843_, v___y_1844_};
return _res;
}
}
else
{
lean_dec(v___y_1837_);
lean_dec(v_a_1829_);
lean_dec_ref(v_runInBase_1823_);
struct lean_results_1 _res = {v___y_1841_, v___y_1842_};
return _res;
}
}
else
{
lean_dec(v_a_1829_);
lean_dec_ref(v_runInBase_1823_);
struct lean_results_1 _res = {v___y_1837_, v___y_1838_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1825_);
lean_dec_ref(v_runInBase_1823_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1827_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1827_);
lean_dec_ref(v___x_1827_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkContinue___boxed(lean_object* v_base_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_){
_start:
{
lean_object* v_res_1874_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_mkContinue(v_base_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec(v_a_1872_);
lean_dec_ref(v_a_1871_);
lean_dec(v_a_1870_);
lean_dec_ref(v_a_1869_);
lean_dec(v_a_1868_);
lean_dec_ref(v_a_1867_);
lean_dec_ref(v_a_1866_);
return v_res_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkReturn(lean_object* v_base_1883_, lean_object* v_r_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_){
_start:
{
lean_object* v_m_1893_; lean_object* v_runInBase_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1934_; 
v_m_1893_ = lean_ctor_get(v_base_1883_, 1);
v_runInBase_1894_ = lean_ctor_get(v_base_1883_, 3);
v_isSharedCheck_1934_ = !lean_is_exclusive(v_base_1883_);
if (v_isSharedCheck_1934_ == 0)
{
lean_object* v_unused_1935_; lean_object* v_unused_1936_; lean_object* v_unused_1937_; 
v_unused_1935_ = lean_ctor_get(v_base_1883_, 4);
lean_dec(v_unused_1935_);
v_unused_1936_ = lean_ctor_get(v_base_1883_, 2);
lean_dec(v_unused_1936_);
v_unused_1937_ = lean_ctor_get(v_base_1883_, 0);
lean_dec(v_unused_1937_);
v___x_1896_ = v_base_1883_;
v_isShared_1897_ = v_isSharedCheck_1934_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_runInBase_1894_);
lean_inc(v_m_1893_);
lean_dec(v_base_1883_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1934_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1898_; 
lean_inc(v_a_1891_);
lean_inc_ref(v_a_1890_);
lean_inc(v_a_1889_);
lean_inc_ref(v_a_1888_);
lean_inc(v_a_1887_);
lean_inc_ref(v_a_1886_);
lean_inc_ref(v_a_1885_);
v___x_1898_ = lean_apply_8(v_m_1893_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, lean_box(0));
if (lean_ptr_tag(v___x_1898_) == 0)
{
lean_object* v_monadInfo_1899_; lean_object* v_a_1900_; lean_object* v_doBlockResultType_1901_; lean_object* v_u_1902_; lean_object* v_v_1903_; lean_object* v_cachedPUnit_1904_; lean_object* v_cachedPUnitUnit_1905_; lean_object* v___x_1907_; 
v_monadInfo_1899_ = lean_ctor_get(v_a_1885_, 0);
v_a_1900_ = lean_ctor_get(v___x_1898_, 0);
lean_inc_n(v_a_1900_, 2);
lean_dec_ref_known(v___x_1898_, 1);
v_doBlockResultType_1901_ = lean_ctor_get(v_a_1885_, 3);
v_u_1902_ = lean_ctor_get(v_monadInfo_1899_, 1);
v_v_1903_ = lean_ctor_get(v_monadInfo_1899_, 2);
v_cachedPUnit_1904_ = lean_ctor_get(v_monadInfo_1899_, 3);
v_cachedPUnitUnit_1905_ = lean_ctor_get(v_monadInfo_1899_, 4);
lean_inc_ref(v_cachedPUnitUnit_1905_);
lean_inc_ref(v_cachedPUnit_1904_);
lean_inc(v_v_1903_);
lean_inc(v_u_1902_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 4, v_cachedPUnitUnit_1905_);
lean_ctor_set(v___x_1896_, 3, v_cachedPUnit_1904_);
lean_ctor_set(v___x_1896_, 2, v_v_1903_);
lean_ctor_set(v___x_1896_, 1, v_u_1902_);
lean_ctor_set(v___x_1896_, 0, v_a_1900_);
v___x_1907_ = v___x_1896_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v_a_1900_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v_u_1902_);
lean_ctor_set(v_reuseFailAlloc_1933_, 2, v_v_1903_);
lean_ctor_set(v_reuseFailAlloc_1933_, 3, v_cachedPUnit_1904_);
lean_ctor_set(v_reuseFailAlloc_1933_, 4, v_cachedPUnitUnit_1905_);
v___x_1907_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
lean_object* v___y_1908_; uint8_t v___y_1909_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad(v___x_1907_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
if (v___y_1909_ == 0)
{
lean_object* v___x_1910_; 
lean_inc_ref(v_r_1884_);
v___x_1910_ = lean_infer_type(v_r_1884_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_);
if (lean_ptr_tag(v___x_1910_) == 0)
{
lean_object* v_a_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; lean_object* v___y_1914_; uint8_t v___y_1915_; 
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_a_1911_);
lean_dec_ref_known(v___x_1910_, 1);
v___x_1912_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkReturn___closed__1));
v___x_1913_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkFreshResultType___redArg(v___x_1912_, v___x_1913_, v_a_1885_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_);
v___y_1914_ = _res.v0;
v___y_1915_ = _res.v1;
}
if (v___y_1915_ == 0)
{
lean_object* v___y_1916_; uint8_t v___y_1917_; 
lean_inc_ref(v_doBlockResultType_1901_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkMonadApp(v_doBlockResultType_1901_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_);
v___y_1916_ = _res.v0;
v___y_1917_ = _res.v1;
}
if (v___y_1917_ == 0)
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___y_1926_; uint8_t v___y_1927_; 
v___x_1918_ = ((lean_object*)(l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_exceptT_stM___closed__1));
v___x_1919_ = lean_box(0);
lean_inc(v_v_1903_);
v___x_1920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1920_, 0, v_v_1903_);
lean_ctor_set(v___x_1920_, 1, v___x_1919_);
lean_inc(v_u_1902_);
v___x_1921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1921_, 0, v_u_1902_);
lean_ctor_set(v___x_1921_, 1, v___x_1920_);
lean_inc_ref(v___x_1921_);
v___x_1922_ = l_Lean_mkConst(v___x_1918_, v___x_1921_);
lean_inc(v___y_1914_);
lean_inc(v_a_1911_);
v___x_1923_ = l_Lean_mkAppB(v___x_1922_, v_a_1911_, v___y_1914_);
lean_inc(v_a_1900_);
v___x_1924_ = l_Lean_Expr_app___override(v_a_1900_, v___x_1923_);
v___x_1925_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkReturn___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_synthUsingDefEq___redArg(v___x_1925_, v___y_1916_, v___x_1924_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_);
v___y_1926_ = _res.v0;
v___y_1927_ = _res.v1;
}
if (v___y_1927_ == 0)
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
lean_dec(v___y_1926_);
v___x_1928_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkReturn___closed__4));
v___x_1929_ = l_Lean_mkConst(v___x_1928_, v___x_1921_);
v___x_1930_ = l_Lean_mkApp5(v___x_1929_, v_a_1911_, v_a_1900_, v___y_1914_, v___y_1908_, v_r_1884_);
lean_inc(v_a_1891_);
lean_inc_ref(v_a_1890_);
lean_inc(v_a_1889_);
lean_inc_ref(v_a_1888_);
lean_inc(v_a_1887_);
lean_inc_ref(v_a_1886_);
lean_inc_ref(v_a_1885_);
v___x_1931_ = lean_apply_9(v_runInBase_1894_, v___x_1930_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1931_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1931_);
lean_dec_ref(v___x_1931_);
return _res;
}
else
{
uint8_t v_tag_1932_; 
lean_dec_ref_known(v___x_1921_, 2);
lean_dec(v___y_1914_);
lean_dec(v_a_1911_);
lean_dec(v___y_1908_);
lean_dec(v_a_1900_);
lean_dec_ref(v_runInBase_1894_);
lean_dec_ref(v_r_1884_);
v_tag_1932_ = 1;
struct lean_results_1 _res = {v___y_1926_, v_tag_1932_};
return _res;
}
}
else
{
lean_dec(v___y_1914_);
lean_dec(v_a_1911_);
lean_dec(v___y_1908_);
lean_dec(v_a_1900_);
lean_dec_ref(v_runInBase_1894_);
lean_dec_ref(v_r_1884_);
struct lean_results_1 _res = {v___y_1916_, v___y_1917_};
return _res;
}
}
else
{
lean_dec(v_a_1911_);
lean_dec(v___y_1908_);
lean_dec(v_a_1900_);
lean_dec_ref(v_runInBase_1894_);
lean_dec_ref(v_r_1884_);
struct lean_results_1 _res = {v___y_1914_, v___y_1915_};
return _res;
}
}
else
{
lean_dec(v___y_1908_);
lean_dec(v_a_1900_);
lean_dec_ref(v_runInBase_1894_);
lean_dec_ref(v_r_1884_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1910_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1910_);
lean_dec_ref(v___x_1910_);
return _res;
}
}
else
{
lean_dec(v_a_1900_);
lean_dec_ref(v_runInBase_1894_);
lean_dec_ref(v_r_1884_);
struct lean_results_1 _res = {v___y_1908_, v___y_1909_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1896_);
lean_dec_ref(v_runInBase_1894_);
lean_dec_ref(v_r_1884_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1898_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1898_);
lean_dec_ref(v___x_1898_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkReturn___boxed(lean_object* v_base_1938_, lean_object* v_r_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
lean_object* v_res_1948_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_mkReturn(v_base_1938_, v_r_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
v_res_1948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1948_, 0, _res.v0);
}
lean_dec(v_a_1946_);
lean_dec_ref(v_a_1945_);
lean_dec(v_a_1944_);
lean_dec_ref(v_a_1943_);
lean_dec(v_a_1942_);
lean_dec_ref(v_a_1941_);
lean_dec_ref(v_a_1940_);
return v_res_1948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_ControlStack_mkPure(lean_object* v_base_1963_, lean_object* v_resultName_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_){
_start:
{
lean_object* v_m_1973_; lean_object* v_runInBase_1974_; lean_object* v___x_1976_; uint8_t v_isShared_1977_; uint8_t v_isSharedCheck_2007_; 
v_m_1973_ = lean_ctor_get(v_base_1963_, 1);
v_runInBase_1974_ = lean_ctor_get(v_base_1963_, 3);
v_isSharedCheck_2007_ = !lean_is_exclusive(v_base_1963_);
if (v_isSharedCheck_2007_ == 0)
{
lean_object* v_unused_2008_; lean_object* v_unused_2009_; lean_object* v_unused_2010_; 
v_unused_2008_ = lean_ctor_get(v_base_1963_, 4);
lean_dec(v_unused_2008_);
v_unused_2009_ = lean_ctor_get(v_base_1963_, 2);
lean_dec(v_unused_2009_);
v_unused_2010_ = lean_ctor_get(v_base_1963_, 0);
lean_dec(v_unused_2010_);
v___x_1976_ = v_base_1963_;
v_isShared_1977_ = v_isSharedCheck_2007_;
goto v_resetjp_1975_;
}
else
{
lean_inc(v_runInBase_1974_);
lean_inc(v_m_1973_);
lean_dec(v_base_1963_);
v___x_1976_ = lean_box(0);
v_isShared_1977_ = v_isSharedCheck_2007_;
goto v_resetjp_1975_;
}
v_resetjp_1975_:
{
lean_object* v___x_1978_; 
lean_inc(v_a_1971_);
lean_inc_ref(v_a_1970_);
lean_inc(v_a_1969_);
lean_inc_ref(v_a_1968_);
lean_inc(v_a_1967_);
lean_inc_ref(v_a_1966_);
lean_inc_ref(v_a_1965_);
v___x_1978_ = lean_apply_8(v_m_1973_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, lean_box(0));
if (lean_ptr_tag(v___x_1978_) == 0)
{
lean_object* v_monadInfo_1979_; lean_object* v_a_1980_; lean_object* v_u_1981_; lean_object* v_v_1982_; lean_object* v_cachedPUnit_1983_; lean_object* v_cachedPUnitUnit_1984_; lean_object* v___x_1986_; 
v_monadInfo_1979_ = lean_ctor_get(v_a_1965_, 0);
v_a_1980_ = lean_ctor_get(v___x_1978_, 0);
lean_inc_n(v_a_1980_, 2);
lean_dec_ref_known(v___x_1978_, 1);
v_u_1981_ = lean_ctor_get(v_monadInfo_1979_, 1);
v_v_1982_ = lean_ctor_get(v_monadInfo_1979_, 2);
v_cachedPUnit_1983_ = lean_ctor_get(v_monadInfo_1979_, 3);
v_cachedPUnitUnit_1984_ = lean_ctor_get(v_monadInfo_1979_, 4);
lean_inc_ref(v_cachedPUnitUnit_1984_);
lean_inc_ref(v_cachedPUnit_1983_);
lean_inc(v_v_1982_);
lean_inc(v_u_1981_);
if (v_isShared_1977_ == 0)
{
lean_ctor_set(v___x_1976_, 4, v_cachedPUnitUnit_1984_);
lean_ctor_set(v___x_1976_, 3, v_cachedPUnit_1983_);
lean_ctor_set(v___x_1976_, 2, v_v_1982_);
lean_ctor_set(v___x_1976_, 1, v_u_1981_);
lean_ctor_set(v___x_1976_, 0, v_a_1980_);
v___x_1986_ = v___x_1976_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v_a_1980_);
lean_ctor_set(v_reuseFailAlloc_2006_, 1, v_u_1981_);
lean_ctor_set(v_reuseFailAlloc_2006_, 2, v_v_1982_);
lean_ctor_set(v_reuseFailAlloc_2006_, 3, v_cachedPUnit_1983_);
lean_ctor_set(v_reuseFailAlloc_2006_, 4, v_cachedPUnitUnit_1984_);
v___x_1986_ = v_reuseFailAlloc_2006_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
lean_object* v___y_1987_; uint8_t v___y_1988_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_Control_0__Lean_Elab_Do_mkInstMonad(v___x_1986_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_);
v___y_1987_ = _res.v0;
v___y_1988_ = _res.v1;
}
if (v___y_1988_ == 0)
{
lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___y_1998_; uint8_t v___y_1999_; 
v___x_1989_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkPure___closed__2));
v___x_1990_ = lean_box(0);
lean_inc(v_v_1982_);
v___x_1991_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1991_, 0, v_v_1982_);
lean_ctor_set(v___x_1991_, 1, v___x_1990_);
lean_inc(v_u_1981_);
v___x_1992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1992_, 0, v_u_1981_);
lean_ctor_set(v___x_1992_, 1, v___x_1991_);
lean_inc_ref_n(v___x_1992_, 2);
v___x_1993_ = l_Lean_mkConst(v___x_1989_, v___x_1992_);
v___x_1994_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkPure___closed__4));
v___x_1995_ = l_Lean_mkConst(v___x_1994_, v___x_1992_);
lean_inc_n(v_a_1980_, 2);
v___x_1996_ = l_Lean_mkAppB(v___x_1995_, v_a_1980_, v___y_1987_);
v___x_1997_ = l_Lean_mkAppB(v___x_1993_, v_a_1980_, v___x_1996_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v_resultName_1964_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_);
v___y_1998_ = _res.v0;
v___y_1999_ = _res.v1;
}
if (v___y_1999_ == 0)
{
lean_object* v___x_2000_; 
lean_inc(v___y_1998_);
v___x_2000_ = lean_infer_type(v___y_1998_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_);
if (lean_ptr_tag(v___x_2000_) == 0)
{
lean_object* v_a_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v_a_2001_ = lean_ctor_get(v___x_2000_, 0);
lean_inc(v_a_2001_);
lean_dec_ref_known(v___x_2000_, 1);
v___x_2002_ = ((lean_object*)(l_Lean_Elab_Do_ControlStack_mkPure___closed__7));
v___x_2003_ = l_Lean_mkConst(v___x_2002_, v___x_1992_);
v___x_2004_ = l_Lean_mkApp4(v___x_2003_, v_a_1980_, v___x_1997_, v_a_2001_, v___y_1998_);
lean_inc(v_a_1971_);
lean_inc_ref(v_a_1970_);
lean_inc(v_a_1969_);
lean_inc_ref(v_a_1968_);
lean_inc(v_a_1967_);
lean_inc_ref(v_a_1966_);
lean_inc_ref(v_a_1965_);
v___x_2005_ = lean_apply_9(v_runInBase_1974_, v___x_2004_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2005_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2005_);
lean_dec_ref(v___x_2005_);
return _res;
}
else
{
lean_dec(v___y_1998_);
lean_dec_ref(v___x_1997_);
lean_dec_ref_known(v___x_1992_, 2);
lean_dec(v_a_1980_);
lean_dec_ref(v_runInBase_1974_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2000_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2000_);
lean_dec_ref(v___x_2000_);
return _res;
}
}
else
{
lean_dec_ref(v___x_1997_);
lean_dec_ref_known(v___x_1992_, 2);
lean_dec(v_a_1980_);
lean_dec_ref(v_runInBase_1974_);
struct lean_results_1 _res = {v___y_1998_, v___y_1999_};
return _res;
}
}
else
{
lean_dec(v_a_1980_);
lean_dec_ref(v_runInBase_1974_);
lean_dec(v_resultName_1964_);
struct lean_results_1 _res = {v___y_1987_, v___y_1988_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1976_);
lean_dec_ref(v_runInBase_1974_);
lean_dec(v_resultName_1964_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1978_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1978_);
lean_dec_ref(v___x_1978_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlStack_mkPure___boxed(lean_object* v_base_2011_, lean_object* v_resultName_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_){
_start:
{
lean_object* v_res_2021_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_ControlStack_mkPure(v_base_2011_, v_resultName_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_, v_a_2018_, v_a_2019_);
v_res_2021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2021_, 0, _res.v0);
}
lean_dec(v_a_2019_);
lean_dec_ref(v_a_2018_);
lean_dec(v_a_2017_);
lean_dec_ref(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
lean_dec_ref(v_a_2013_);
return v_res_2021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_EffectForwarder_ofCont_spec__0(lean_object* v_info_2022_, lean_object* v_as_2023_, size_t v_i_2024_, size_t v_stop_2025_, lean_object* v_b_2026_){
_start:
{
lean_object* v___y_2028_; uint8_t v___x_2032_; 
v___x_2032_ = lean_usize_dec_eq(v_i_2024_, v_stop_2025_);
if (v___x_2032_ == 0)
{
lean_object* v_reassigns_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; uint8_t v___x_2036_; 
v_reassigns_2033_ = lean_ctor_get(v_info_2022_, 1);
v___x_2034_ = lean_array_uget_borrowed(v_as_2023_, v_i_2024_);
v___x_2035_ = l_Lean_Elab_Do_MutVar_getId(v___x_2034_);
v___x_2036_ = l_Lean_NameSet_contains(v_reassigns_2033_, v___x_2035_);
lean_dec(v___x_2035_);
if (v___x_2036_ == 0)
{
v___y_2028_ = v_b_2026_;
goto v___jp_2027_;
}
else
{
lean_object* v___x_2037_; 
lean_inc(v___x_2034_);
v___x_2037_ = lean_array_push(v_b_2026_, v___x_2034_);
v___y_2028_ = v___x_2037_;
goto v___jp_2027_;
}
}
else
{
return v_b_2026_;
}
v___jp_2027_:
{
size_t v___x_2029_; size_t v___x_2030_; 
v___x_2029_ = ((size_t)1ULL);
v___x_2030_ = lean_usize_add(v_i_2024_, v___x_2029_);
v_i_2024_ = v___x_2030_;
v_b_2026_ = v___y_2028_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_EffectForwarder_ofCont_spec__0___boxed(lean_object* v_info_2038_, lean_object* v_as_2039_, lean_object* v_i_2040_, lean_object* v_stop_2041_, lean_object* v_b_2042_){
_start:
{
size_t v_i_boxed_2043_; size_t v_stop_boxed_2044_; lean_object* v_res_2045_; 
v_i_boxed_2043_ = lean_unbox_usize(v_i_2040_);
lean_dec(v_i_2040_);
v_stop_boxed_2044_ = lean_unbox_usize(v_stop_2041_);
lean_dec(v_stop_2041_);
v_res_2045_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_EffectForwarder_ofCont_spec__0(v_info_2038_, v_as_2039_, v_i_boxed_2043_, v_stop_boxed_2044_, v_b_2042_);
lean_dec_ref(v_as_2039_);
lean_dec_ref(v_info_2038_);
return v_res_2045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_EffectForwarder_ofCont(lean_object* v_info_2048_, lean_object* v_dec_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_){
_start:
{
lean_object* v___y_2059_; lean_object* v___y_2060_; lean_object* v_continueBase_x3f_2061_; lean_object* v_controlStack_2062_; lean_object* v___y_2063_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v_monadInfo_2078_; lean_object* v_mutVars_2079_; lean_object* v___y_2081_; lean_object* v___y_2082_; uint8_t v___y_2083_; lean_object* v_breakBase_x3f_2084_; lean_object* v_controlStack_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; lean_object* v___y_2092_; lean_object* v___y_2096_; lean_object* v___y_2097_; uint8_t v___y_2098_; uint8_t v___y_2099_; lean_object* v_controlStack_2100_; lean_object* v___y_2101_; lean_object* v___y_2102_; lean_object* v___y_2103_; lean_object* v___y_2104_; lean_object* v___y_2105_; lean_object* v___y_2106_; lean_object* v___y_2107_; lean_object* v___y_2111_; lean_object* v___y_2112_; uint8_t v___y_2113_; uint8_t v___y_2114_; lean_object* v_returnBase_x3f_2115_; lean_object* v_controlStack_2116_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; lean_object* v___y_2122_; lean_object* v___y_2123_; uint8_t v___y_2129_; lean_object* v___y_2130_; uint8_t v___y_2131_; lean_object* v___y_2132_; lean_object* v___y_2145_; lean_object* v___y_2146_; uint8_t v___y_2147_; lean_object* v___y_2148_; uint8_t v___y_2149_; lean_object* v___y_2157_; lean_object* v___y_2158_; lean_object* v___y_2159_; uint8_t v___y_2160_; lean_object* v___y_2167_; lean_object* v___y_2168_; lean_object* v___y_2169_; lean_object* v___y_2176_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; uint8_t v___x_2196_; 
v_monadInfo_2078_ = lean_ctor_get(v_a_2050_, 0);
v_mutVars_2079_ = lean_ctor_get(v_a_2050_, 1);
v___x_2193_ = lean_unsigned_to_nat(0u);
v___x_2194_ = lean_array_get_size(v_mutVars_2079_);
v___x_2195_ = ((lean_object*)(l_Lean_Elab_Do_EffectForwarder_ofCont___closed__0));
v___x_2196_ = lean_nat_dec_lt(v___x_2193_, v___x_2194_);
if (v___x_2196_ == 0)
{
v___y_2176_ = v___x_2195_;
goto v___jp_2175_;
}
else
{
size_t v___x_2197_; size_t v___x_2198_; lean_object* v___x_2199_; 
v___x_2197_ = ((size_t)0ULL);
v___x_2198_ = lean_usize_of_nat(v___x_2194_);
v___x_2199_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_EffectForwarder_ofCont_spec__0(v_info_2048_, v_mutVars_2079_, v___x_2197_, v___x_2198_, v___x_2195_);
v___y_2176_ = v___x_2199_;
goto v___jp_2175_;
}
v___jp_2058_:
{
lean_object* v_stM_2070_; lean_object* v_resultType_2071_; lean_object* v___x_2072_; 
v_stM_2070_ = lean_ctor_get(v_controlStack_2062_, 2);
v_resultType_2071_ = lean_ctor_get(v_dec_2049_, 1);
lean_inc_ref(v_stM_2070_);
lean_inc(v___y_2069_);
lean_inc_ref(v___y_2068_);
lean_inc(v___y_2067_);
lean_inc_ref(v___y_2066_);
lean_inc(v___y_2065_);
lean_inc_ref(v___y_2064_);
lean_inc_ref(v___y_2063_);
lean_inc_ref(v_resultType_2071_);
v___x_2072_ = lean_apply_9(v_stM_2070_, v_resultType_2071_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, lean_box(0));
if (lean_ptr_tag(v___x_2072_) == 0)
{
lean_object* v_a_2073_; lean_object* v___x_2074_; uint8_t v_tag_2075_; 
v_a_2073_ = lean_ctor_get(v___x_2072_, 0);
lean_inc(v_a_2073_);
lean_dec_ref_known(v___x_2072_, 1);
v___x_2074_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2074_, 0, v_dec_2049_);
lean_ctor_set(v___x_2074_, 1, v___y_2059_);
lean_ctor_set(v___x_2074_, 2, v___y_2060_);
lean_ctor_set(v___x_2074_, 3, v_continueBase_x3f_2061_);
lean_ctor_set(v___x_2074_, 4, v_controlStack_2062_);
lean_ctor_set(v___x_2074_, 5, v_a_2073_);
v_tag_2075_ = 0;
struct lean_results_1 _res = {v___x_2074_, v_tag_2075_};
return _res;
}
else
{
lean_object* v_a_2076_; uint8_t v_tag_2077_; 
lean_dec_ref(v_controlStack_2062_);
lean_dec(v_continueBase_x3f_2061_);
lean_dec(v___y_2060_);
lean_dec(v___y_2059_);
lean_dec_ref(v_dec_2049_);
v_a_2076_ = lean_ctor_get(v___x_2072_, 0);
lean_inc(v_a_2076_);
lean_dec_ref_known(v___x_2072_, 1);
v_tag_2077_ = 1;
struct lean_results_1 _res = {v_a_2076_, v_tag_2077_};
return _res;
}
}
v___jp_2080_:
{
if (v___y_2083_ == 0)
{
v___y_2059_ = v___y_2081_;
v___y_2060_ = v_breakBase_x3f_2084_;
v_continueBase_x3f_2061_ = v___y_2082_;
v_controlStack_2062_ = v_controlStack_2085_;
v___y_2063_ = v___y_2086_;
v___y_2064_ = v___y_2087_;
v___y_2065_ = v___y_2088_;
v___y_2066_ = v___y_2089_;
v___y_2067_ = v___y_2090_;
v___y_2068_ = v___y_2091_;
v___y_2069_ = v___y_2092_;
goto v___jp_2058_;
}
else
{
lean_object* v___x_2093_; lean_object* v___x_2094_; 
lean_dec(v___y_2082_);
lean_inc_ref(v_controlStack_2085_);
v___x_2093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2093_, 0, v_controlStack_2085_);
lean_inc_ref(v_monadInfo_2078_);
v___x_2094_ = l_Lean_Elab_Do_ControlStack_continueT(v_monadInfo_2078_, v_controlStack_2085_);
v___y_2059_ = v___y_2081_;
v___y_2060_ = v_breakBase_x3f_2084_;
v_continueBase_x3f_2061_ = v___x_2093_;
v_controlStack_2062_ = v___x_2094_;
v___y_2063_ = v___y_2086_;
v___y_2064_ = v___y_2087_;
v___y_2065_ = v___y_2088_;
v___y_2066_ = v___y_2089_;
v___y_2067_ = v___y_2090_;
v___y_2068_ = v___y_2091_;
v___y_2069_ = v___y_2092_;
goto v___jp_2058_;
}
}
v___jp_2095_:
{
if (v___y_2099_ == 0)
{
lean_inc(v___y_2097_);
v___y_2081_ = v___y_2096_;
v___y_2082_ = v___y_2097_;
v___y_2083_ = v___y_2098_;
v_breakBase_x3f_2084_ = v___y_2097_;
v_controlStack_2085_ = v_controlStack_2100_;
v___y_2086_ = v___y_2101_;
v___y_2087_ = v___y_2102_;
v___y_2088_ = v___y_2103_;
v___y_2089_ = v___y_2104_;
v___y_2090_ = v___y_2105_;
v___y_2091_ = v___y_2106_;
v___y_2092_ = v___y_2107_;
goto v___jp_2080_;
}
else
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
lean_inc_ref(v_controlStack_2100_);
v___x_2108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2108_, 0, v_controlStack_2100_);
lean_inc_ref(v_monadInfo_2078_);
v___x_2109_ = l_Lean_Elab_Do_ControlStack_breakT(v_monadInfo_2078_, v_controlStack_2100_);
v___y_2081_ = v___y_2096_;
v___y_2082_ = v___y_2097_;
v___y_2083_ = v___y_2098_;
v_breakBase_x3f_2084_ = v___x_2108_;
v_controlStack_2085_ = v___x_2109_;
v___y_2086_ = v___y_2101_;
v___y_2087_ = v___y_2102_;
v___y_2088_ = v___y_2103_;
v___y_2089_ = v___y_2104_;
v___y_2090_ = v___y_2105_;
v___y_2091_ = v___y_2106_;
v___y_2092_ = v___y_2107_;
goto v___jp_2080_;
}
}
v___jp_2110_:
{
if (lean_obj_tag(v___y_2112_) == 1)
{
lean_object* v_val_2124_; lean_object* v_fst_2125_; lean_object* v_snd_2126_; lean_object* v___x_2127_; 
v_val_2124_ = lean_ctor_get(v___y_2112_, 0);
lean_inc(v_val_2124_);
lean_dec_ref_known(v___y_2112_, 1);
v_fst_2125_ = lean_ctor_get(v_val_2124_, 0);
lean_inc(v_fst_2125_);
v_snd_2126_ = lean_ctor_get(v_val_2124_, 1);
lean_inc(v_snd_2126_);
lean_dec(v_val_2124_);
lean_inc_ref(v_monadInfo_2078_);
v___x_2127_ = l_Lean_Elab_Do_ControlStack_stateT(v_monadInfo_2078_, v_fst_2125_, v_snd_2126_, v_controlStack_2116_);
v___y_2096_ = v_returnBase_x3f_2115_;
v___y_2097_ = v___y_2111_;
v___y_2098_ = v___y_2113_;
v___y_2099_ = v___y_2114_;
v_controlStack_2100_ = v___x_2127_;
v___y_2101_ = v___y_2117_;
v___y_2102_ = v___y_2118_;
v___y_2103_ = v___y_2119_;
v___y_2104_ = v___y_2120_;
v___y_2105_ = v___y_2121_;
v___y_2106_ = v___y_2122_;
v___y_2107_ = v___y_2123_;
goto v___jp_2095_;
}
else
{
lean_dec(v___y_2112_);
v___y_2096_ = v_returnBase_x3f_2115_;
v___y_2097_ = v___y_2111_;
v___y_2098_ = v___y_2113_;
v___y_2099_ = v___y_2114_;
v_controlStack_2100_ = v_controlStack_2116_;
v___y_2101_ = v___y_2117_;
v___y_2102_ = v___y_2118_;
v___y_2103_ = v___y_2119_;
v___y_2104_ = v___y_2120_;
v___y_2105_ = v___y_2121_;
v___y_2106_ = v___y_2122_;
v___y_2107_ = v___y_2123_;
goto v___jp_2095_;
}
}
v___jp_2128_:
{
lean_object* v___x_2133_; lean_object* v___x_2134_; 
v___x_2133_ = lean_box(0);
lean_inc_ref(v_monadInfo_2078_);
v___x_2134_ = l_Lean_Elab_Do_ControlStack_base(v_monadInfo_2078_);
if (lean_obj_tag(v___y_2130_) == 1)
{
lean_object* v_val_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2143_; 
v_val_2135_ = lean_ctor_get(v___y_2130_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___y_2130_);
if (v_isSharedCheck_2143_ == 0)
{
v___x_2137_ = v___y_2130_;
v_isShared_2138_ = v_isSharedCheck_2143_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_val_2135_);
lean_dec(v___y_2130_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2143_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
lean_object* v___x_2140_; 
lean_inc_ref(v___x_2134_);
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 0, v___x_2134_);
v___x_2140_ = v___x_2137_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v___x_2134_);
v___x_2140_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
lean_object* v___x_2141_; 
lean_inc_ref(v_monadInfo_2078_);
v___x_2141_ = l_Lean_Elab_Do_ControlStack_earlyReturnT(v_monadInfo_2078_, v_val_2135_, v___x_2134_);
v___y_2111_ = v___x_2133_;
v___y_2112_ = v___y_2132_;
v___y_2113_ = v___y_2129_;
v___y_2114_ = v___y_2131_;
v_returnBase_x3f_2115_ = v___x_2140_;
v_controlStack_2116_ = v___x_2141_;
v___y_2117_ = v_a_2050_;
v___y_2118_ = v_a_2051_;
v___y_2119_ = v_a_2052_;
v___y_2120_ = v_a_2053_;
v___y_2121_ = v_a_2054_;
v___y_2122_ = v_a_2055_;
v___y_2123_ = v_a_2056_;
goto v___jp_2110_;
}
}
}
else
{
lean_dec(v___y_2130_);
v___y_2111_ = v___x_2133_;
v___y_2112_ = v___y_2132_;
v___y_2113_ = v___y_2129_;
v___y_2114_ = v___y_2131_;
v_returnBase_x3f_2115_ = v___x_2133_;
v_controlStack_2116_ = v___x_2134_;
v___y_2117_ = v_a_2050_;
v___y_2118_ = v_a_2051_;
v___y_2119_ = v_a_2052_;
v___y_2120_ = v_a_2053_;
v___y_2121_ = v_a_2054_;
v___y_2122_ = v_a_2055_;
v___y_2123_ = v_a_2056_;
goto v___jp_2110_;
}
}
v___jp_2144_:
{
lean_object* v___x_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; 
v___x_2150_ = lean_array_get_size(v___y_2148_);
v___x_2151_ = lean_unsigned_to_nat(0u);
v___x_2152_ = lean_nat_dec_eq(v___x_2150_, v___x_2151_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2153_; lean_object* v___x_2154_; 
v___x_2153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2153_, 0, v___y_2148_);
lean_ctor_set(v___x_2153_, 1, v___y_2145_);
v___x_2154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2153_);
v___y_2129_ = v___y_2149_;
v___y_2130_ = v___y_2146_;
v___y_2131_ = v___y_2147_;
v___y_2132_ = v___x_2154_;
goto v___jp_2128_;
}
else
{
lean_object* v___x_2155_; 
lean_dec_ref(v___y_2148_);
lean_dec_ref(v___y_2145_);
v___x_2155_ = lean_box(0);
v___y_2129_ = v___y_2149_;
v___y_2130_ = v___y_2146_;
v___y_2131_ = v___y_2147_;
v___y_2132_ = v___x_2155_;
goto v___jp_2128_;
}
}
v___jp_2156_:
{
lean_object* v___y_2161_; uint8_t v___y_2162_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getContinueCont___redArg(v_a_2050_);
v___y_2161_ = _res.v0;
v___y_2162_ = _res.v1;
}
if (v___y_2162_ == 0)
{
uint8_t v_continues_2163_; 
v_continues_2163_ = lean_ctor_get_uint8(v_info_2048_, sizeof(void*)*2 + 1);
if (v_continues_2163_ == 0)
{
lean_dec(v___y_2161_);
v___y_2145_ = v___y_2157_;
v___y_2146_ = v___y_2158_;
v___y_2147_ = v___y_2160_;
v___y_2148_ = v___y_2159_;
v___y_2149_ = v_continues_2163_;
goto v___jp_2144_;
}
else
{
if (!lean_is_scalar(v___y_2161_))
{
lean_dec_ref_known(v___y_2161_, 1);
v___y_2145_ = v___y_2157_;
v___y_2146_ = v___y_2158_;
v___y_2147_ = v___y_2160_;
v___y_2148_ = v___y_2159_;
v___y_2149_ = v_continues_2163_;
goto v___jp_2144_;
}
else
{
uint8_t v___x_2164_; 
v___x_2164_ = 0;
v___y_2145_ = v___y_2157_;
v___y_2146_ = v___y_2158_;
v___y_2147_ = v___y_2160_;
v___y_2148_ = v___y_2159_;
v___y_2149_ = v___x_2164_;
goto v___jp_2144_;
}
}
}
else
{
uint8_t v_tag_2165_; 
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec_ref(v_dec_2049_);
v_tag_2165_ = 1;
struct lean_results_1 _res = {v___y_2161_, v_tag_2165_};
return _res;
}
}
v___jp_2166_:
{
lean_object* v___y_2170_; uint8_t v___y_2171_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getBreakCont___redArg(v_a_2050_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
uint8_t v_breaks_2172_; 
v_breaks_2172_ = lean_ctor_get_uint8(v_info_2048_, sizeof(void*)*2);
if (v_breaks_2172_ == 0)
{
lean_dec(v___y_2170_);
v___y_2157_ = v___y_2167_;
v___y_2158_ = v___y_2169_;
v___y_2159_ = v___y_2168_;
v___y_2160_ = v_breaks_2172_;
goto v___jp_2156_;
}
else
{
if (!lean_is_scalar(v___y_2170_))
{
lean_dec_ref_known(v___y_2170_, 1);
v___y_2157_ = v___y_2167_;
v___y_2158_ = v___y_2169_;
v___y_2159_ = v___y_2168_;
v___y_2160_ = v_breaks_2172_;
goto v___jp_2156_;
}
else
{
uint8_t v___x_2173_; 
v___x_2173_ = 0;
v___y_2157_ = v___y_2167_;
v___y_2158_ = v___y_2169_;
v___y_2159_ = v___y_2168_;
v___y_2160_ = v___x_2173_;
goto v___jp_2156_;
}
}
}
else
{
uint8_t v_tag_2174_; 
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec_ref(v_dec_2049_);
v_tag_2174_ = 1;
struct lean_results_1 _res = {v___y_2170_, v_tag_2174_};
return _res;
}
}
v___jp_2175_:
{
lean_object* v___y_2177_; uint8_t v___y_2178_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getReturnCont___redArg(v_a_2050_);
v___y_2177_ = _res.v0;
v___y_2178_ = _res.v1;
}
if (v___y_2178_ == 0)
{
lean_object* v_resultType_2179_; size_t v_sz_2180_; size_t v___x_2181_; lean_object* v___y_2182_; uint8_t v___y_2183_; 
v_resultType_2179_ = lean_ctor_get(v___y_2177_, 0);
lean_inc_ref(v_resultType_2179_);
lean_dec(v___y_2177_);
v_sz_2180_ = lean_array_size(v___y_2176_);
v___x_2181_ = ((size_t)0ULL);
lean_inc_ref(v___y_2176_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Do_Control_0__Lean_Elab_Do_ControlStack_stateT_get_u03c3_spec__0___redArg(v_sz_2180_, v___x_2181_, v___y_2176_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_);
v___y_2182_ = _res.v0;
v___y_2183_ = _res.v1;
}
if (v___y_2183_ == 0)
{
lean_object* v_u_2184_; lean_object* v___y_2185_; uint8_t v___y_2186_; 
v_u_2184_ = lean_ctor_get(v_monadInfo_2078_, 1);
lean_inc(v_u_2184_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProdN(v___y_2182_, v_u_2184_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_);
v___y_2185_ = _res.v0;
v___y_2186_ = _res.v1;
}
if (v___y_2186_ == 0)
{
uint8_t v_returnsEarly_2187_; 
v_returnsEarly_2187_ = lean_ctor_get_uint8(v_info_2048_, sizeof(void*)*2 + 2);
if (v_returnsEarly_2187_ == 0)
{
lean_object* v___x_2188_; 
lean_dec_ref(v_resultType_2179_);
v___x_2188_ = lean_box(0);
v___y_2167_ = v___y_2185_;
v___y_2168_ = v___y_2176_;
v___y_2169_ = v___x_2188_;
goto v___jp_2166_;
}
else
{
lean_object* v___x_2189_; 
v___x_2189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2189_, 0, v_resultType_2179_);
v___y_2167_ = v___y_2185_;
v___y_2168_ = v___y_2176_;
v___y_2169_ = v___x_2189_;
goto v___jp_2166_;
}
}
else
{
uint8_t v_tag_2190_; 
lean_dec_ref(v_resultType_2179_);
lean_dec_ref(v___y_2176_);
lean_dec_ref(v_dec_2049_);
v_tag_2190_ = 1;
struct lean_results_1 _res = {v___y_2185_, v_tag_2190_};
return _res;
}
}
else
{
uint8_t v_tag_2191_; 
lean_dec_ref(v_resultType_2179_);
lean_dec_ref(v___y_2176_);
lean_dec_ref(v_dec_2049_);
v_tag_2191_ = 1;
struct lean_results_1 _res = {v___y_2182_, v_tag_2191_};
return _res;
}
}
else
{
uint8_t v_tag_2192_; 
lean_dec_ref(v___y_2176_);
lean_dec_ref(v_dec_2049_);
v_tag_2192_ = 1;
struct lean_results_1 _res = {v___y_2177_, v_tag_2192_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_EffectForwarder_ofCont___boxed(lean_object* v_info_2200_, lean_object* v_dec_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_){
_start:
{
lean_object* v_res_2210_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_EffectForwarder_ofCont(v_info_2200_, v_dec_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_);
v_res_2210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2210_, 0, _res.v0);
}
lean_dec(v_a_2208_);
lean_dec_ref(v_a_2207_);
lean_dec(v_a_2206_);
lean_dec_ref(v_a_2205_);
lean_dec(v_a_2204_);
lean_dec_ref(v_a_2203_);
lean_dec_ref(v_a_2202_);
lean_dec_ref(v_info_2200_);
return v_res_2210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_EffectForwarder_lift(lean_object* v_l_2211_, lean_object* v_elabElem_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_){
_start:
{
lean_object* v___y_2221_; uint8_t v___y_2222_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getBreakCont___redArg(v_a_2213_);
v___y_2221_ = _res.v0;
v___y_2222_ = _res.v1;
}
if (v___y_2222_ == 0)
{
lean_object* v___y_2223_; uint8_t v___y_2224_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getContinueCont___redArg(v_a_2213_);
v___y_2223_ = _res.v0;
v___y_2224_ = _res.v1;
}
if (v___y_2224_ == 0)
{
lean_object* v___y_2225_; uint8_t v___y_2226_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getReturnCont___redArg(v_a_2213_);
v___y_2225_ = _res.v0;
v___y_2226_ = _res.v1;
}
if (v___y_2226_ == 0)
{
lean_object* v___y_2228_; lean_object* v___y_2229_; lean_object* v___y_2230_; lean_object* v___y_2257_; lean_object* v___y_2258_; lean_object* v___y_2272_; 
if (lean_obj_tag(v___y_2221_) == 1)
{
lean_object* v_breakBase_x3f_2283_; 
v_breakBase_x3f_2283_ = lean_ctor_get(v_l_2211_, 2);
lean_inc(v_breakBase_x3f_2283_);
if (lean_obj_tag(v_breakBase_x3f_2283_) == 1)
{
lean_object* v_continueBase_x3f_2284_; lean_object* v_val_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2298_; 
lean_dec_ref_known(v___y_2221_, 1);
v_continueBase_x3f_2284_ = lean_ctor_get(v_l_2211_, 3);
v_val_2285_ = lean_ctor_get(v_breakBase_x3f_2283_, 0);
v_isSharedCheck_2298_ = !lean_is_exclusive(v_breakBase_x3f_2283_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2287_ = v_breakBase_x3f_2283_;
v_isShared_2288_ = v_isSharedCheck_2298_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_val_2285_);
lean_dec(v_breakBase_x3f_2283_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2298_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
uint8_t v___y_2290_; 
if (!lean_is_scalar(v_continueBase_x3f_2284_))
{
uint8_t v___x_2297_; 
v___x_2297_ = 1;
v___y_2290_ = v___x_2297_;
goto v___jp_2289_;
}
else
{
uint8_t v___x_2296_; 
v___x_2296_ = 0;
v___y_2290_ = v___x_2296_;
goto v___jp_2289_;
}
v___jp_2289_:
{
lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2294_; 
v___x_2291_ = lean_box(v___y_2290_);
v___x_2292_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_mkBreak___boxed), 10, 2);
lean_closure_set(v___x_2292_, 0, v_val_2285_);
lean_closure_set(v___x_2292_, 1, v___x_2291_);
if (v_isShared_2288_ == 0)
{
lean_ctor_set(v___x_2287_, 0, v___x_2292_);
v___x_2294_ = v___x_2287_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v___x_2292_);
v___x_2294_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
v___y_2272_ = v___x_2294_;
goto v___jp_2271_;
}
}
}
}
else
{
lean_dec(v_breakBase_x3f_2283_);
v___y_2272_ = v___y_2221_;
goto v___jp_2271_;
}
}
else
{
v___y_2272_ = v___y_2221_;
goto v___jp_2271_;
}
v___jp_2227_:
{
lean_object* v_origCont_2231_; lean_object* v_liftedStack_2232_; lean_object* v_liftedDoBlockResultType_2233_; lean_object* v_resultName_2234_; lean_object* v_resultType_2235_; lean_object* v___x_2237_; uint8_t v_isShared_2238_; uint8_t v_isSharedCheck_2254_; 
v_origCont_2231_ = lean_ctor_get(v_l_2211_, 0);
lean_inc_ref(v_origCont_2231_);
v_liftedStack_2232_ = lean_ctor_get(v_l_2211_, 4);
lean_inc_ref(v_liftedStack_2232_);
v_liftedDoBlockResultType_2233_ = lean_ctor_get(v_l_2211_, 5);
lean_inc_ref(v_liftedDoBlockResultType_2233_);
lean_dec_ref(v_l_2211_);
v_resultName_2234_ = lean_ctor_get(v_origCont_2231_, 0);
v_resultType_2235_ = lean_ctor_get(v_origCont_2231_, 1);
v_isSharedCheck_2254_ = !lean_is_exclusive(v_origCont_2231_);
if (v_isSharedCheck_2254_ == 0)
{
lean_object* v_unused_2255_; 
v_unused_2255_ = lean_ctor_get(v_origCont_2231_, 2);
lean_dec(v_unused_2255_);
v___x_2237_ = v_origCont_2231_;
v_isShared_2238_ = v_isSharedCheck_2254_;
goto v_resetjp_2236_;
}
else
{
lean_inc(v_resultType_2235_);
lean_inc(v_resultName_2234_);
lean_dec(v_origCont_2231_);
v___x_2237_ = lean_box(0);
v_isShared_2238_ = v_isSharedCheck_2254_;
goto v_resetjp_2236_;
}
v_resetjp_2236_:
{
lean_object* v_monadInfo_2239_; lean_object* v_mutVars_2240_; lean_object* v_mutVarDefs_2241_; uint8_t v_deadCode_2242_; lean_object* v_ops_2243_; lean_object* v_controlInfoCache_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; uint8_t v___x_2248_; lean_object* v___x_2250_; 
v_monadInfo_2239_ = lean_ctor_get(v_a_2213_, 0);
v_mutVars_2240_ = lean_ctor_get(v_a_2213_, 1);
v_mutVarDefs_2241_ = lean_ctor_get(v_a_2213_, 2);
v_deadCode_2242_ = lean_ctor_get_uint8(v_a_2213_, sizeof(void*)*7);
v_ops_2243_ = lean_ctor_get(v_a_2213_, 5);
v_controlInfoCache_2244_ = lean_ctor_get(v_a_2213_, 6);
lean_inc(v_resultName_2234_);
v___x_2245_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_mkPure___boxed), 10, 2);
lean_closure_set(v___x_2245_, 0, v_liftedStack_2232_);
lean_closure_set(v___x_2245_, 1, v_resultName_2234_);
v___x_2246_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2246_, 0, v___y_2230_);
lean_ctor_set(v___x_2246_, 1, v___y_2228_);
lean_ctor_set(v___x_2246_, 2, v___y_2229_);
v___x_2247_ = l_Lean_Elab_Do_ContInfo_toContInfoRefImpl(v___x_2246_);
lean_dec_ref_known(v___x_2246_, 3);
v___x_2248_ = 1;
if (v_isShared_2238_ == 0)
{
lean_ctor_set(v___x_2237_, 2, v___x_2245_);
v___x_2250_ = v___x_2237_;
goto v_reusejp_2249_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_resultName_2234_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v_resultType_2235_);
lean_ctor_set(v_reuseFailAlloc_2253_, 2, v___x_2245_);
v___x_2250_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2249_;
}
v_reusejp_2249_:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; 
lean_ctor_set_uint8(v___x_2250_, sizeof(void*)*3, v___x_2248_);
lean_inc(v_controlInfoCache_2244_);
lean_inc(v_ops_2243_);
lean_inc_ref(v_mutVarDefs_2241_);
lean_inc_ref(v_mutVars_2240_);
lean_inc_ref(v_monadInfo_2239_);
v___x_2251_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_2251_, 0, v_monadInfo_2239_);
lean_ctor_set(v___x_2251_, 1, v_mutVars_2240_);
lean_ctor_set(v___x_2251_, 2, v_mutVarDefs_2241_);
lean_ctor_set(v___x_2251_, 3, v_liftedDoBlockResultType_2233_);
lean_ctor_set(v___x_2251_, 4, v___x_2247_);
lean_ctor_set(v___x_2251_, 5, v_ops_2243_);
lean_ctor_set(v___x_2251_, 6, v_controlInfoCache_2244_);
lean_ctor_set_uint8(v___x_2251_, sizeof(void*)*7, v_deadCode_2242_);
lean_inc(v_a_2219_);
lean_inc_ref(v_a_2218_);
lean_inc(v_a_2217_);
lean_inc_ref(v_a_2216_);
lean_inc(v_a_2215_);
lean_inc_ref(v_a_2214_);
v___x_2252_ = lean_apply_9(v_elabElem_2212_, v___x_2250_, v___x_2251_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2252_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2252_);
lean_dec_ref(v___x_2252_);
return _res;
}
}
}
v___jp_2256_:
{
lean_object* v_returnBase_x3f_2259_; 
v_returnBase_x3f_2259_ = lean_ctor_get(v_l_2211_, 1);
if (lean_obj_tag(v_returnBase_x3f_2259_) == 1)
{
lean_object* v_val_2260_; lean_object* v_resultType_2261_; lean_object* v___x_2263_; uint8_t v_isShared_2264_; uint8_t v_isSharedCheck_2269_; 
v_val_2260_ = lean_ctor_get(v_returnBase_x3f_2259_, 0);
v_resultType_2261_ = lean_ctor_get(v___y_2225_, 0);
v_isSharedCheck_2269_ = !lean_is_exclusive(v___y_2225_);
if (v_isSharedCheck_2269_ == 0)
{
lean_object* v_unused_2270_; 
v_unused_2270_ = lean_ctor_get(v___y_2225_, 1);
lean_dec(v_unused_2270_);
v___x_2263_ = v___y_2225_;
v_isShared_2264_ = v_isSharedCheck_2269_;
goto v_resetjp_2262_;
}
else
{
lean_inc(v_resultType_2261_);
lean_dec(v___y_2225_);
v___x_2263_ = lean_box(0);
v_isShared_2264_ = v_isSharedCheck_2269_;
goto v_resetjp_2262_;
}
v_resetjp_2262_:
{
lean_object* v___x_2265_; lean_object* v___x_2267_; 
lean_inc(v_val_2260_);
v___x_2265_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_mkReturn___boxed), 10, 1);
lean_closure_set(v___x_2265_, 0, v_val_2260_);
if (v_isShared_2264_ == 0)
{
lean_ctor_set(v___x_2263_, 1, v___x_2265_);
v___x_2267_ = v___x_2263_;
goto v_reusejp_2266_;
}
else
{
lean_object* v_reuseFailAlloc_2268_; 
v_reuseFailAlloc_2268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2268_, 0, v_resultType_2261_);
lean_ctor_set(v_reuseFailAlloc_2268_, 1, v___x_2265_);
v___x_2267_ = v_reuseFailAlloc_2268_;
goto v_reusejp_2266_;
}
v_reusejp_2266_:
{
v___y_2228_ = v___y_2257_;
v___y_2229_ = v___y_2258_;
v___y_2230_ = v___x_2267_;
goto v___jp_2227_;
}
}
}
else
{
v___y_2228_ = v___y_2257_;
v___y_2229_ = v___y_2258_;
v___y_2230_ = v___y_2225_;
goto v___jp_2227_;
}
}
v___jp_2271_:
{
if (lean_obj_tag(v___y_2223_) == 1)
{
lean_object* v_continueBase_x3f_2273_; 
v_continueBase_x3f_2273_ = lean_ctor_get(v_l_2211_, 3);
lean_inc(v_continueBase_x3f_2273_);
if (lean_obj_tag(v_continueBase_x3f_2273_) == 1)
{
lean_object* v_val_2274_; lean_object* v___x_2276_; uint8_t v_isShared_2277_; uint8_t v_isSharedCheck_2282_; 
lean_dec_ref_known(v___y_2223_, 1);
v_val_2274_ = lean_ctor_get(v_continueBase_x3f_2273_, 0);
v_isSharedCheck_2282_ = !lean_is_exclusive(v_continueBase_x3f_2273_);
if (v_isSharedCheck_2282_ == 0)
{
v___x_2276_ = v_continueBase_x3f_2273_;
v_isShared_2277_ = v_isSharedCheck_2282_;
goto v_resetjp_2275_;
}
else
{
lean_inc(v_val_2274_);
lean_dec(v_continueBase_x3f_2273_);
v___x_2276_ = lean_box(0);
v_isShared_2277_ = v_isSharedCheck_2282_;
goto v_resetjp_2275_;
}
v_resetjp_2275_:
{
lean_object* v___x_2278_; lean_object* v___x_2280_; 
v___x_2278_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_ControlStack_mkContinue___boxed), 9, 1);
lean_closure_set(v___x_2278_, 0, v_val_2274_);
if (v_isShared_2277_ == 0)
{
lean_ctor_set(v___x_2276_, 0, v___x_2278_);
v___x_2280_ = v___x_2276_;
goto v_reusejp_2279_;
}
else
{
lean_object* v_reuseFailAlloc_2281_; 
v_reuseFailAlloc_2281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2281_, 0, v___x_2278_);
v___x_2280_ = v_reuseFailAlloc_2281_;
goto v_reusejp_2279_;
}
v_reusejp_2279_:
{
v___y_2257_ = v___y_2272_;
v___y_2258_ = v___x_2280_;
goto v___jp_2256_;
}
}
}
else
{
lean_dec(v_continueBase_x3f_2273_);
v___y_2257_ = v___y_2272_;
v___y_2258_ = v___y_2223_;
goto v___jp_2256_;
}
}
else
{
v___y_2257_ = v___y_2272_;
v___y_2258_ = v___y_2223_;
goto v___jp_2256_;
}
}
}
else
{
uint8_t v_tag_2299_; 
lean_dec(v___y_2223_);
lean_dec(v___y_2221_);
lean_dec_ref(v_elabElem_2212_);
lean_dec_ref(v_l_2211_);
v_tag_2299_ = 1;
struct lean_results_1 _res = {v___y_2225_, v_tag_2299_};
return _res;
}
}
else
{
uint8_t v_tag_2300_; 
lean_dec(v___y_2221_);
lean_dec_ref(v_elabElem_2212_);
lean_dec_ref(v_l_2211_);
v_tag_2300_ = 1;
struct lean_results_1 _res = {v___y_2223_, v_tag_2300_};
return _res;
}
}
else
{
uint8_t v_tag_2301_; 
lean_dec_ref(v_elabElem_2212_);
lean_dec_ref(v_l_2211_);
v_tag_2301_ = 1;
struct lean_results_1 _res = {v___y_2221_, v_tag_2301_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_EffectForwarder_lift___boxed(lean_object* v_l_2302_, lean_object* v_elabElem_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_){
_start:
{
lean_object* v_res_2312_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_EffectForwarder_lift(v_l_2302_, v_elabElem_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_);
v_res_2312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2312_, 0, _res.v0);
}
lean_dec(v_a_2310_);
lean_dec_ref(v_a_2309_);
lean_dec(v_a_2308_);
lean_dec_ref(v_a_2307_);
lean_dec(v_a_2306_);
lean_dec_ref(v_a_2305_);
lean_dec_ref(v_a_2304_);
return v_res_2312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_EffectForwarder_restoreCont(lean_object* v_l_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v_liftedStack_2322_; lean_object* v_origCont_2323_; lean_object* v_restoreCont_2324_; lean_object* v___x_2325_; 
v_liftedStack_2322_ = lean_ctor_get(v_l_2313_, 4);
lean_inc_ref(v_liftedStack_2322_);
v_origCont_2323_ = lean_ctor_get(v_l_2313_, 0);
lean_inc_ref(v_origCont_2323_);
lean_dec_ref(v_l_2313_);
v_restoreCont_2324_ = lean_ctor_get(v_liftedStack_2322_, 4);
lean_inc_ref(v_restoreCont_2324_);
lean_dec_ref(v_liftedStack_2322_);
lean_inc(v_a_2320_);
lean_inc_ref(v_a_2319_);
lean_inc(v_a_2318_);
lean_inc_ref(v_a_2317_);
lean_inc(v_a_2316_);
lean_inc_ref(v_a_2315_);
lean_inc_ref(v_a_2314_);
v___x_2325_ = lean_apply_9(v_restoreCont_2324_, v_origCont_2323_, v_a_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2325_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2325_);
lean_dec_ref(v___x_2325_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_EffectForwarder_restoreCont___boxed(lean_object* v_l_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v_res_2335_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_EffectForwarder_restoreCont(v_l_2326_, v_a_2327_, v_a_2328_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_);
v_res_2335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2335_, 0, _res.v0);
}
lean_dec(v_a_2333_);
lean_dec_ref(v_a_2332_);
lean_dec(v_a_2331_);
lean_dec_ref(v_a_2330_);
lean_dec(v_a_2329_);
lean_dec_ref(v_a_2328_);
lean_dec_ref(v_a_2327_);
return v_res_2335_;
}
}
lean_object* runtime_initialize_Lean_Meta_ProdN(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Do_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Do_Control(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_ProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Do_Control(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_ProdN(uint8_t builtin);
lean_object* initialize_Lean_Elab_Do_Basic(uint8_t builtin);
lean_object* initialize_Init_Control_Do(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Do_Control(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_ProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Do_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Do_Control(builtin);
}
#ifdef __cplusplus
}
#endif
