// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Beta
// Imports: public import Lean.Meta.Tactic.Grind.Types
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getMaxGeneration___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getRoot_x3f(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getRootENode_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Grind_getEqcLambdas___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_getEqcLambdas___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_getEqcLambdas___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_getEqcLambdas___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Meta.Tactic.Grind.Types"};
static const lean_object* l_Lean_Meta_Grind_getEqcLambdas___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_getEqcLambdas___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_getEqcLambdas___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.Grind.foldEqc"};
static const lean_object* l_Lean_Meta_Grind_getEqcLambdas___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_getEqcLambdas___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_getEqcLambdas___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_Grind_getEqcLambdas___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_getEqcLambdas___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_getEqcLambdas___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_getEqcLambdas___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getEqcLambdas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getEqcLambdas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getFnRoots(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getFnRoots___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "beta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(12, 31, 7, 123, 15, 248, 150, 29)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__6;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ", using "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__8;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBetaEqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBetaEqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBetaForNewApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBetaForNewApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_instMonadEIO___redArg();
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1(lean_object* v_msg_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v_toApplicative_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_87_; 
v___x_18_ = lean_obj_once(&l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__0, &l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__0);
v___x_19_ = l_StateRefT_x27_instMonad___redArg(v___x_18_);
v_toApplicative_20_ = lean_ctor_get(v___x_19_, 0);
v_isSharedCheck_87_ = !lean_is_exclusive(v___x_19_);
if (v_isSharedCheck_87_ == 0)
{
lean_object* v_unused_88_; 
v_unused_88_ = lean_ctor_get(v___x_19_, 1);
lean_dec(v_unused_88_);
v___x_22_ = v___x_19_;
v_isShared_23_ = v_isSharedCheck_87_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_toApplicative_20_);
lean_dec(v___x_19_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_87_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v_toFunctor_24_; lean_object* v_toSeq_25_; lean_object* v_toSeqLeft_26_; lean_object* v_toSeqRight_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_85_; 
v_toFunctor_24_ = lean_ctor_get(v_toApplicative_20_, 0);
v_toSeq_25_ = lean_ctor_get(v_toApplicative_20_, 2);
v_toSeqLeft_26_ = lean_ctor_get(v_toApplicative_20_, 3);
v_toSeqRight_27_ = lean_ctor_get(v_toApplicative_20_, 4);
v_isSharedCheck_85_ = !lean_is_exclusive(v_toApplicative_20_);
if (v_isSharedCheck_85_ == 0)
{
lean_object* v_unused_86_; 
v_unused_86_ = lean_ctor_get(v_toApplicative_20_, 1);
lean_dec(v_unused_86_);
v___x_29_ = v_toApplicative_20_;
v_isShared_30_ = v_isSharedCheck_85_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_toSeqRight_27_);
lean_inc(v_toSeqLeft_26_);
lean_inc(v_toSeq_25_);
lean_inc(v_toFunctor_24_);
lean_dec(v_toApplicative_20_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_85_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v___f_31_; lean_object* v___f_32_; lean_object* v___f_33_; lean_object* v___f_34_; lean_object* v___x_35_; lean_object* v___f_36_; lean_object* v___f_37_; lean_object* v___f_38_; lean_object* v___x_40_; 
v___f_31_ = ((lean_object*)(l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__1));
v___f_32_ = ((lean_object*)(l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__2));
lean_inc_ref(v_toFunctor_24_);
v___f_33_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_33_, 0, v_toFunctor_24_);
v___f_34_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_34_, 0, v_toFunctor_24_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v___f_33_);
lean_ctor_set(v___x_35_, 1, v___f_34_);
v___f_36_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_36_, 0, v_toSeqRight_27_);
v___f_37_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_37_, 0, v_toSeqLeft_26_);
v___f_38_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_38_, 0, v_toSeq_25_);
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 4, v___f_36_);
lean_ctor_set(v___x_29_, 3, v___f_37_);
lean_ctor_set(v___x_29_, 2, v___f_38_);
lean_ctor_set(v___x_29_, 1, v___f_31_);
lean_ctor_set(v___x_29_, 0, v___x_35_);
v___x_40_ = v___x_29_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v___x_35_);
lean_ctor_set(v_reuseFailAlloc_84_, 1, v___f_31_);
lean_ctor_set(v_reuseFailAlloc_84_, 2, v___f_38_);
lean_ctor_set(v_reuseFailAlloc_84_, 3, v___f_37_);
lean_ctor_set(v_reuseFailAlloc_84_, 4, v___f_36_);
v___x_40_ = v_reuseFailAlloc_84_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
lean_object* v___x_42_; 
if (v_isShared_23_ == 0)
{
lean_ctor_set(v___x_22_, 1, v___f_32_);
lean_ctor_set(v___x_22_, 0, v___x_40_);
v___x_42_ = v___x_22_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_40_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v___f_32_);
v___x_42_ = v_reuseFailAlloc_83_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
lean_object* v___x_43_; lean_object* v_toApplicative_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_81_; 
v___x_43_ = l_StateRefT_x27_instMonad___redArg(v___x_42_);
v_toApplicative_44_ = lean_ctor_get(v___x_43_, 0);
v_isSharedCheck_81_ = !lean_is_exclusive(v___x_43_);
if (v_isSharedCheck_81_ == 0)
{
lean_object* v_unused_82_; 
v_unused_82_ = lean_ctor_get(v___x_43_, 1);
lean_dec(v_unused_82_);
v___x_46_ = v___x_43_;
v_isShared_47_ = v_isSharedCheck_81_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_toApplicative_44_);
lean_dec(v___x_43_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_81_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v_toFunctor_48_; lean_object* v_toSeq_49_; lean_object* v_toSeqLeft_50_; lean_object* v_toSeqRight_51_; lean_object* v___x_53_; uint8_t v_isShared_54_; uint8_t v_isSharedCheck_79_; 
v_toFunctor_48_ = lean_ctor_get(v_toApplicative_44_, 0);
v_toSeq_49_ = lean_ctor_get(v_toApplicative_44_, 2);
v_toSeqLeft_50_ = lean_ctor_get(v_toApplicative_44_, 3);
v_toSeqRight_51_ = lean_ctor_get(v_toApplicative_44_, 4);
v_isSharedCheck_79_ = !lean_is_exclusive(v_toApplicative_44_);
if (v_isSharedCheck_79_ == 0)
{
lean_object* v_unused_80_; 
v_unused_80_ = lean_ctor_get(v_toApplicative_44_, 1);
lean_dec(v_unused_80_);
v___x_53_ = v_toApplicative_44_;
v_isShared_54_ = v_isSharedCheck_79_;
goto v_resetjp_52_;
}
else
{
lean_inc(v_toSeqRight_51_);
lean_inc(v_toSeqLeft_50_);
lean_inc(v_toSeq_49_);
lean_inc(v_toFunctor_48_);
lean_dec(v_toApplicative_44_);
v___x_53_ = lean_box(0);
v_isShared_54_ = v_isSharedCheck_79_;
goto v_resetjp_52_;
}
v_resetjp_52_:
{
lean_object* v___f_55_; lean_object* v___f_56_; lean_object* v___f_57_; lean_object* v___f_58_; lean_object* v___x_59_; lean_object* v___f_60_; lean_object* v___f_61_; lean_object* v___f_62_; lean_object* v___x_64_; 
v___f_55_ = ((lean_object*)(l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__3));
v___f_56_ = ((lean_object*)(l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___closed__4));
lean_inc_ref(v_toFunctor_48_);
v___f_57_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_57_, 0, v_toFunctor_48_);
v___f_58_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_58_, 0, v_toFunctor_48_);
v___x_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_59_, 0, v___f_57_);
lean_ctor_set(v___x_59_, 1, v___f_58_);
v___f_60_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_60_, 0, v_toSeqRight_51_);
v___f_61_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_61_, 0, v_toSeqLeft_50_);
v___f_62_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_62_, 0, v_toSeq_49_);
if (v_isShared_54_ == 0)
{
lean_ctor_set(v___x_53_, 4, v___f_60_);
lean_ctor_set(v___x_53_, 3, v___f_61_);
lean_ctor_set(v___x_53_, 2, v___f_62_);
lean_ctor_set(v___x_53_, 1, v___f_55_);
lean_ctor_set(v___x_53_, 0, v___x_59_);
v___x_64_ = v___x_53_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_59_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v___f_55_);
lean_ctor_set(v_reuseFailAlloc_78_, 2, v___f_62_);
lean_ctor_set(v_reuseFailAlloc_78_, 3, v___f_61_);
lean_ctor_set(v_reuseFailAlloc_78_, 4, v___f_60_);
v___x_64_ = v_reuseFailAlloc_78_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
lean_object* v___x_66_; 
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___f_56_);
lean_ctor_set(v___x_46_, 0, v___x_64_);
v___x_66_ = v___x_46_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v___x_64_);
lean_ctor_set(v_reuseFailAlloc_77_, 1, v___f_56_);
v___x_66_ = v_reuseFailAlloc_77_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_1061__overap_75_; lean_object* v___x_76_; 
v___x_67_ = l_StateRefT_x27_instMonad___redArg(v___x_66_);
v___x_68_ = l_ReaderT_instMonad___redArg(v___x_67_);
v___x_69_ = l_StateRefT_x27_instMonad___redArg(v___x_68_);
v___x_70_ = l_ReaderT_instMonad___redArg(v___x_69_);
v___x_71_ = l_ReaderT_instMonad___redArg(v___x_70_);
v___x_72_ = l_StateRefT_x27_instMonad___redArg(v___x_71_);
v___x_73_ = lean_box(0);
v___x_74_ = l_instInhabitedOfMonad___redArg(v___x_72_, v___x_73_);
v___x_1061__overap_75_ = lean_panic_fn_borrowed(v___x_74_, v_msg_6_);
lean_dec(v___x_74_);
lean_inc(v___y_16_);
lean_inc_ref(v___y_15_);
lean_inc(v___y_14_);
lean_inc_ref(v___y_13_);
lean_inc(v___y_12_);
lean_inc_ref(v___y_11_);
lean_inc(v___y_10_);
lean_inc_ref(v___y_9_);
lean_inc(v___y_8_);
lean_inc(v___y_7_);
v___x_76_ = lean_apply_11(v___x_1061__overap_75_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_76_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_76_);
lean_dec_ref(v___x_76_);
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
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1___boxed(lean_object* v_msg_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1(v_msg_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
lean_dec(v___y_91_);
lean_dec(v___y_90_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___redArg(lean_object* v___x_102_, lean_object* v_a_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v_snd_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_150_; 
v_snd_110_ = lean_ctor_get(v_a_103_, 1);
v_isSharedCheck_150_ = !lean_is_exclusive(v_a_103_);
if (v_isSharedCheck_150_ == 0)
{
lean_object* v_unused_151_; 
v_unused_151_ = lean_ctor_get(v_a_103_, 0);
lean_dec(v_unused_151_);
v___x_112_ = v_a_103_;
v_isShared_113_ = v_isSharedCheck_150_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_snd_110_);
lean_dec(v_a_103_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_150_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v_fst_114_; lean_object* v_snd_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_149_; 
v_fst_114_ = lean_ctor_get(v_snd_110_, 0);
v_snd_115_ = lean_ctor_get(v_snd_110_, 1);
v_isSharedCheck_149_ = !lean_is_exclusive(v_snd_110_);
if (v_isSharedCheck_149_ == 0)
{
v___x_117_ = v_snd_110_;
v_isShared_118_ = v_isSharedCheck_149_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_snd_115_);
lean_inc(v_fst_114_);
lean_dec(v_snd_110_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_149_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___y_121_; uint8_t v___y_122_; 
v___x_119_ = lean_box(0);
v___x_120_ = lean_st_ref_get(v___y_104_);
lean_inc(v_fst_114_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_120_, v_fst_114_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
lean_dec(v___x_120_);
if (v___y_122_ == 0)
{
lean_object* v_self_123_; lean_object* v_next_124_; lean_object* v_a_126_; uint8_t v___x_146_; 
v_self_123_ = lean_ctor_get(v___y_121_, 0);
lean_inc_ref(v_self_123_);
v_next_124_ = lean_ctor_get(v___y_121_, 1);
lean_inc_ref(v_next_124_);
lean_dec(v___y_121_);
v___x_146_ = l_Lean_Expr_isLambda(v_self_123_);
if (v___x_146_ == 0)
{
lean_dec_ref(v_self_123_);
v_a_126_ = v_snd_115_;
goto v___jp_125_;
}
else
{
lean_object* v___x_147_; 
v___x_147_ = lean_array_push(v_snd_115_, v_self_123_);
v_a_126_ = v___x_147_;
goto v___jp_125_;
}
v___jp_125_:
{
size_t v___x_127_; size_t v___x_128_; uint8_t v___x_129_; 
v___x_127_ = lean_ptr_addr(v_next_124_);
v___x_128_ = lean_ptr_addr(v___x_102_);
v___x_129_ = lean_usize_dec_eq(v___x_127_, v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_131_; 
lean_dec(v_fst_114_);
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v_a_126_);
lean_ctor_set(v___x_117_, 0, v_next_124_);
v___x_131_ = v___x_117_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v_next_124_);
lean_ctor_set(v_reuseFailAlloc_137_, 1, v_a_126_);
v___x_131_ = v_reuseFailAlloc_137_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_133_; 
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 1, v___x_131_);
lean_ctor_set(v___x_112_, 0, v___x_119_);
v___x_133_ = v___x_112_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_136_, 1, v___x_131_);
v___x_133_ = v_reuseFailAlloc_136_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
v_a_103_ = v___x_133_;
goto _start;
}
}
}
else
{
lean_object* v___x_138_; lean_object* v___x_140_; 
lean_dec_ref(v_next_124_);
lean_inc_ref(v_a_126_);
v___x_138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_138_, 0, v_a_126_);
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v_a_126_);
v___x_140_ = v___x_117_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_fst_114_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_a_126_);
v___x_140_ = v_reuseFailAlloc_145_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_142_; 
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 1, v___x_140_);
lean_ctor_set(v___x_112_, 0, v___x_138_);
v___x_142_ = v___x_112_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v___x_138_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v___x_140_);
v___x_142_ = v_reuseFailAlloc_144_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
uint8_t v_tag_143_; 
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_148_; 
lean_del_object(v___x_117_);
lean_dec(v_snd_115_);
lean_dec(v_fst_114_);
lean_del_object(v___x_112_);
v_tag_148_ = 1;
struct lean_results_1 _res = {v___y_121_, v_tag_148_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___redArg___boxed(lean_object* v___x_152_, lean_object* v_a_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___redArg(v___x_152_, v_a_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___x_152_);
return v_res_160_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_getEqcLambdas___closed__4(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_166_ = ((lean_object*)(l_Lean_Meta_Grind_getEqcLambdas___closed__3));
v___x_167_ = lean_unsigned_to_nat(2u);
v___x_168_ = lean_unsigned_to_nat(2220u);
v___x_169_ = ((lean_object*)(l_Lean_Meta_Grind_getEqcLambdas___closed__2));
v___x_170_ = ((lean_object*)(l_Lean_Meta_Grind_getEqcLambdas___closed__1));
v___x_171_ = l_mkPanicMessageWithDecl(v___x_170_, v___x_169_, v___x_168_, v___x_167_, v___x_166_);
return v___x_171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getEqcLambdas(lean_object* v_root_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_){
_start:
{
uint8_t v_hasLambdas_184_; 
v_hasLambdas_184_ = lean_ctor_get_uint8(v_root_172_, sizeof(void*)*12 + 3);
if (v_hasLambdas_184_ == 0)
{
lean_object* v___x_185_; uint8_t v_tag_186_; 
v___x_185_ = ((lean_object*)(l_Lean_Meta_Grind_getEqcLambdas___closed__0));
v_tag_186_ = 0;
struct lean_results_1 _res = {v___x_185_, v_tag_186_};
return _res;
}
else
{
lean_object* v_self_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___y_192_; uint8_t v___y_193_; 
v_self_187_ = lean_ctor_get(v_root_172_, 0);
v___x_188_ = ((lean_object*)(l_Lean_Meta_Grind_getEqcLambdas___closed__0));
v___x_189_ = lean_box(0);
lean_inc_ref(v_self_187_);
v___x_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_190_, 0, v_self_187_);
lean_ctor_set(v___x_190_, 1, v___x_188_);
v___x_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_189_);
lean_ctor_set(v___x_191_, 1, v___x_190_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___redArg(v_self_187_, v___x_191_, v_a_173_, v_a_179_, v_a_180_, v_a_181_, v_a_182_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
if (v___y_193_ == 0)
{
lean_object* v_fst_194_; 
v_fst_194_ = lean_ctor_get(v___y_192_, 0);
if (!lean_is_scalar(v_fst_194_))
{
lean_object* v_val_202_; uint8_t v_tag_203_; 
lean_inc_ref(v_fst_194_);
lean_dec(v___y_192_);
v_val_202_ = lean_ctor_get(v_fst_194_, 0);
lean_inc(v_val_202_);
lean_dec_ref_known(v_fst_194_, 1);
v_tag_203_ = 0;
struct lean_results_1 _res = {v_val_202_, v_tag_203_};
return _res;
}
else
{
lean_object* v_snd_195_; lean_object* v_snd_196_; lean_object* v___x_197_; lean_object* v___y_198_; uint8_t v___y_199_; 
v_snd_195_ = lean_ctor_get(v___y_192_, 1);
lean_inc(v_snd_195_);
lean_dec(v___y_192_);
v_snd_196_ = lean_ctor_get(v_snd_195_, 1);
lean_inc(v_snd_196_);
lean_dec(v_snd_195_);
v___x_197_ = lean_obj_once(&l_Lean_Meta_Grind_getEqcLambdas___closed__4, &l_Lean_Meta_Grind_getEqcLambdas___closed__4_once, _init_l_Lean_Meta_Grind_getEqcLambdas___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1(v___x_197_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_);
v___y_198_ = _res.v0;
v___y_199_ = _res.v1;
}
if (v___y_199_ == 0)
{
uint8_t v_tag_200_; 
lean_dec(v___y_198_);
v_tag_200_ = 0;
struct lean_results_1 _res = {v_snd_196_, v_tag_200_};
return _res;
}
else
{
uint8_t v_tag_201_; 
lean_dec(v_snd_196_);
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_198_, v_tag_201_};
return _res;
}
}
}
else
{
uint8_t v_tag_204_; 
v_tag_204_ = 1;
struct lean_results_1 _res = {v___y_192_, v_tag_204_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getEqcLambdas___boxed(lean_object* v_root_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_res_217_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getEqcLambdas(v_root_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
lean_dec(v_a_215_);
lean_dec_ref(v_a_214_);
lean_dec(v_a_213_);
lean_dec_ref(v_a_212_);
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
lean_dec(v_a_207_);
lean_dec(v_a_206_);
lean_dec_ref(v_root_205_);
return v_res_217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0(lean_object* v___x_218_, lean_object* v_inst_219_, lean_object* v_a_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___redArg(v___x_218_, v_a_220_, v___y_221_, v___y_227_, v___y_228_, v___y_229_, v___y_230_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0___boxed(lean_object* v___x_234_, lean_object* v_inst_235_, lean_object* v_a_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getEqcLambdas_spec__0(v___x_234_, v_inst_235_, v_a_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_);
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
lean_dec(v___y_238_);
lean_dec(v___y_237_);
lean_dec_ref(v___x_234_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0(lean_object* v___y_252_, lean_object* v_as_253_, size_t v_sz_254_, size_t v_i_255_, lean_object* v_b_256_){
_start:
{
uint8_t v___x_257_; 
v___x_257_ = lean_usize_dec_lt(v_i_255_, v_sz_254_);
if (v___x_257_ == 0)
{
lean_inc_ref(v_b_256_);
return v_b_256_;
}
else
{
lean_object* v___x_258_; lean_object* v_a_259_; size_t v___x_260_; size_t v___x_261_; uint8_t v___x_262_; 
v___x_258_ = lean_box(0);
v_a_259_ = lean_array_uget_borrowed(v_as_253_, v_i_255_);
v___x_260_ = lean_ptr_addr(v_a_259_);
v___x_261_ = lean_ptr_addr(v___y_252_);
v___x_262_ = lean_usize_dec_eq(v___x_260_, v___x_261_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; size_t v___x_264_; size_t v___x_265_; 
v___x_263_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0___closed__0));
v___x_264_ = ((size_t)1ULL);
v___x_265_ = lean_usize_add(v_i_255_, v___x_264_);
v_i_255_ = v___x_265_;
v_b_256_ = v___x_263_;
goto _start;
}
else
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
lean_inc(v_a_259_);
v___x_267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_267_, 0, v_a_259_);
v___x_268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_268_, 0, v___x_267_);
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
lean_ctor_set(v___x_269_, 1, v___x_258_);
return v___x_269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0___boxed(lean_object* v___y_270_, lean_object* v_as_271_, lean_object* v_sz_272_, lean_object* v_i_273_, lean_object* v_b_274_){
_start:
{
size_t v_sz_boxed_275_; size_t v_i_boxed_276_; lean_object* v_res_277_; 
v_sz_boxed_275_ = lean_unbox_usize(v_sz_272_);
lean_dec(v_sz_272_);
v_i_boxed_276_ = lean_unbox_usize(v_i_273_);
lean_dec(v_i_273_);
v_res_277_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0(v___y_270_, v_as_271_, v_sz_boxed_275_, v_i_boxed_276_, v_b_274_);
lean_dec_ref(v_b_274_);
lean_dec_ref(v_as_271_);
lean_dec_ref(v___y_270_);
return v_res_277_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg(lean_object* v_e_281_, lean_object* v_a_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_){
_start:
{
lean_object* v_snd_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_342_; 
v_snd_289_ = lean_ctor_get(v_a_282_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_a_282_);
if (v_isSharedCheck_342_ == 0)
{
lean_object* v_unused_343_; 
v_unused_343_ = lean_ctor_get(v_a_282_, 0);
lean_dec(v_unused_343_);
v___x_291_ = v_a_282_;
v_isShared_292_ = v_isSharedCheck_342_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_snd_289_);
lean_dec(v_a_282_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_342_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v_fst_293_; lean_object* v_snd_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_341_; 
v_fst_293_ = lean_ctor_get(v_snd_289_, 0);
v_snd_294_ = lean_ctor_get(v_snd_289_, 1);
v_isSharedCheck_341_ = !lean_is_exclusive(v_snd_289_);
if (v_isSharedCheck_341_ == 0)
{
v___x_296_ = v_snd_289_;
v_isShared_297_ = v_isSharedCheck_341_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_snd_294_);
lean_inc(v_fst_293_);
lean_dec(v_snd_289_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_341_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___y_300_; uint8_t v___y_301_; 
v___x_298_ = lean_box(0);
v___x_299_ = lean_st_ref_get(v___y_283_);
lean_inc(v_fst_293_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_299_, v_fst_293_, v___y_284_, v___y_285_, v___y_286_, v___y_287_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
lean_dec(v___x_299_);
if (v___y_301_ == 0)
{
lean_object* v_self_302_; lean_object* v_next_303_; lean_object* v_a_305_; lean_object* v_fn_325_; lean_object* v___x_326_; lean_object* v___y_328_; lean_object* v___y_331_; lean_object* v___x_338_; 
v_self_302_ = lean_ctor_get(v___y_300_, 0);
lean_inc_ref(v_self_302_);
v_next_303_ = lean_ctor_get(v___y_300_, 1);
lean_inc_ref(v_next_303_);
lean_dec(v___y_300_);
v_fn_325_ = l_Lean_Expr_getAppFn(v_self_302_);
lean_dec_ref(v_self_302_);
v___x_326_ = lean_st_ref_get(v___y_283_);
v___x_338_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v___x_326_, v_fn_325_);
lean_dec(v___x_326_);
if (!lean_is_scalar(v___x_338_))
{
lean_object* v_val_339_; 
lean_dec_ref(v_fn_325_);
v_val_339_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_val_339_);
lean_dec_ref_known(v___x_338_, 1);
v___y_331_ = v_val_339_;
goto v___jp_330_;
}
else
{
v___y_331_ = v_fn_325_;
goto v___jp_330_;
}
v___jp_304_:
{
size_t v___x_306_; size_t v___x_307_; uint8_t v___x_308_; 
v___x_306_ = lean_ptr_addr(v_next_303_);
v___x_307_ = lean_ptr_addr(v_e_281_);
v___x_308_ = lean_usize_dec_eq(v___x_306_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_310_; 
lean_dec(v_fst_293_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 1, v_a_305_);
lean_ctor_set(v___x_296_, 0, v_next_303_);
v___x_310_ = v___x_296_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v_next_303_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_a_305_);
v___x_310_ = v_reuseFailAlloc_316_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_312_; 
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v___x_310_);
lean_ctor_set(v___x_291_, 0, v___x_298_);
v___x_312_ = v___x_291_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_298_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v___x_310_);
v___x_312_ = v_reuseFailAlloc_315_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
v_a_282_ = v___x_312_;
goto _start;
}
}
}
else
{
lean_object* v___x_317_; lean_object* v___x_319_; 
lean_dec_ref(v_next_303_);
lean_inc_ref(v_a_305_);
v___x_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_317_, 0, v_a_305_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 1, v_a_305_);
v___x_319_ = v___x_296_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_fst_293_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_a_305_);
v___x_319_ = v_reuseFailAlloc_324_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_321_; 
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v___x_319_);
lean_ctor_set(v___x_291_, 0, v___x_317_);
v___x_321_ = v___x_291_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v___x_319_);
v___x_321_ = v_reuseFailAlloc_323_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
uint8_t v_tag_322_; 
v_tag_322_ = 0;
struct lean_results_1 _res = {v___x_321_, v_tag_322_};
return _res;
}
}
}
}
v___jp_327_:
{
lean_object* v___x_329_; 
v___x_329_ = lean_array_push(v_snd_294_, v___y_328_);
v_a_305_ = v___x_329_;
goto v___jp_304_;
}
v___jp_330_:
{
lean_object* v___x_332_; size_t v_sz_333_; size_t v___x_334_; lean_object* v___x_335_; lean_object* v_fst_336_; 
v___x_332_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg___closed__0));
v_sz_333_ = lean_array_size(v_snd_294_);
v___x_334_ = ((size_t)0ULL);
v___x_335_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_getFnRoots_spec__0(v___y_331_, v_snd_294_, v_sz_333_, v___x_334_, v___x_332_);
v_fst_336_ = lean_ctor_get(v___x_335_, 0);
lean_inc(v_fst_336_);
lean_dec_ref(v___x_335_);
if (!lean_is_scalar(v_fst_336_))
{
lean_object* v_val_337_; 
v_val_337_ = lean_ctor_get(v_fst_336_, 0);
lean_inc(v_val_337_);
lean_dec_ref_known(v_fst_336_, 1);
if (!lean_is_scalar(v_val_337_))
{
lean_dec_ref_known(v_val_337_, 1);
lean_dec_ref(v___y_331_);
v_a_305_ = v_snd_294_;
goto v___jp_304_;
}
else
{
v___y_328_ = v___y_331_;
goto v___jp_327_;
}
}
else
{
v___y_328_ = v___y_331_;
goto v___jp_327_;
}
}
}
else
{
uint8_t v_tag_340_; 
lean_del_object(v___x_296_);
lean_dec(v_snd_294_);
lean_dec(v_fst_293_);
lean_del_object(v___x_291_);
v_tag_340_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_340_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg___boxed(lean_object* v_e_344_, lean_object* v_a_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg(v_e_344_, v_a_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___y_346_);
lean_dec_ref(v_e_344_);
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getFnRoots(lean_object* v_e_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___y_369_; uint8_t v___y_370_; 
v___x_365_ = ((lean_object*)(l_Lean_Meta_Grind_getEqcLambdas___closed__0));
v___x_366_ = lean_box(0);
lean_inc_ref(v_e_353_);
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v_e_353_);
lean_ctor_set(v___x_367_, 1, v___x_365_);
v___x_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_366_);
lean_ctor_set(v___x_368_, 1, v___x_367_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg(v_e_353_, v___x_368_, v_a_354_, v_a_360_, v_a_361_, v_a_362_, v_a_363_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
lean_dec_ref(v_e_353_);
if (v___y_370_ == 0)
{
lean_object* v_fst_371_; 
v_fst_371_ = lean_ctor_get(v___y_369_, 0);
if (!lean_is_scalar(v_fst_371_))
{
lean_object* v_val_379_; uint8_t v_tag_380_; 
lean_inc_ref(v_fst_371_);
lean_dec(v___y_369_);
v_val_379_ = lean_ctor_get(v_fst_371_, 0);
lean_inc(v_val_379_);
lean_dec_ref_known(v_fst_371_, 1);
v_tag_380_ = 0;
struct lean_results_1 _res = {v_val_379_, v_tag_380_};
return _res;
}
else
{
lean_object* v_snd_372_; lean_object* v_snd_373_; lean_object* v___x_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
v_snd_372_ = lean_ctor_get(v___y_369_, 1);
lean_inc(v_snd_372_);
lean_dec(v___y_369_);
v_snd_373_ = lean_ctor_get(v_snd_372_, 1);
lean_inc(v_snd_373_);
lean_dec(v_snd_372_);
v___x_374_ = lean_obj_once(&l_Lean_Meta_Grind_getEqcLambdas___closed__4, &l_Lean_Meta_Grind_getEqcLambdas___closed__4_once, _init_l_Lean_Meta_Grind_getEqcLambdas___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_getEqcLambdas_spec__1(v___x_374_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
uint8_t v_tag_377_; 
lean_dec(v___y_375_);
v_tag_377_ = 0;
struct lean_results_1 _res = {v_snd_373_, v_tag_377_};
return _res;
}
else
{
uint8_t v_tag_378_; 
lean_dec(v_snd_373_);
v_tag_378_ = 1;
struct lean_results_1 _res = {v___y_375_, v_tag_378_};
return _res;
}
}
}
else
{
uint8_t v_tag_381_; 
v_tag_381_ = 1;
struct lean_results_1 _res = {v___y_369_, v_tag_381_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getFnRoots___boxed(lean_object* v_e_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getFnRoots(v_e_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
v_res_394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_394_, 0, _res.v0);
}
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v_a_386_);
lean_dec_ref(v_a_385_);
lean_dec(v_a_384_);
lean_dec(v_a_383_);
return v_res_394_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1(lean_object* v_e_395_, lean_object* v_inst_396_, lean_object* v_a_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___redArg(v_e_395_, v_a_397_, v___y_398_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1___boxed(lean_object* v_e_411_, lean_object* v_inst_412_, lean_object* v_a_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v_res_425_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_getFnRoots_spec__1(v_e_411_, v_inst_412_, v_a_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v_res_425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_425_, 0, _res.v0);
}
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec(v___y_414_);
lean_dec_ref(v_e_411_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___redArg(lean_object* v_as_426_, size_t v_i_427_, size_t v_stop_428_, lean_object* v_b_429_, lean_object* v___y_430_){
_start:
{
lean_object* v_a_433_; uint8_t v___x_438_; 
v___x_438_ = lean_usize_dec_eq(v_i_427_, v_stop_428_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___x_439_ = lean_array_uget_borrowed(v_as_426_, v_i_427_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v___x_439_, v___y_430_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
uint8_t v___x_442_; 
v___x_442_ = lean_nat_dec_le(v_b_429_, v___y_440_);
if (v___x_442_ == 0)
{
lean_dec(v___y_440_);
v_a_433_ = v_b_429_;
goto v___jp_432_;
}
else
{
lean_dec(v_b_429_);
v_a_433_ = v___y_440_;
goto v___jp_432_;
}
}
else
{
lean_dec(v_b_429_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
}
else
{
uint8_t v_tag_443_; 
v_tag_443_ = 0;
struct lean_results_1 _res = {v_b_429_, v_tag_443_};
return _res;
}
v___jp_432_:
{
size_t v___x_434_; size_t v___x_435_; 
v___x_434_ = ((size_t)1ULL);
v___x_435_ = lean_usize_add(v_i_427_, v___x_434_);
v_i_427_ = v___x_435_;
v_b_429_ = v_a_433_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___redArg___boxed(lean_object* v_as_444_, lean_object* v_i_445_, lean_object* v_stop_446_, lean_object* v_b_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
size_t v_i_boxed_450_; size_t v_stop_boxed_451_; lean_object* v_res_452_; 
v_i_boxed_450_ = lean_unbox_usize(v_i_445_);
lean_dec(v_i_445_);
v_stop_boxed_451_ = lean_unbox_usize(v_stop_446_);
lean_dec(v_stop_446_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___redArg(v_as_444_, v_i_boxed_450_, v_stop_boxed_451_, v_b_447_, v___y_448_);
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
lean_dec(v___y_448_);
lean_dec_ref(v_as_444_);
return v_res_452_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1_spec__1(lean_object* v_msgData_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v___x_459_; lean_object* v_env_460_; uint8_t v___x_461_; lean_object* v_env_462_; lean_object* v___x_463_; lean_object* v_toCold_464_; lean_object* v_mctx_465_; lean_object* v_lctx_466_; lean_object* v_options_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v_tag_470_; 
v___x_459_ = lean_st_ref_get(v___y_457_);
v_env_460_ = lean_ctor_get(v___x_459_, 0);
lean_inc_ref(v_env_460_);
lean_dec(v___x_459_);
v___x_461_ = 0;
v_env_462_ = l_Lean_Environment_setRecordingDeps(v_env_460_, v___x_461_);
v___x_463_ = lean_st_ref_get(v___y_455_);
v_toCold_464_ = lean_ctor_get(v___y_456_, 0);
v_mctx_465_ = lean_ctor_get(v___x_463_, 0);
lean_inc_ref(v_mctx_465_);
lean_dec(v___x_463_);
v_lctx_466_ = lean_ctor_get(v___y_454_, 2);
v_options_467_ = lean_ctor_get(v_toCold_464_, 2);
lean_inc_ref(v_options_467_);
lean_inc_ref(v_lctx_466_);
v___x_468_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_468_, 0, v_env_462_);
lean_ctor_set(v___x_468_, 1, v_mctx_465_);
lean_ctor_set(v___x_468_, 2, v_lctx_466_);
lean_ctor_set(v___x_468_, 3, v_options_467_);
v___x_469_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
lean_ctor_set(v___x_469_, 1, v_msgData_453_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v___x_469_, v_tag_470_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1_spec__1___boxed(lean_object* v_msgData_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1_spec__1(v_msgData_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg(lean_object* v_cls_481_, lean_object* v_msg_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
lean_object* v_ref_488_; lean_object* v___y_489_; uint8_t v___y_490_; lean_object* v___x_491_; lean_object* v_traceState_492_; lean_object* v_env_493_; lean_object* v_nextMacroScope_494_; lean_object* v_ngen_495_; lean_object* v_auxDeclNGen_496_; lean_object* v_cache_497_; lean_object* v_recordedDeps_498_; lean_object* v_messages_499_; lean_object* v_infoState_500_; lean_object* v_snapshotTasks_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_529_; 
v_ref_488_ = lean_ctor_get(v___y_485_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1_spec__1(v_msg_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
v___x_491_ = lean_st_ref_take(v___y_486_);
v_traceState_492_ = lean_ctor_get(v___x_491_, 4);
v_env_493_ = lean_ctor_get(v___x_491_, 0);
v_nextMacroScope_494_ = lean_ctor_get(v___x_491_, 1);
v_ngen_495_ = lean_ctor_get(v___x_491_, 2);
v_auxDeclNGen_496_ = lean_ctor_get(v___x_491_, 3);
v_cache_497_ = lean_ctor_get(v___x_491_, 5);
v_recordedDeps_498_ = lean_ctor_get(v___x_491_, 6);
v_messages_499_ = lean_ctor_get(v___x_491_, 7);
v_infoState_500_ = lean_ctor_get(v___x_491_, 8);
v_snapshotTasks_501_ = lean_ctor_get(v___x_491_, 9);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_491_);
if (v_isSharedCheck_529_ == 0)
{
v___x_503_ = v___x_491_;
v_isShared_504_ = v_isSharedCheck_529_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_snapshotTasks_501_);
lean_inc(v_infoState_500_);
lean_inc(v_messages_499_);
lean_inc(v_recordedDeps_498_);
lean_inc(v_cache_497_);
lean_inc(v_traceState_492_);
lean_inc(v_auxDeclNGen_496_);
lean_inc(v_ngen_495_);
lean_inc(v_nextMacroScope_494_);
lean_inc(v_env_493_);
lean_dec(v___x_491_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_529_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
uint64_t v_tid_505_; lean_object* v_traces_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_528_; 
v_tid_505_ = lean_ctor_get_uint64(v_traceState_492_, sizeof(void*)*1);
v_traces_506_ = lean_ctor_get(v_traceState_492_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v_traceState_492_);
if (v_isSharedCheck_528_ == 0)
{
v___x_508_ = v_traceState_492_;
v_isShared_509_ = v_isSharedCheck_528_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_traces_506_);
lean_dec(v_traceState_492_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_528_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_510_; lean_object* v___x_511_; double v___x_512_; uint8_t v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_521_; 
v___x_510_ = lean_box(0);
v___x_511_ = lean_box(0);
v___x_512_ = lean_float_of_bits(0ULL);
v___x_513_ = 0;
v___x_514_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__0));
v___x_515_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_515_, 0, v_cls_481_);
lean_ctor_set(v___x_515_, 1, v___x_511_);
lean_ctor_set(v___x_515_, 2, v___x_514_);
lean_ctor_set_float(v___x_515_, sizeof(void*)*3, v___x_512_);
lean_ctor_set_float(v___x_515_, sizeof(void*)*3 + 8, v___x_512_);
lean_ctor_set_uint8(v___x_515_, sizeof(void*)*3 + 16, v___x_513_);
v___x_516_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___closed__1));
v___x_517_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_517_, 0, v___x_515_);
lean_ctor_set(v___x_517_, 1, v___y_489_);
lean_ctor_set(v___x_517_, 2, v___x_516_);
lean_inc(v_ref_488_);
v___x_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_518_, 0, v_ref_488_);
lean_ctor_set(v___x_518_, 1, v___x_517_);
v___x_519_ = l_Lean_PersistentArray_push___redArg(v_traces_506_, v___x_518_);
if (v_isShared_509_ == 0)
{
lean_ctor_set(v___x_508_, 0, v___x_519_);
v___x_521_ = v___x_508_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_519_);
lean_ctor_set_uint64(v_reuseFailAlloc_527_, sizeof(void*)*1, v_tid_505_);
v___x_521_ = v_reuseFailAlloc_527_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
lean_object* v___x_523_; 
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 4, v___x_521_);
v___x_523_ = v___x_503_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_env_493_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_nextMacroScope_494_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_ngen_495_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v_auxDeclNGen_496_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v___x_521_);
lean_ctor_set(v_reuseFailAlloc_526_, 5, v_cache_497_);
lean_ctor_set(v_reuseFailAlloc_526_, 6, v_recordedDeps_498_);
lean_ctor_set(v_reuseFailAlloc_526_, 7, v_messages_499_);
lean_ctor_set(v_reuseFailAlloc_526_, 8, v_infoState_500_);
lean_ctor_set(v_reuseFailAlloc_526_, 9, v_snapshotTasks_501_);
v___x_523_ = v_reuseFailAlloc_526_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; uint8_t v_tag_525_; 
v___x_524_ = lean_st_ref_put(v___y_486_, v___x_523_);
v_tag_525_ = 0;
struct lean_results_1 _res = {v___x_510_, v_tag_525_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg___boxed(lean_object* v_cls_530_, lean_object* v_msg_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
lean_object* v_res_537_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg(v_cls_530_, v_msg_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_);
v_res_537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_537_, 0, _res.v0);
}
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
return v_res_537_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___redArg(lean_object* v_as_538_, size_t v_sz_539_, size_t v_i_540_, lean_object* v_b_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
uint8_t v___x_547_; 
v___x_547_ = lean_usize_dec_lt(v_i_540_, v_sz_539_);
if (v___x_547_ == 0)
{
uint8_t v_tag_548_; 
v_tag_548_ = 0;
struct lean_results_1 _res = {v_b_541_, v_tag_548_};
return _res;
}
else
{
lean_object* v_a_549_; lean_object* v___y_550_; uint8_t v___y_551_; 
v_a_549_ = lean_array_uget_borrowed(v_as_538_, v_i_540_);
lean_inc(v_a_549_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_b_541_, v_a_549_, v___y_542_, v___y_543_, v___y_544_, v___y_545_);
v___y_550_ = _res.v0;
v___y_551_ = _res.v1;
}
if (v___y_551_ == 0)
{
size_t v___x_552_; size_t v___x_553_; 
v___x_552_ = ((size_t)1ULL);
v___x_553_ = lean_usize_add(v_i_540_, v___x_552_);
v_i_540_ = v___x_553_;
v_b_541_ = v___y_550_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_550_, v___y_551_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___redArg___boxed(lean_object* v_as_556_, lean_object* v_sz_557_, lean_object* v_i_558_, lean_object* v_b_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
size_t v_sz_boxed_565_; size_t v_i_boxed_566_; lean_object* v_res_567_; 
v_sz_boxed_565_ = lean_unbox_usize(v_sz_557_);
lean_dec(v_sz_557_);
v_i_boxed_566_ = lean_unbox_usize(v_i_558_);
lean_dec(v_i_558_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___redArg(v_as_556_, v_sz_boxed_565_, v_i_boxed_566_, v_b_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_);
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
lean_dec_ref(v_as_556_);
return v_res_567_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__6(void){
_start:
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_579_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__3));
v___x_580_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__5));
v___x_581_ = l_Lean_Name_append(v___x_580_, v___x_579_);
return v___x_581_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__8(void){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_583_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__7));
v___x_584_ = l_Lean_stringToMessageData(v___x_583_);
return v___x_584_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3(lean_object* v_args_590_, lean_object* v_f_591_, lean_object* v_as_592_, size_t v_sz_593_, size_t v_i_594_, lean_object* v_b_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
lean_object* v_a_608_; uint8_t v___x_613_; 
v___x_613_ = lean_usize_dec_lt(v_i_594_, v_sz_593_);
if (v___x_613_ == 0)
{
uint8_t v_tag_614_; 
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_614_ = 0;
struct lean_results_1 _res = {v_b_595_, v_tag_614_};
return _res;
}
else
{
lean_object* v___x_615_; lean_object* v_a_616_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; lean_object* v___y_623_; lean_object* v___y_624_; lean_object* v___y_625_; lean_object* v___y_626_; lean_object* v___x_632_; lean_object* v_a_634_; uint8_t v___x_678_; 
lean_dec_ref(v_b_595_);
v___x_615_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__0));
v_a_616_ = lean_array_uget_borrowed(v_as_592_, v_i_594_);
lean_inc_ref(v_args_590_);
lean_inc(v_a_616_);
v___x_632_ = l_Lean_Expr_beta(v_a_616_, v_args_590_);
v___x_678_ = l_Lean_Expr_isLambda(v___x_632_);
if (v___x_678_ == 0)
{
lean_object* v___y_679_; uint8_t v___y_680_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_a_616_, v___y_596_);
v___y_679_ = _res.v0;
v___y_680_ = _res.v1;
}
if (v___y_680_ == 0)
{
lean_object* v___y_681_; uint8_t v___y_682_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_f_591_, v___y_596_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
lean_object* v___y_684_; uint8_t v___x_693_; 
v___x_693_ = lean_nat_dec_le(v___y_679_, v___y_681_);
if (v___x_693_ == 0)
{
lean_dec(v___y_681_);
v___y_684_ = v___y_679_;
goto v___jp_683_;
}
else
{
lean_dec(v___y_679_);
v___y_684_ = v___y_681_;
goto v___jp_683_;
}
v___jp_683_:
{
lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_685_ = lean_unsigned_to_nat(0u);
v___x_686_ = lean_array_get_size(v_args_590_);
v___x_687_ = lean_nat_dec_lt(v___x_685_, v___x_686_);
if (v___x_687_ == 0)
{
v_a_634_ = v___y_684_;
goto v___jp_633_;
}
else
{
size_t v___x_688_; size_t v___x_689_; lean_object* v___y_690_; uint8_t v___y_691_; 
v___x_688_ = ((size_t)0ULL);
v___x_689_ = lean_usize_of_nat(v___x_686_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___redArg(v_args_590_, v___x_688_, v___x_689_, v___y_684_, v___y_596_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
if (v___y_691_ == 0)
{
v_a_634_ = v___y_690_;
goto v___jp_633_;
}
else
{
uint8_t v_tag_692_; 
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_692_ = 1;
struct lean_results_1 _res = {v___y_690_, v_tag_692_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_694_; 
lean_dec(v___y_679_);
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_694_};
return _res;
}
}
else
{
uint8_t v_tag_695_; 
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_679_, v_tag_695_};
return _res;
}
}
else
{
lean_dec_ref(v___x_632_);
v_a_608_ = v___x_615_;
goto v___jp_607_;
}
v___jp_617_:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___y_629_; uint8_t v___y_630_; 
lean_inc(v_a_616_);
v___x_627_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_627_, 0, v_a_616_);
v___x_628_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNewRawFact___redArg(v___y_619_, v___y_620_, v___y_618_, v___x_627_, v___x_628_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
if (v___y_630_ == 0)
{
lean_dec(v___y_629_);
v_a_608_ = v___x_615_;
goto v___jp_607_;
}
else
{
uint8_t v_tag_631_; 
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_631_};
return _res;
}
}
v___jp_633_:
{
lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___y_637_; uint8_t v___y_638_; 
v___x_635_ = lean_unsigned_to_nat(1u);
v___x_636_ = lean_nat_add(v_a_634_, v___x_635_);
lean_dec(v_a_634_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getMaxGeneration___redArg(v___y_598_);
v___y_637_ = _res.v0;
v___y_638_ = _res.v1;
}
if (v___y_638_ == 0)
{
uint8_t v___x_639_; 
v___x_639_ = lean_nat_dec_le(v___y_637_, v___x_636_);
lean_dec(v___y_637_);
if (v___x_639_ == 0)
{
lean_object* v___x_640_; lean_object* v___y_641_; uint8_t v___y_642_; 
lean_inc_ref_n(v_f_591_, 2);
v___x_640_ = l_Lean_mkAppN(v_f_591_, v_args_590_);
lean_inc(v_a_616_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_f_591_, v_a_616_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
if (v___y_642_ == 0)
{
uint8_t v___x_643_; 
v___x_643_ = lean_unbox(v___y_641_);
lean_dec(v___y_641_);
if (v___x_643_ == 0)
{
lean_dec_ref(v___x_640_);
lean_dec(v___x_636_);
lean_dec_ref(v___x_632_);
v_a_608_ = v___x_615_;
goto v___jp_607_;
}
else
{
lean_object* v___x_644_; 
lean_inc(v_a_616_);
lean_inc_ref(v_f_591_);
v___x_644_ = lean_grind_mk_eq_proof(v_f_591_, v_a_616_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
if (lean_ptr_tag(v___x_644_) == 0)
{
lean_object* v_a_645_; size_t v_sz_646_; size_t v___x_647_; lean_object* v___y_648_; uint8_t v___y_649_; 
v_a_645_ = lean_ctor_get(v___x_644_, 0);
lean_inc(v_a_645_);
lean_dec_ref_known(v___x_644_, 1);
v_sz_646_ = lean_array_size(v_args_590_);
v___x_647_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___redArg(v_args_590_, v_sz_646_, v___x_647_, v_a_645_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
if (v___y_649_ == 0)
{
lean_object* v___y_650_; uint8_t v___y_651_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_640_, v___x_632_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
v___y_650_ = _res.v0;
v___y_651_ = _res.v1;
}
if (v___y_651_ == 0)
{
lean_object* v_toCold_652_; lean_object* v_options_653_; uint8_t v_hasTrace_654_; 
v_toCold_652_ = lean_ctor_get(v___y_604_, 0);
v_options_653_ = lean_ctor_get(v_toCold_652_, 2);
v_hasTrace_654_ = lean_ctor_get_uint8(v_options_653_, sizeof(void*)*1);
if (v_hasTrace_654_ == 0)
{
v___y_618_ = v___x_636_;
v___y_619_ = v___y_648_;
v___y_620_ = v___y_650_;
v___y_621_ = v___y_596_;
v___y_622_ = v___y_598_;
v___y_623_ = v___y_602_;
v___y_624_ = v___y_603_;
v___y_625_ = v___y_604_;
v___y_626_ = v___y_605_;
goto v___jp_617_;
}
else
{
lean_object* v_inheritedTraceOptions_655_; lean_object* v___x_656_; lean_object* v___x_657_; uint8_t v___x_658_; 
v_inheritedTraceOptions_655_ = lean_ctor_get(v_toCold_652_, 11);
v___x_656_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__3));
v___x_657_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__6);
v___x_658_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_655_, v_options_653_, v___x_657_);
if (v___x_658_ == 0)
{
v___y_618_ = v___x_636_;
v___y_619_ = v___y_648_;
v___y_620_ = v___y_650_;
v___y_621_ = v___y_596_;
v___y_622_ = v___y_598_;
v___y_623_ = v___y_602_;
v___y_624_ = v___y_603_;
v___y_625_ = v___y_604_;
v___y_626_ = v___y_605_;
goto v___jp_617_;
}
else
{
lean_object* v___y_659_; uint8_t v___y_660_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___y_666_; uint8_t v___y_667_; 
lean_dec(v___y_659_);
lean_inc(v___y_650_);
v___x_661_ = l_Lean_MessageData_ofExpr(v___y_650_);
v___x_662_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__8);
v___x_663_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_663_, 0, v___x_661_);
lean_ctor_set(v___x_663_, 1, v___x_662_);
lean_inc(v_a_616_);
v___x_664_ = l_Lean_MessageData_ofExpr(v_a_616_);
v___x_665_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_665_, 0, v___x_663_);
lean_ctor_set(v___x_665_, 1, v___x_664_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg(v___x_656_, v___x_665_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
if (v___y_667_ == 0)
{
lean_dec(v___y_666_);
v___y_618_ = v___x_636_;
v___y_619_ = v___y_648_;
v___y_620_ = v___y_650_;
v___y_621_ = v___y_596_;
v___y_622_ = v___y_598_;
v___y_623_ = v___y_602_;
v___y_624_ = v___y_603_;
v___y_625_ = v___y_604_;
v___y_626_ = v___y_605_;
goto v___jp_617_;
}
else
{
uint8_t v_tag_668_; 
lean_dec(v___y_650_);
lean_dec(v___y_648_);
lean_dec(v___x_636_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_668_ = 1;
struct lean_results_1 _res = {v___y_666_, v_tag_668_};
return _res;
}
}
else
{
uint8_t v_tag_669_; 
lean_dec(v___y_650_);
lean_dec(v___y_648_);
lean_dec(v___x_636_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_669_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_669_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_670_; 
lean_dec(v___y_648_);
lean_dec(v___x_636_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_670_ = 1;
struct lean_results_1 _res = {v___y_650_, v_tag_670_};
return _res;
}
}
else
{
uint8_t v_tag_671_; 
lean_dec_ref(v___x_640_);
lean_dec(v___x_636_);
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_671_ = 1;
struct lean_results_1 _res = {v___y_648_, v_tag_671_};
return _res;
}
}
else
{
lean_object* v_a_672_; uint8_t v_tag_673_; 
lean_dec_ref(v___x_640_);
lean_dec(v___x_636_);
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_a_672_ = lean_ctor_get(v___x_644_, 0);
lean_inc(v_a_672_);
lean_dec_ref_known(v___x_644_, 1);
v_tag_673_ = 1;
struct lean_results_1 _res = {v_a_672_, v_tag_673_};
return _res;
}
}
}
else
{
uint8_t v_tag_674_; 
lean_dec_ref(v___x_640_);
lean_dec(v___x_636_);
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_674_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_674_};
return _res;
}
}
else
{
lean_object* v___x_675_; uint8_t v_tag_676_; 
lean_dec(v___x_636_);
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v___x_675_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__10));
v_tag_676_ = 0;
struct lean_results_1 _res = {v___x_675_, v_tag_676_};
return _res;
}
}
else
{
uint8_t v_tag_677_; 
lean_dec(v___x_636_);
lean_dec_ref(v___x_632_);
lean_dec_ref(v_f_591_);
lean_dec_ref(v_args_590_);
v_tag_677_ = 1;
struct lean_results_1 _res = {v___y_637_, v_tag_677_};
return _res;
}
}
}
v___jp_607_:
{
size_t v___x_609_; size_t v___x_610_; 
v___x_609_ = ((size_t)1ULL);
v___x_610_ = lean_usize_add(v_i_594_, v___x_609_);
lean_inc_ref(v_a_608_);
v_i_594_ = v___x_610_;
v_b_595_ = v_a_608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___boxed(lean_object** _args){
lean_object* v_args_696_ = _args[0];
lean_object* v_f_697_ = _args[1];
lean_object* v_as_698_ = _args[2];
lean_object* v_sz_699_ = _args[3];
lean_object* v_i_700_ = _args[4];
lean_object* v_b_701_ = _args[5];
lean_object* v___y_702_ = _args[6];
lean_object* v___y_703_ = _args[7];
lean_object* v___y_704_ = _args[8];
lean_object* v___y_705_ = _args[9];
lean_object* v___y_706_ = _args[10];
lean_object* v___y_707_ = _args[11];
lean_object* v___y_708_ = _args[12];
lean_object* v___y_709_ = _args[13];
lean_object* v___y_710_ = _args[14];
lean_object* v___y_711_ = _args[15];
lean_object* v___y_712_ = _args[16];
_start:
{
size_t v_sz_boxed_713_; size_t v_i_boxed_714_; lean_object* v_res_715_; 
v_sz_boxed_713_ = lean_unbox_usize(v_sz_699_);
lean_dec(v_sz_699_);
v_i_boxed_714_ = lean_unbox_usize(v_i_700_);
lean_dec(v_i_700_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3(v_args_696_, v_f_697_, v_as_698_, v_sz_boxed_713_, v_i_boxed_714_, v_b_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_);
v_res_715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_715_, 0, _res.v0);
}
lean_dec(v___y_711_);
lean_dec_ref(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v___y_703_);
lean_dec(v___y_702_);
lean_dec_ref(v_as_698_);
return v_res_715_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBetaEqs(lean_object* v_lams_716_, lean_object* v_f_717_, lean_object* v_args_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_730_ = lean_array_get_size(v_args_718_);
v___x_731_ = lean_unsigned_to_nat(0u);
v___x_732_ = lean_nat_dec_eq(v___x_730_, v___x_731_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; lean_object* v___x_734_; size_t v_sz_735_; size_t v___x_736_; lean_object* v___y_737_; uint8_t v___y_738_; 
v___x_733_ = lean_box(0);
v___x_734_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__0));
v_sz_735_ = lean_array_size(v_lams_716_);
v___x_736_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3(v_args_718_, v_f_717_, v_lams_716_, v_sz_735_, v___x_736_, v___x_734_, v_a_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
lean_object* v_fst_739_; 
v_fst_739_ = lean_ctor_get(v___y_737_, 0);
lean_inc(v_fst_739_);
lean_dec(v___y_737_);
if (!lean_is_scalar(v_fst_739_))
{
lean_object* v_val_741_; uint8_t v_tag_742_; 
v_val_741_ = lean_ctor_get(v_fst_739_, 0);
lean_inc(v_val_741_);
lean_dec_ref_known(v_fst_739_, 1);
v_tag_742_ = 0;
struct lean_results_1 _res = {v_val_741_, v_tag_742_};
return _res;
}
else
{
uint8_t v_tag_740_; 
v_tag_740_ = 0;
struct lean_results_1 _res = {v___x_733_, v_tag_740_};
return _res;
}
}
else
{
uint8_t v_tag_743_; 
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_737_, v_tag_743_};
return _res;
}
}
else
{
lean_object* v___x_744_; uint8_t v_tag_745_; 
lean_dec_ref(v_args_718_);
lean_dec_ref(v_f_717_);
v___x_744_ = lean_box(0);
v_tag_745_ = 0;
struct lean_results_1 _res = {v___x_744_, v_tag_745_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBetaEqs___boxed(lean_object* v_lams_746_, lean_object* v_f_747_, lean_object* v_args_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_){
_start:
{
lean_object* v_res_760_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBetaEqs(v_lams_746_, v_f_747_, v_args_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_);
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
lean_dec(v_a_758_);
lean_dec_ref(v_a_757_);
lean_dec(v_a_756_);
lean_dec_ref(v_a_755_);
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec(v_a_749_);
lean_dec_ref(v_lams_746_);
return v_res_760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0(lean_object* v_as_761_, size_t v_sz_762_, size_t v_i_763_, lean_object* v_b_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___redArg(v_as_761_, v_sz_762_, v_i_763_, v_b_764_, v___y_771_, v___y_772_, v___y_773_, v___y_774_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0___boxed(lean_object* v_as_778_, lean_object* v_sz_779_, lean_object* v_i_780_, lean_object* v_b_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
size_t v_sz_boxed_793_; size_t v_i_boxed_794_; lean_object* v_res_795_; 
v_sz_boxed_793_ = lean_unbox_usize(v_sz_779_);
lean_dec(v_sz_779_);
v_i_boxed_794_ = lean_unbox_usize(v_i_780_);
lean_dec(v_i_780_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__0(v_as_778_, v_sz_boxed_793_, v_i_boxed_794_, v_b_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v_as_778_);
return v_res_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1(lean_object* v_cls_796_, lean_object* v_msg_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___redArg(v_cls_796_, v_msg_797_, v___y_804_, v___y_805_, v___y_806_, v___y_807_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1___boxed(lean_object* v_cls_811_, lean_object* v_msg_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
lean_object* v_res_824_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateBetaEqs_spec__1(v_cls_811_, v_msg_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
v_res_824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_824_, 0, _res.v0);
}
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec(v___y_813_);
return v_res_824_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2(lean_object* v_as_825_, size_t v_i_826_, size_t v_stop_827_, lean_object* v_b_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___redArg(v_as_825_, v_i_826_, v_stop_827_, v_b_828_, v___y_829_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2___boxed(lean_object* v_as_842_, lean_object* v_i_843_, lean_object* v_stop_844_, lean_object* v_b_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
size_t v_i_boxed_857_; size_t v_stop_boxed_858_; lean_object* v_res_859_; 
v_i_boxed_857_ = lean_unbox_usize(v_i_843_);
lean_dec(v_i_843_);
v_stop_boxed_858_ = lean_unbox_usize(v_stop_844_);
lean_dec(v_stop_844_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_propagateBetaEqs_spec__2(v_as_842_, v_i_boxed_857_, v_stop_boxed_858_, v_b_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
lean_dec(v___y_849_);
lean_dec_ref(v___y_848_);
lean_dec(v___y_847_);
lean_dec(v___y_846_);
lean_dec_ref(v_as_842_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget_go(lean_object* v_f_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_){
_start:
{
lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_889_; uint8_t v___y_890_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode_x3f___redArg(v_f_860_, v_a_861_);
v___y_889_ = _res.v0;
v___y_890_ = _res.v1;
}
if (v___y_890_ == 0)
{
if (lean_obj_tag(v___y_889_) == 1)
{
lean_object* v_val_891_; uint8_t v_hasLambdas_892_; 
v_val_891_ = lean_ctor_get(v___y_889_, 0);
lean_inc(v_val_891_);
lean_dec_ref_known(v___y_889_, 1);
v_hasLambdas_892_ = lean_ctor_get_uint8(v_val_891_, sizeof(void*)*12 + 3);
lean_dec(v_val_891_);
if (v_hasLambdas_892_ == 0)
{
v___y_873_ = v_a_861_;
v___y_874_ = v_a_862_;
v___y_875_ = v_a_863_;
v___y_876_ = v_a_864_;
v___y_877_ = v_a_865_;
v___y_878_ = v_a_866_;
v___y_879_ = v_a_867_;
v___y_880_ = v_a_868_;
v___y_881_ = v_a_869_;
v___y_882_ = v_a_870_;
goto v___jp_872_;
}
else
{
uint8_t v_tag_893_; lean_object* v___x_894_; 
v_tag_893_ = 0;
v___x_894_ = lean_box(v_hasLambdas_892_);
struct lean_results_1 _res = {v___x_894_, v_tag_893_};
return _res;
}
}
else
{
lean_dec(v___y_889_);
v___y_873_ = v_a_861_;
v___y_874_ = v_a_862_;
v___y_875_ = v_a_863_;
v___y_876_ = v_a_864_;
v___y_877_ = v_a_865_;
v___y_878_ = v_a_866_;
v___y_879_ = v_a_867_;
v___y_880_ = v_a_868_;
v___y_881_ = v_a_869_;
v___y_882_ = v_a_870_;
goto v___jp_872_;
}
}
else
{
uint8_t v_tag_895_; 
v_tag_895_ = 1;
struct lean_results_1 _res = {v___y_889_, v_tag_895_};
return _res;
}
v___jp_872_:
{
if (lean_ptr_tag(v_f_860_) == 5)
{
lean_object* v_fn_883_; 
v_fn_883_ = lean_ctor_get(v_f_860_, 0);
v_f_860_ = v_fn_883_;
v_a_861_ = v___y_873_;
v_a_862_ = v___y_874_;
v_a_863_ = v___y_875_;
v_a_864_ = v___y_876_;
v_a_865_ = v___y_877_;
v_a_866_ = v___y_878_;
v_a_867_ = v___y_879_;
v_a_868_ = v___y_880_;
v_a_869_ = v___y_881_;
v_a_870_ = v___y_882_;
goto _start;
}
else
{
uint8_t v___x_886_; uint8_t v_tag_887_; lean_object* v___x_888_; 
v___x_886_ = 0;
v_tag_887_ = 0;
v___x_888_ = lean_box(v___x_886_);
struct lean_results_1 _res = {v___x_888_, v_tag_887_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget_go___boxed(lean_object* v_f_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_){
_start:
{
lean_object* v_res_908_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget_go(v_f_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
lean_dec(v_a_906_);
lean_dec_ref(v_a_905_);
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
lean_dec(v_a_898_);
lean_dec(v_a_897_);
lean_dec_ref(v_f_896_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget(lean_object* v_e_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
if (lean_ptr_tag(v_e_909_) == 5)
{
lean_object* v_fn_921_; 
v_fn_921_ = lean_ctor_get(v_e_909_, 0);
return l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget_go(v_fn_921_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
}
else
{
uint8_t v___x_924_; uint8_t v_tag_925_; lean_object* v___x_926_; 
v___x_924_ = 0;
v_tag_925_ = 0;
v___x_926_ = lean_box(v___x_924_);
struct lean_results_1 _res = {v___x_926_, v_tag_925_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget___boxed(lean_object* v_e_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_){
_start:
{
lean_object* v_res_939_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget(v_e_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec(v_a_937_);
lean_dec_ref(v_a_936_);
lean_dec(v_a_935_);
lean_dec_ref(v_a_934_);
lean_dec(v_a_933_);
lean_dec_ref(v_a_932_);
lean_dec(v_a_931_);
lean_dec_ref(v_a_930_);
lean_dec(v_a_929_);
lean_dec(v_a_928_);
lean_dec_ref(v_e_927_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0(lean_object* v_fst_940_, lean_object* v_snd_941_, lean_object* v___x_942_, lean_object* v_____r_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
if (lean_obj_tag(v_fst_940_) == 5)
{
lean_object* v_fn_955_; lean_object* v_arg_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; uint8_t v_tag_961_; 
v_fn_955_ = lean_ctor_get(v_fst_940_, 0);
lean_inc_ref(v_fn_955_);
v_arg_956_ = lean_ctor_get(v_fst_940_, 1);
lean_inc_ref(v_arg_956_);
lean_dec_ref_known(v_fst_940_, 2);
v___x_957_ = lean_array_push(v_snd_941_, v_arg_956_);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v_fn_955_);
lean_ctor_set(v___x_958_, 1, v___x_957_);
v___x_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_959_, 0, v___x_942_);
lean_ctor_set(v___x_959_, 1, v___x_958_);
v___x_960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_960_, 0, v___x_959_);
v_tag_961_ = 0;
struct lean_results_1 _res = {v___x_960_, v_tag_961_};
return _res;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v_tag_966_; 
lean_dec(v___x_942_);
v___x_962_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBetaEqs_spec__3___closed__9));
v___x_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_963_, 0, v_fst_940_);
lean_ctor_set(v___x_963_, 1, v_snd_941_);
v___x_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_964_, 0, v___x_962_);
lean_ctor_set(v___x_964_, 1, v___x_963_);
v___x_965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_965_, 0, v___x_964_);
v_tag_966_ = 0;
struct lean_results_1 _res = {v___x_965_, v_tag_966_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0___boxed(lean_object* v_fst_967_, lean_object* v_snd_968_, lean_object* v___x_969_, lean_object* v_____r_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
lean_object* v_res_982_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0(v_fst_967_, v_snd_968_, v___x_969_, v_____r_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_);
v_res_982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_982_, 0, _res.v0);
}
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec(v___y_971_);
return v_res_982_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg(lean_object* v_a_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_){
_start:
{
lean_object* v___y_996_; lean_object* v_snd_1005_; lean_object* v_fst_1006_; lean_object* v_snd_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; uint8_t v___x_1011_; 
v_snd_1005_ = lean_ctor_get(v_a_983_, 1);
lean_inc(v_snd_1005_);
lean_dec_ref(v_a_983_);
v_fst_1006_ = lean_ctor_get(v_snd_1005_, 0);
lean_inc(v_fst_1006_);
v_snd_1007_ = lean_ctor_get(v_snd_1005_, 1);
lean_inc(v_snd_1007_);
lean_dec(v_snd_1005_);
v___x_1008_ = lean_box(0);
v___x_1009_ = lean_array_get_size(v_snd_1007_);
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = lean_nat_dec_eq(v___x_1009_, v___x_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___y_1012_; uint8_t v___y_1013_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode_x3f___redArg(v_fst_1006_, v___y_984_);
v___y_1012_ = _res.v0;
v___y_1013_ = _res.v1;
}
if (v___y_1013_ == 0)
{
if (lean_obj_tag(v___y_1012_) == 1)
{
lean_object* v_val_1014_; uint8_t v_hasLambdas_1015_; 
v_val_1014_ = lean_ctor_get(v___y_1012_, 0);
lean_inc(v_val_1014_);
lean_dec_ref_known(v___y_1012_, 1);
v_hasLambdas_1015_ = lean_ctor_get_uint8(v_val_1014_, sizeof(void*)*12 + 3);
if (v_hasLambdas_1015_ == 0)
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
lean_dec(v_val_1014_);
v___x_1016_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0(v_fst_1006_, v_snd_1007_, v___x_1008_, v___x_1016_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___x_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1017_, 0, _res.v0);
}
v___y_996_ = v___x_1017_;
goto v___jp_995_;
}
else
{
lean_object* v___y_1018_; uint8_t v___y_1019_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getEqcLambdas(v_val_1014_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___y_1018_ = _res.v0;
v___y_1019_ = _res.v1;
}
lean_dec(v_val_1014_);
if (v___y_1019_ == 0)
{
lean_object* v___x_1020_; lean_object* v___y_1021_; uint8_t v___y_1022_; 
lean_inc(v_snd_1007_);
v___x_1020_ = l_Array_reverse___redArg(v_snd_1007_);
lean_inc(v_fst_1006_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBetaEqs(v___y_1018_, v_fst_1006_, v___x_1020_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___y_1021_ = _res.v0;
v___y_1022_ = _res.v1;
}
lean_dec(v___y_1018_);
if (v___y_1022_ == 0)
{
lean_object* v___x_1023_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0(v_fst_1006_, v_snd_1007_, v___x_1008_, v___y_1021_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___x_1023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1023_, 0, _res.v0);
}
v___y_996_ = v___x_1023_;
goto v___jp_995_;
}
else
{
uint8_t v_tag_1024_; 
lean_dec(v_snd_1007_);
lean_dec(v_fst_1006_);
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_1021_, v_tag_1024_};
return _res;
}
}
else
{
uint8_t v_tag_1025_; 
lean_dec(v_snd_1007_);
lean_dec(v_fst_1006_);
v_tag_1025_ = 1;
struct lean_results_1 _res = {v___y_1018_, v_tag_1025_};
return _res;
}
}
}
else
{
lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_dec(v___y_1012_);
v___x_1026_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0(v_fst_1006_, v_snd_1007_, v___x_1008_, v___x_1026_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___x_1027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1027_, 0, _res.v0);
}
v___y_996_ = v___x_1027_;
goto v___jp_995_;
}
}
else
{
uint8_t v_tag_1028_; 
lean_dec(v_snd_1007_);
lean_dec(v_fst_1006_);
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1012_, v_tag_1028_};
return _res;
}
}
else
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___lam__0(v_fst_1006_, v_snd_1007_, v___x_1008_, v___x_1029_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___x_1030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1030_, 0, _res.v0);
}
v___y_996_ = v___x_1030_;
goto v___jp_995_;
}
v___jp_995_:
{
if (lean_ptr_tag(v___y_996_) == 0)
{
lean_object* v_a_997_; 
v_a_997_ = lean_ctor_get(v___y_996_, 0);
lean_inc(v_a_997_);
lean_dec_ref_known(v___y_996_, 1);
if (lean_obj_tag(v_a_997_) == 0)
{
lean_object* v_a_998_; uint8_t v_tag_999_; 
v_a_998_ = lean_ctor_get(v_a_997_, 0);
lean_inc(v_a_998_);
lean_dec_ref_known(v_a_997_, 1);
v_tag_999_ = 0;
struct lean_results_1 _res = {v_a_998_, v_tag_999_};
return _res;
}
else
{
lean_object* v_a_1000_; 
v_a_1000_ = lean_ctor_get(v_a_997_, 0);
lean_inc(v_a_1000_);
lean_dec_ref_known(v_a_997_, 1);
v_a_983_ = v_a_1000_;
goto _start;
}
}
else
{
lean_object* v_a_1003_; uint8_t v_tag_1004_; 
v_a_1003_ = lean_ctor_get(v___y_996_, 0);
lean_inc(v_a_1003_);
lean_dec_ref_known(v___y_996_, 1);
v_tag_1004_ = 1;
struct lean_results_1 _res = {v_a_1003_, v_tag_1004_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg___boxed(lean_object* v_a_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
lean_object* v_res_1043_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg(v_a_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec(v___y_1032_);
return v_res_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBetaForNewApp(lean_object* v_e_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_){
_start:
{
lean_object* v___y_1056_; uint8_t v___y_1057_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Beta_0__Lean_Meta_Grind_isPropagateBetaTarget(v_e_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
if (v___y_1057_ == 0)
{
uint8_t v___x_1058_; 
v___x_1058_ = lean_unbox(v___y_1056_);
lean_dec(v___y_1056_);
if (v___x_1058_ == 0)
{
lean_object* v___x_1059_; uint8_t v_tag_1060_; 
lean_dec_ref(v_e_1044_);
v___x_1059_ = lean_box(0);
v_tag_1060_ = 0;
struct lean_results_1 _res = {v___x_1059_, v_tag_1060_};
return _res;
}
else
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___y_1065_; uint8_t v___y_1066_; 
v___x_1061_ = ((lean_object*)(l_Lean_Meta_Grind_getEqcLambdas___closed__0));
v___x_1062_ = lean_box(0);
v___x_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1063_, 0, v_e_1044_);
lean_ctor_set(v___x_1063_, 1, v___x_1061_);
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1062_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg(v___x_1064_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_);
v___y_1065_ = _res.v0;
v___y_1066_ = _res.v1;
}
if (v___y_1066_ == 0)
{
lean_object* v_fst_1067_; 
v_fst_1067_ = lean_ctor_get(v___y_1065_, 0);
lean_inc(v_fst_1067_);
lean_dec(v___y_1065_);
if (!lean_is_scalar(v_fst_1067_))
{
lean_object* v_val_1070_; uint8_t v_tag_1071_; 
v_val_1070_ = lean_ctor_get(v_fst_1067_, 0);
lean_inc(v_val_1070_);
lean_dec_ref_known(v_fst_1067_, 1);
v_tag_1071_ = 0;
struct lean_results_1 _res = {v_val_1070_, v_tag_1071_};
return _res;
}
else
{
lean_object* v___x_1068_; uint8_t v_tag_1069_; 
v___x_1068_ = lean_box(0);
v_tag_1069_ = 0;
struct lean_results_1 _res = {v___x_1068_, v_tag_1069_};
return _res;
}
}
else
{
uint8_t v_tag_1072_; 
v_tag_1072_ = 1;
struct lean_results_1 _res = {v___y_1065_, v_tag_1072_};
return _res;
}
}
}
else
{
uint8_t v_tag_1073_; 
lean_dec_ref(v_e_1044_);
v_tag_1073_ = 1;
struct lean_results_1 _res = {v___y_1056_, v_tag_1073_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBetaForNewApp___boxed(lean_object* v_e_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_){
_start:
{
lean_object* v_res_1086_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBetaForNewApp(v_e_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
v_res_1086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1086_, 0, _res.v0);
}
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec_ref(v_a_1079_);
lean_dec(v_a_1078_);
lean_dec_ref(v_a_1077_);
lean_dec(v_a_1076_);
lean_dec(v_a_1075_);
return v_res_1086_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0(lean_object* v_inst_1087_, lean_object* v_a_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___redArg(v_a_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0___boxed(lean_object* v_inst_1102_, lean_object* v_a_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v_res_1115_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBetaForNewApp_spec__0(v_inst_1102_, v_a_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_);
v_res_1115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1115_, 0, _res.v0);
}
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec(v___y_1104_);
return v_res_1115_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Beta(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Beta(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Beta(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Beta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Beta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Beta(builtin);
}
#ifdef __cplusplus
}
#endif
