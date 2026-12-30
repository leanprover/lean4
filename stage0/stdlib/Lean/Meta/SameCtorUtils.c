// Lean compiler output
// Module: Lean.Meta.SameCtorUtils
// Imports: public import Lean.Meta.Basic import Lean.Meta.Transform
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
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_occurs(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_betaReduce(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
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
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
lean_object* lean_name_append_after(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t, uint64_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_occursOrInType_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_occursOrInType_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_occursOrInType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_occursOrInType___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_occursInCtorTypeMask_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_occursInCtorTypeMask_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_occursInCtorTypeMask___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_occursInCtorTypeMask___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_occursInCtorTypeMask___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_occursInCtorTypeMask___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__3;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__4_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__5 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__5_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__6 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_occursInCtorTypeMask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_occursInCtorTypeMask___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_occursInCtorTypeMask___closed__0 = (const lean_object*)&l_Lean_Meta_occursInCtorTypeMask___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_occursInCtorTypeMask(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_occursInCtorTypeMask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "assertion violation: t.isForall\n        "};
static const lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Meta.SameCtorUtils.0.Lean.Meta.withSharedCtorIndices.go"};
static const lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.SameCtorUtils"};
static const lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__3;
static const lean_string_object l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.getAppArgsN"};
static const lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "too few arguments at"};
static const lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withSharedCtorIndices___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withSharedCtorIndices___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withSharedCtorIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withSharedCtorIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_occursOrInType_go(lean_object* v_lctx_1_, lean_object* v_e_2_, lean_object* v_s_3_){
_start:
{
if (lean_ptr_tag(v_s_3_) == 1)
{
lean_object* v_fvarId_4_; lean_object* v___x_5_; 
v_fvarId_4_ = lean_ctor_get(v_s_3_, 0);
v___x_5_ = lean_local_ctx_find(v_lctx_1_, v_fvarId_4_);
if (lean_obj_tag(v___x_5_) == 1)
{
lean_object* v_val_6_; uint8_t v___x_7_; 
v_val_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_val_6_);
lean_dec_ref_known(v___x_5_, 1);
v___x_7_ = lean_expr_eqv(v_s_3_, v_e_2_);
if (v___x_7_ == 0)
{
lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_8_ = l_Lean_LocalDecl_type(v_val_6_);
lean_dec(v_val_6_);
v___x_9_ = l_Lean_Expr_occurs(v_e_2_, v___x_8_);
lean_dec_ref(v___x_8_);
return v___x_9_;
}
else
{
lean_dec(v_val_6_);
lean_dec_ref(v_e_2_);
return v___x_7_;
}
}
else
{
uint8_t v___x_10_; 
lean_dec(v___x_5_);
v___x_10_ = lean_expr_eqv(v_s_3_, v_e_2_);
lean_dec_ref(v_e_2_);
return v___x_10_;
}
}
else
{
uint8_t v___x_11_; 
v___x_11_ = lean_expr_eqv(v_s_3_, v_e_2_);
lean_dec_ref(v_e_2_);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_occursOrInType_go___boxed(lean_object* v_lctx_12_, lean_object* v_e_13_, lean_object* v_s_14_){
_start:
{
uint8_t v_res_15_; lean_object* v_r_16_; 
v_res_15_ = l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_occursOrInType_go(v_lctx_12_, v_e_13_, v_s_14_);
lean_dec_ref(v_s_14_);
lean_dec_ref(v_lctx_12_);
v_r_16_ = lean_box(v_res_15_);
return v_r_16_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_occursOrInType(lean_object* v_lctx_17_, lean_object* v_e_18_, lean_object* v_t_19_){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_alloc_closure((void*)(l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_occursOrInType_go___boxed), 3, 2);
lean_closure_set(v___x_20_, 0, v_lctx_17_);
lean_closure_set(v___x_20_, 1, v_e_18_);
v___x_21_ = lean_find_expr(v___x_20_, v_t_19_);
lean_dec_ref(v___x_20_);
if (!lean_is_scalar(v___x_21_))
{
uint8_t v___x_23_; 
lean_dec_ref_known(v___x_21_, 1);
v___x_23_ = 1;
return v___x_23_;
}
else
{
uint8_t v___x_22_; 
v___x_22_ = 0;
return v___x_22_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_occursOrInType___boxed(lean_object* v_lctx_24_, lean_object* v_e_25_, lean_object* v_t_26_){
_start:
{
uint8_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = l_Lean_Meta_occursOrInType(v_lctx_24_, v_e_25_, v_t_26_);
lean_dec_ref(v_t_26_);
v_r_28_ = lean_box(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___lam__0(lean_object* v_k_29_, lean_object* v_b_30_, lean_object* v_c_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v___x_37_; 
lean_inc(v___y_35_);
lean_inc_ref(v___y_34_);
lean_inc(v___y_33_);
lean_inc_ref(v___y_32_);
v___x_37_ = lean_apply_7(v_k_29_, v_b_30_, v_c_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_37_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_37_);
lean_dec_ref(v___x_37_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___lam__0___boxed(lean_object* v_k_38_, lean_object* v_b_39_, lean_object* v_c_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___lam__0(v_k_38_, v_b_39_, v_c_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg(lean_object* v_type_47_, lean_object* v_maxFVars_x3f_48_, lean_object* v_k_49_, uint8_t v_cleanupAnnotations_50_, uint8_t v_whnfType_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v___f_57_; lean_object* v___y_58_; uint8_t v___y_59_; 
v___f_57_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_57_, 0, v_k_49_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_47_, v_maxFVars_x3f_48_, v___f_57_, v_cleanupAnnotations_50_, v_whnfType_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
v___y_58_ = _res.v0;
v___y_59_ = _res.v1;
}
if (v___y_59_ == 0)
{
uint8_t v_tag_60_; 
v_tag_60_ = 0;
struct lean_results_1 _res = {v___y_58_, v_tag_60_};
return _res;
}
else
{
uint8_t v_tag_61_; 
v_tag_61_ = 1;
struct lean_results_1 _res = {v___y_58_, v_tag_61_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___boxed(lean_object* v_type_62_, lean_object* v_maxFVars_x3f_63_, lean_object* v_k_64_, lean_object* v_cleanupAnnotations_65_, lean_object* v_whnfType_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_72_; uint8_t v_whnfType_boxed_73_; lean_object* v_res_74_; 
v_cleanupAnnotations_boxed_72_ = lean_unbox(v_cleanupAnnotations_65_);
v_whnfType_boxed_73_ = lean_unbox(v_whnfType_66_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg(v_type_62_, v_maxFVars_x3f_63_, v_k_64_, v_cleanupAnnotations_boxed_72_, v_whnfType_boxed_73_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2(lean_object* v_00_u03b1_75_, lean_object* v_type_76_, lean_object* v_maxFVars_x3f_77_, lean_object* v_k_78_, uint8_t v_cleanupAnnotations_79_, uint8_t v_whnfType_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg(v_type_76_, v_maxFVars_x3f_77_, v_k_78_, v_cleanupAnnotations_79_, v_whnfType_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___boxed(lean_object* v_00_u03b1_88_, lean_object* v_type_89_, lean_object* v_maxFVars_x3f_90_, lean_object* v_k_91_, lean_object* v_cleanupAnnotations_92_, lean_object* v_whnfType_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_99_; uint8_t v_whnfType_boxed_100_; lean_object* v_res_101_; 
v_cleanupAnnotations_boxed_99_ = lean_unbox(v_cleanupAnnotations_92_);
v_whnfType_boxed_100_ = lean_unbox(v_whnfType_93_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2(v_00_u03b1_88_, v_type_89_, v_maxFVars_x3f_90_, v_k_91_, v_cleanupAnnotations_boxed_99_, v_whnfType_boxed_100_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_occursInCtorTypeMask_spec__0(lean_object* v___x_102_, lean_object* v_a_103_, size_t v_sz_104_, size_t v_i_105_, lean_object* v_bs_106_){
_start:
{
uint8_t v___x_107_; 
v___x_107_ = lean_usize_dec_lt(v_i_105_, v_sz_104_);
if (v___x_107_ == 0)
{
lean_dec_ref(v___x_102_);
return v_bs_106_;
}
else
{
lean_object* v_v_108_; lean_object* v___x_109_; lean_object* v_bs_x27_110_; uint8_t v___x_111_; size_t v___x_112_; size_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v_v_108_ = lean_array_uget(v_bs_106_, v_i_105_);
v___x_109_ = lean_unsigned_to_nat(0u);
v_bs_x27_110_ = lean_array_uset(v_bs_106_, v_i_105_, v___x_109_);
lean_inc_ref(v___x_102_);
v___x_111_ = l_Lean_Meta_occursOrInType(v___x_102_, v_v_108_, v_a_103_);
v___x_112_ = ((size_t)1ULL);
v___x_113_ = lean_usize_add(v_i_105_, v___x_112_);
v___x_114_ = lean_box(v___x_111_);
v___x_115_ = lean_array_uset(v_bs_x27_110_, v_i_105_, v___x_114_);
v_i_105_ = v___x_113_;
v_bs_106_ = v___x_115_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_occursInCtorTypeMask_spec__0___boxed(lean_object* v___x_117_, lean_object* v_a_118_, lean_object* v_sz_119_, lean_object* v_i_120_, lean_object* v_bs_121_){
_start:
{
size_t v_sz_boxed_122_; size_t v_i_boxed_123_; lean_object* v_res_124_; 
v_sz_boxed_122_ = lean_unbox_usize(v_sz_119_);
lean_dec(v_sz_119_);
v_i_boxed_123_ = lean_unbox_usize(v_i_120_);
lean_dec(v_i_120_);
v_res_124_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_occursInCtorTypeMask_spec__0(v___x_117_, v_a_118_, v_sz_boxed_122_, v_i_boxed_123_, v_bs_121_);
lean_dec_ref(v_a_118_);
return v_res_124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_occursInCtorTypeMask___lam__0(lean_object* v_ys_125_, lean_object* v_ctorRet_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v___x_132_; 
v___x_132_ = lean_whnf(v_ctorRet_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_);
if (lean_ptr_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; lean_object* v___y_134_; uint8_t v___y_135_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
lean_dec_ref_known(v___x_132_, 1);
{
struct lean_results_1 _res = l_Lean_Core_betaReduce(v_a_133_, v___y_129_, v___y_130_);
v___y_134_ = _res.v0;
v___y_135_ = _res.v1;
}
if (v___y_135_ == 0)
{
lean_object* v_lctx_136_; size_t v_sz_137_; size_t v___x_138_; lean_object* v___x_139_; uint8_t v_tag_140_; 
v_lctx_136_ = lean_ctor_get(v___y_127_, 2);
v_sz_137_ = lean_array_size(v_ys_125_);
v___x_138_ = ((size_t)0ULL);
lean_inc_ref(v_lctx_136_);
v___x_139_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_occursInCtorTypeMask_spec__0(v_lctx_136_, v___y_134_, v_sz_137_, v___x_138_, v_ys_125_);
lean_dec(v___y_134_);
v_tag_140_ = 0;
struct lean_results_1 _res = {v___x_139_, v_tag_140_};
return _res;
}
else
{
uint8_t v_tag_141_; 
lean_dec_ref(v_ys_125_);
v_tag_141_ = 1;
struct lean_results_1 _res = {v___y_134_, v_tag_141_};
return _res;
}
}
else
{
lean_object* v_a_142_; uint8_t v_tag_143_; 
lean_dec_ref(v_ys_125_);
v_a_142_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_142_);
lean_dec_ref_known(v___x_132_, 1);
v_tag_143_ = 1;
struct lean_results_1 _res = {v_a_142_, v_tag_143_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_occursInCtorTypeMask___lam__0___boxed(lean_object* v_ys_144_, lean_object* v_ctorRet_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l_Lean_Meta_occursInCtorTypeMask___lam__0(v_ys_144_, v_ctorRet_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
return v_res_151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_occursInCtorTypeMask___lam__1(lean_object* v_numFields_152_, lean_object* v___f_153_, lean_object* v_x_154_, lean_object* v_ctorRet_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_161_, 0, v_numFields_152_);
v___x_162_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg(v_ctorRet_155_, v___x_161_, v___f_153_, v___x_162_, v___x_162_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_occursInCtorTypeMask___lam__1___boxed(lean_object* v_numFields_165_, lean_object* v___f_166_, lean_object* v_x_167_, lean_object* v_ctorRet_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l_Lean_Meta_occursInCtorTypeMask___lam__1(v_numFields_165_, v___f_166_, v_x_167_, v_ctorRet_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
lean_dec_ref(v_x_167_);
return v_res_174_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = l_instMonadEIO___redArg();
return v___x_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2(lean_object* v_msg_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v_toApplicative_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_249_; 
v___x_186_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__0);
v___x_187_ = l_StateRefT_x27_instMonad___redArg(v___x_186_);
v_toApplicative_188_ = lean_ctor_get(v___x_187_, 0);
v_isSharedCheck_249_ = !lean_is_exclusive(v___x_187_);
if (v_isSharedCheck_249_ == 0)
{
lean_object* v_unused_250_; 
v_unused_250_ = lean_ctor_get(v___x_187_, 1);
lean_dec(v_unused_250_);
v___x_190_ = v___x_187_;
v_isShared_191_ = v_isSharedCheck_249_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_toApplicative_188_);
lean_dec(v___x_187_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_249_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_toFunctor_192_; lean_object* v_toSeq_193_; lean_object* v_toSeqLeft_194_; lean_object* v_toSeqRight_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_247_; 
v_toFunctor_192_ = lean_ctor_get(v_toApplicative_188_, 0);
v_toSeq_193_ = lean_ctor_get(v_toApplicative_188_, 2);
v_toSeqLeft_194_ = lean_ctor_get(v_toApplicative_188_, 3);
v_toSeqRight_195_ = lean_ctor_get(v_toApplicative_188_, 4);
v_isSharedCheck_247_ = !lean_is_exclusive(v_toApplicative_188_);
if (v_isSharedCheck_247_ == 0)
{
lean_object* v_unused_248_; 
v_unused_248_ = lean_ctor_get(v_toApplicative_188_, 1);
lean_dec(v_unused_248_);
v___x_197_ = v_toApplicative_188_;
v_isShared_198_ = v_isSharedCheck_247_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_toSeqRight_195_);
lean_inc(v_toSeqLeft_194_);
lean_inc(v_toSeq_193_);
lean_inc(v_toFunctor_192_);
lean_dec(v_toApplicative_188_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_247_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___f_199_; lean_object* v___f_200_; lean_object* v___f_201_; lean_object* v___f_202_; lean_object* v___x_203_; lean_object* v___f_204_; lean_object* v___f_205_; lean_object* v___f_206_; lean_object* v___x_208_; 
v___f_199_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__1));
v___f_200_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__2));
lean_inc_ref(v_toFunctor_192_);
v___f_201_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_201_, 0, v_toFunctor_192_);
v___f_202_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_202_, 0, v_toFunctor_192_);
v___x_203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_203_, 0, v___f_201_);
lean_ctor_set(v___x_203_, 1, v___f_202_);
v___f_204_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_204_, 0, v_toSeqRight_195_);
v___f_205_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_205_, 0, v_toSeqLeft_194_);
v___f_206_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_206_, 0, v_toSeq_193_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 4, v___f_204_);
lean_ctor_set(v___x_197_, 3, v___f_205_);
lean_ctor_set(v___x_197_, 2, v___f_206_);
lean_ctor_set(v___x_197_, 1, v___f_199_);
lean_ctor_set(v___x_197_, 0, v___x_203_);
v___x_208_ = v___x_197_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___f_199_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v___f_206_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v___f_205_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v___f_204_);
v___x_208_ = v_reuseFailAlloc_246_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
lean_object* v___x_210_; 
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 1, v___f_200_);
lean_ctor_set(v___x_190_, 0, v___x_208_);
v___x_210_ = v___x_190_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_208_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v___f_200_);
v___x_210_ = v_reuseFailAlloc_245_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_object* v___x_211_; lean_object* v_toApplicative_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_243_; 
v___x_211_ = l_StateRefT_x27_instMonad___redArg(v___x_210_);
v_toApplicative_212_ = lean_ctor_get(v___x_211_, 0);
v_isSharedCheck_243_ = !lean_is_exclusive(v___x_211_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; 
v_unused_244_ = lean_ctor_get(v___x_211_, 1);
lean_dec(v_unused_244_);
v___x_214_ = v___x_211_;
v_isShared_215_ = v_isSharedCheck_243_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_toApplicative_212_);
lean_dec(v___x_211_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_243_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v_toFunctor_216_; lean_object* v_toSeq_217_; lean_object* v_toSeqLeft_218_; lean_object* v_toSeqRight_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_241_; 
v_toFunctor_216_ = lean_ctor_get(v_toApplicative_212_, 0);
v_toSeq_217_ = lean_ctor_get(v_toApplicative_212_, 2);
v_toSeqLeft_218_ = lean_ctor_get(v_toApplicative_212_, 3);
v_toSeqRight_219_ = lean_ctor_get(v_toApplicative_212_, 4);
v_isSharedCheck_241_ = !lean_is_exclusive(v_toApplicative_212_);
if (v_isSharedCheck_241_ == 0)
{
lean_object* v_unused_242_; 
v_unused_242_ = lean_ctor_get(v_toApplicative_212_, 1);
lean_dec(v_unused_242_);
v___x_221_ = v_toApplicative_212_;
v_isShared_222_ = v_isSharedCheck_241_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_toSeqRight_219_);
lean_inc(v_toSeqLeft_218_);
lean_inc(v_toSeq_217_);
lean_inc(v_toFunctor_216_);
lean_dec(v_toApplicative_212_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_241_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___f_223_; lean_object* v___f_224_; lean_object* v___f_225_; lean_object* v___f_226_; lean_object* v___x_227_; lean_object* v___f_228_; lean_object* v___f_229_; lean_object* v___f_230_; lean_object* v___x_232_; 
v___f_223_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__3));
v___f_224_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___closed__4));
lean_inc_ref(v_toFunctor_216_);
v___f_225_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_225_, 0, v_toFunctor_216_);
v___f_226_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_226_, 0, v_toFunctor_216_);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v___f_225_);
lean_ctor_set(v___x_227_, 1, v___f_226_);
v___f_228_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_228_, 0, v_toSeqRight_219_);
v___f_229_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_229_, 0, v_toSeqLeft_218_);
v___f_230_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_230_, 0, v_toSeq_217_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 4, v___f_228_);
lean_ctor_set(v___x_221_, 3, v___f_229_);
lean_ctor_set(v___x_221_, 2, v___f_230_);
lean_ctor_set(v___x_221_, 1, v___f_223_);
lean_ctor_set(v___x_221_, 0, v___x_227_);
v___x_232_ = v___x_221_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v___f_223_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v___f_230_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v___f_229_);
lean_ctor_set(v_reuseFailAlloc_240_, 4, v___f_228_);
v___x_232_ = v_reuseFailAlloc_240_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
lean_object* v___x_234_; 
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 1, v___f_224_);
lean_ctor_set(v___x_214_, 0, v___x_232_);
v___x_234_ = v___x_214_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_232_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v___f_224_);
v___x_234_ = v_reuseFailAlloc_239_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_1497__overap_237_; lean_object* v___x_238_; 
v___x_235_ = lean_box(0);
v___x_236_ = l_instInhabitedOfMonad___redArg(v___x_234_, v___x_235_);
v___x_1497__overap_237_ = lean_panic_fn_borrowed(v___x_236_, v_msg_180_);
lean_dec(v___x_236_);
lean_inc(v___y_184_);
lean_inc_ref(v___y_183_);
lean_inc(v___y_182_);
lean_inc_ref(v___y_181_);
v___x_238_ = lean_apply_5(v___x_1497__overap_237_, v___y_181_, v___y_182_, v___y_183_, v___y_184_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_238_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_238_);
lean_dec_ref(v___x_238_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2___boxed(lean_object* v_msg_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_res_257_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2(v_msg_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_);
v_res_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_257_, 0, _res.v0);
}
lean_dec(v___y_255_);
lean_dec_ref(v___y_254_);
lean_dec(v___y_253_);
lean_dec_ref(v___y_252_);
return v_res_257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1_spec__3(lean_object* v_msgData_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_){
_start:
{
lean_object* v___x_264_; lean_object* v_env_265_; uint8_t v___x_266_; lean_object* v_env_267_; lean_object* v___x_268_; lean_object* v_toCold_269_; lean_object* v_mctx_270_; lean_object* v_lctx_271_; lean_object* v_options_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v_tag_275_; 
v___x_264_ = lean_st_ref_get(v___y_262_);
v_env_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc_ref(v_env_265_);
lean_dec(v___x_264_);
v___x_266_ = 0;
v_env_267_ = l_Lean_Environment_setRecordingDeps(v_env_265_, v___x_266_);
v___x_268_ = lean_st_ref_get(v___y_260_);
v_toCold_269_ = lean_ctor_get(v___y_261_, 0);
v_mctx_270_ = lean_ctor_get(v___x_268_, 0);
lean_inc_ref(v_mctx_270_);
lean_dec(v___x_268_);
v_lctx_271_ = lean_ctor_get(v___y_259_, 2);
v_options_272_ = lean_ctor_get(v_toCold_269_, 2);
lean_inc_ref(v_options_272_);
lean_inc_ref(v_lctx_271_);
v___x_273_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_273_, 0, v_env_267_);
lean_ctor_set(v___x_273_, 1, v_mctx_270_);
lean_ctor_set(v___x_273_, 2, v_lctx_271_);
lean_ctor_set(v___x_273_, 3, v_options_272_);
v___x_274_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
lean_ctor_set(v___x_274_, 1, v_msgData_258_);
v_tag_275_ = 0;
struct lean_results_1 _res = {v___x_274_, v_tag_275_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1_spec__3___boxed(lean_object* v_msgData_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1_spec__3(v_msgData_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
return v_res_282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg(lean_object* v_msg_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_){
_start:
{
lean_object* v_ref_289_; lean_object* v___y_290_; uint8_t v___y_291_; lean_object* v___x_292_; uint8_t v_tag_293_; 
v_ref_289_ = lean_ctor_get(v___y_286_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1_spec__3(v_msg_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_);
v___y_290_ = _res.v0;
v___y_291_ = _res.v1;
}
lean_inc(v_ref_289_);
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v_ref_289_);
lean_ctor_set(v___x_292_, 1, v___y_290_);
v_tag_293_ = 1;
struct lean_results_1 _res = {v___x_292_, v_tag_293_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg___boxed(lean_object* v_msg_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v_res_300_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg(v_msg_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
return v_res_300_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1(void){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_302_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__0));
v___x_303_ = l_Lean_stringToMessageData(v___x_302_);
return v___x_303_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__3(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__2));
v___x_306_ = l_Lean_stringToMessageData(v___x_305_);
return v___x_306_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__7(void){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_310_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__6));
v___x_311_ = lean_unsigned_to_nat(11u);
v___x_312_ = lean_unsigned_to_nat(122u);
v___x_313_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__5));
v___x_314_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__4));
v___x_315_ = l_mkPanicMessageWithDecl(v___x_314_, v___x_313_, v___x_312_, v___x_311_, v___x_310_);
return v___x_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1(lean_object* v_constName_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v___x_331_; lean_object* v_env_332_; uint8_t v___x_333_; lean_object* v___x_334_; 
v___x_331_ = lean_st_ref_get(v___y_320_);
v_env_332_ = lean_ctor_get(v___x_331_, 0);
lean_inc_ref(v_env_332_);
lean_dec(v___x_331_);
v___x_333_ = 0;
v___x_334_ = l_Lean_Environment_findAsync_x3f(v_env_332_, v_constName_316_, v___x_333_);
lean_dec_ref(v_env_332_);
if (lean_obj_tag(v___x_334_) == 1)
{
lean_object* v_val_335_; uint8_t v_kind_336_; 
v_val_335_ = lean_ctor_get(v___x_334_, 0);
lean_inc(v_val_335_);
lean_dec_ref_known(v___x_334_, 1);
v_kind_336_ = lean_ctor_get_uint8(v_val_335_, sizeof(void*)*3);
if (v_kind_336_ == 6)
{
lean_object* v___x_337_; 
v___x_337_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_335_);
if (lean_ptr_tag(v___x_337_) == 6)
{
lean_object* v_val_338_; uint8_t v_tag_339_; 
lean_dec(v_constName_316_);
v_val_338_ = lean_ctor_get(v___x_337_, 0);
lean_inc_ref(v_val_338_);
lean_dec_ref_known(v___x_337_, 1);
v_tag_339_ = 0;
struct lean_results_1 _res = {v_val_338_, v_tag_339_};
return _res;
}
else
{
lean_object* v___x_340_; lean_object* v___y_341_; uint8_t v___y_342_; 
lean_dec_ref(v___x_337_);
v___x_340_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__2(v___x_340_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
v___y_341_ = _res.v0;
v___y_342_ = _res.v1;
}
if (v___y_342_ == 0)
{
if (!lean_is_scalar(v___y_341_))
{
lean_object* v_val_343_; uint8_t v_tag_344_; 
lean_dec(v_constName_316_);
v_val_343_ = lean_ctor_get(v___y_341_, 0);
lean_inc(v_val_343_);
lean_dec_ref_known(v___y_341_, 1);
v_tag_344_ = 0;
struct lean_results_1 _res = {v_val_343_, v_tag_344_};
return _res;
}
else
{
goto v___jp_322_;
}
}
else
{
uint8_t v_tag_345_; 
lean_dec(v_constName_316_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___y_341_, v_tag_345_};
return _res;
}
}
}
else
{
lean_dec(v_val_335_);
goto v___jp_322_;
}
}
else
{
lean_dec(v___x_334_);
goto v___jp_322_;
}
v___jp_322_:
{
lean_object* v___x_323_; uint8_t v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_323_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1);
v___x_324_ = 0;
v___x_325_ = l_Lean_MessageData_ofConstName(v_constName_316_, v___x_324_);
v___x_326_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_323_);
lean_ctor_set(v___x_326_, 1, v___x_325_);
v___x_327_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__3);
v___x_328_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_328_, 0, v___x_326_);
lean_ctor_set(v___x_328_, 1, v___x_327_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg(v___x_328_, v___y_317_, v___y_318_, v___y_319_, v___y_320_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___boxed(lean_object* v_constName_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1(v_constName_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_occursInCtorTypeMask(lean_object* v_ctorName_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v___f_360_; lean_object* v___y_361_; uint8_t v___y_362_; 
v___f_360_ = ((lean_object*)(l_Lean_Meta_occursInCtorTypeMask___closed__0));
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1(v_ctorName_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
if (v___y_362_ == 0)
{
lean_object* v_toConstantVal_363_; lean_object* v_numParams_364_; lean_object* v_numFields_365_; lean_object* v_type_366_; lean_object* v___f_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
v_toConstantVal_363_ = lean_ctor_get(v___y_361_, 0);
lean_inc_ref(v_toConstantVal_363_);
v_numParams_364_ = lean_ctor_get(v___y_361_, 3);
lean_inc(v_numParams_364_);
v_numFields_365_ = lean_ctor_get(v___y_361_, 4);
lean_inc(v_numFields_365_);
lean_dec(v___y_361_);
v_type_366_ = lean_ctor_get(v_toConstantVal_363_, 2);
lean_inc_ref(v_type_366_);
lean_dec_ref(v_toConstantVal_363_);
v___f_367_ = lean_alloc_closure((void*)(l_Lean_Meta_occursInCtorTypeMask___lam__1___boxed), 9, 2);
lean_closure_set(v___f_367_, 0, v_numFields_365_);
lean_closure_set(v___f_367_, 1, v___f_360_);
v___x_368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_368_, 0, v_numParams_364_);
v___x_369_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg(v_type_366_, v___x_368_, v___f_367_, v___x_369_, v___x_369_, v_a_355_, v_a_356_, v_a_357_, v_a_358_);
}
else
{
uint8_t v_tag_372_; 
v_tag_372_ = 1;
struct lean_results_1 _res = {v___y_361_, v_tag_372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_occursInCtorTypeMask___boxed(lean_object* v_ctorName_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l_Lean_Meta_occursInCtorTypeMask(v_ctorName_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
return v_res_379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1(lean_object* v_00_u03b1_380_, lean_object* v_msg_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg(v_msg_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___boxed(lean_object* v_00_u03b1_389_, lean_object* v_msg_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1(v_00_u03b1_389_, v_msg_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
return v_res_396_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg(lean_object* v_msg_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v___f_404_; lean_object* v___x_409__overap_405_; lean_object* v___x_406_; 
v___f_404_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg___closed__0));
v___x_409__overap_405_ = lean_panic_fn_borrowed(v___f_404_, v_msg_398_);
lean_inc(v___y_402_);
lean_inc_ref(v___y_401_);
lean_inc(v___y_400_);
lean_inc_ref(v___y_399_);
v___x_406_ = lean_apply_5(v___x_409__overap_405_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_406_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_406_);
lean_dec_ref(v___x_406_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg___boxed(lean_object* v_msg_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v_res_413_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg(v_msg_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0(lean_object* v_00_u03b1_414_, lean_object* v_msg_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
return l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg(v_msg_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___boxed(lean_object* v_00_u03b1_423_, lean_object* v_msg_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_){
_start:
{
lean_object* v_res_430_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0(v_00_u03b1_423_, v_msg_424_, v___y_425_, v___y_426_, v___y_427_, v___y_428_);
v_res_430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_430_, 0, _res.v0);
}
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
lean_dec(v___y_426_);
lean_dec_ref(v___y_425_);
return v_res_430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___lam__0(lean_object* v_k_431_, lean_object* v_b_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v___x_438_; 
lean_inc(v___y_436_);
lean_inc_ref(v___y_435_);
lean_inc(v___y_434_);
lean_inc_ref(v___y_433_);
v___x_438_ = lean_apply_6(v_k_431_, v_b_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_438_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_438_);
lean_dec_ref(v___x_438_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v_k_439_, lean_object* v_b_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___lam__0(v_k_439_, v_b_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_444_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg(lean_object* v_name_447_, uint8_t v_bi_448_, lean_object* v_type_449_, lean_object* v_k_450_, uint8_t v_kind_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v___f_457_; lean_object* v___y_458_; uint8_t v___y_459_; 
v___f_457_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_457_, 0, v_k_450_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_447_, v_bi_448_, v_type_449_, v___f_457_, v_kind_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v___y_458_ = _res.v0;
v___y_459_ = _res.v1;
}
if (v___y_459_ == 0)
{
uint8_t v_tag_460_; 
v_tag_460_ = 0;
struct lean_results_1 _res = {v___y_458_, v_tag_460_};
return _res;
}
else
{
uint8_t v_tag_461_; 
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_458_, v_tag_461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg___boxed(lean_object* v_name_462_, lean_object* v_bi_463_, lean_object* v_type_464_, lean_object* v_k_465_, lean_object* v_kind_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_){
_start:
{
uint8_t v_bi_boxed_472_; uint8_t v_kind_boxed_473_; lean_object* v_res_474_; 
v_bi_boxed_472_ = lean_unbox(v_bi_463_);
v_kind_boxed_473_ = lean_unbox(v_kind_466_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg(v_name_462_, v_bi_boxed_472_, v_type_464_, v_k_465_, v_kind_boxed_473_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
v_res_474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_474_, 0, _res.v0);
}
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
return v_res_474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___redArg(lean_object* v_name_475_, lean_object* v_type_476_, lean_object* v_k_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
uint8_t v___x_483_; uint8_t v___x_484_; 
v___x_483_ = 0;
v___x_484_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg(v_name_475_, v___x_483_, v_type_476_, v_k_477_, v___x_484_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___redArg___boxed(lean_object* v_name_487_, lean_object* v_type_488_, lean_object* v_k_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
lean_object* v_res_495_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___redArg(v_name_487_, v_type_488_, v_k_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_);
v_res_495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_495_, 0, _res.v0);
}
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___lam__0___boxed(lean_object* v_zs2_496_, lean_object* v_acc_497_, lean_object* v_ctor_498_, lean_object* v_k_499_, lean_object* v_zs_500_, lean_object* v_indices_501_, lean_object* v_tail_502_, lean_object* v_tail_503_, lean_object* v_z_x27_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_){
_start:
{
lean_object* v_res_510_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___lam__0(v_zs2_496_, v_acc_497_, v_ctor_498_, v_k_499_, v_zs_500_, v_indices_501_, v_tail_502_, v_tail_503_, v_z_x27_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_);
v_res_510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_510_, 0, _res.v0);
}
lean_dec(v___y_508_);
lean_dec_ref(v___y_507_);
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
return v_res_510_;
}
}
static lean_object* _init_l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__3(void){
_start:
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_514_ = ((lean_object*)(l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__2));
v___x_515_ = lean_unsigned_to_nat(8u);
v___x_516_ = lean_unsigned_to_nat(91u);
v___x_517_ = ((lean_object*)(l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__1));
v___x_518_ = ((lean_object*)(l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__0));
v___x_519_ = l_mkPanicMessageWithDecl(v___x_518_, v___x_517_, v___x_516_, v___x_515_, v___x_514_);
return v___x_519_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg(lean_object* v_ctor_521_, lean_object* v_k_522_, lean_object* v_zs_523_, lean_object* v_indices_524_, lean_object* v_zs2_525_, lean_object* v_mask_526_, lean_object* v_todo_527_, lean_object* v_acc_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
if (lean_obj_tag(v_mask_526_) == 1)
{
lean_object* v_head_534_; uint8_t v___x_535_; 
v_head_534_ = lean_ctor_get(v_mask_526_, 0);
v___x_535_ = lean_unbox(v_head_534_);
if (v___x_535_ == 0)
{
if (lean_obj_tag(v_todo_527_) == 1)
{
lean_object* v_tail_536_; lean_object* v_tail_537_; lean_object* v___f_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v_tail_536_ = lean_ctor_get(v_mask_526_, 1);
lean_inc(v_tail_536_);
lean_dec_ref_known(v_mask_526_, 2);
v_tail_537_ = lean_ctor_get(v_todo_527_, 1);
lean_inc(v_tail_537_);
lean_dec_ref_known(v_todo_527_, 2);
lean_inc_ref(v_ctor_521_);
lean_inc_ref(v_zs2_525_);
v___f_538_ = lean_alloc_closure((void*)(l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___lam__0___boxed), 14, 8);
lean_closure_set(v___f_538_, 0, v_zs2_525_);
lean_closure_set(v___f_538_, 1, v_acc_528_);
lean_closure_set(v___f_538_, 2, v_ctor_521_);
lean_closure_set(v___f_538_, 3, v_k_522_);
lean_closure_set(v___f_538_, 4, v_zs_523_);
lean_closure_set(v___f_538_, 5, v_indices_524_);
lean_closure_set(v___f_538_, 6, v_tail_536_);
lean_closure_set(v___f_538_, 7, v_tail_537_);
v___x_539_ = l_Lean_mkAppN(v_ctor_521_, v_zs2_525_);
lean_dec_ref(v_zs2_525_);
v___x_540_ = lean_infer_type(v___x_539_, v_a_529_, v_a_530_, v_a_531_, v_a_532_);
if (lean_ptr_tag(v___x_540_) == 0)
{
lean_object* v_a_541_; lean_object* v___y_542_; uint8_t v___y_543_; 
v_a_541_ = lean_ctor_get(v___x_540_, 0);
lean_inc(v_a_541_);
lean_dec_ref_known(v___x_540_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_541_, v_a_529_, v_a_530_, v_a_531_, v_a_532_);
v___y_542_ = _res.v0;
v___y_543_ = _res.v1;
}
if (v___y_543_ == 0)
{
uint8_t v___x_544_; 
v___x_544_ = l_Lean_Expr_isForall(v___y_542_);
if (v___x_544_ == 0)
{
lean_object* v___x_545_; 
lean_dec(v___y_542_);
lean_dec_ref(v___f_538_);
v___x_545_ = lean_obj_once(&l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__3, &l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__3_once, _init_l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__3);
return l_panic___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__0___redArg(v___x_545_, v_a_529_, v_a_530_, v_a_531_, v_a_532_);
}
else
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_548_ = l_Lean_Expr_bindingName_x21(v___y_542_);
v___x_549_ = ((lean_object*)(l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___closed__4));
v___x_550_ = lean_name_append_after(v___x_548_, v___x_549_);
v___x_551_ = l_Lean_Expr_bindingDomain_x21(v___y_542_);
lean_dec(v___y_542_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___redArg(v___x_550_, v___x_551_, v___f_538_, v_a_529_, v_a_530_, v_a_531_, v_a_532_);
}
}
else
{
uint8_t v_tag_554_; 
lean_dec_ref(v___f_538_);
v_tag_554_ = 1;
struct lean_results_1 _res = {v___y_542_, v_tag_554_};
return _res;
}
}
else
{
lean_object* v_a_555_; uint8_t v_tag_556_; 
lean_dec_ref(v___f_538_);
v_a_555_ = lean_ctor_get(v___x_540_, 0);
lean_inc(v_a_555_);
lean_dec_ref_known(v___x_540_, 1);
v_tag_556_ = 1;
struct lean_results_1 _res = {v_a_555_, v_tag_556_};
return _res;
}
}
else
{
lean_object* v___x_557_; 
lean_dec_ref_known(v_mask_526_, 2);
lean_dec(v_todo_527_);
lean_dec_ref(v_ctor_521_);
lean_inc(v_a_532_);
lean_inc_ref(v_a_531_);
lean_inc(v_a_530_);
lean_inc_ref(v_a_529_);
v___x_557_ = lean_apply_9(v_k_522_, v_acc_528_, v_indices_524_, v_zs_523_, v_zs2_525_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_557_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_557_);
lean_dec_ref(v___x_557_);
return _res;
}
}
else
{
if (lean_obj_tag(v_todo_527_) == 1)
{
lean_object* v_tail_558_; lean_object* v_head_559_; lean_object* v_tail_560_; lean_object* v___x_561_; 
v_tail_558_ = lean_ctor_get(v_mask_526_, 1);
lean_inc(v_tail_558_);
lean_dec_ref_known(v_mask_526_, 2);
v_head_559_ = lean_ctor_get(v_todo_527_, 0);
lean_inc(v_head_559_);
v_tail_560_ = lean_ctor_get(v_todo_527_, 1);
lean_inc(v_tail_560_);
lean_dec_ref_known(v_todo_527_, 2);
v___x_561_ = lean_array_push(v_zs2_525_, v_head_559_);
v_zs2_525_ = v___x_561_;
v_mask_526_ = v_tail_558_;
v_todo_527_ = v_tail_560_;
goto _start;
}
else
{
lean_object* v___x_564_; 
lean_dec_ref_known(v_mask_526_, 2);
lean_dec(v_todo_527_);
lean_dec_ref(v_ctor_521_);
lean_inc(v_a_532_);
lean_inc_ref(v_a_531_);
lean_inc(v_a_530_);
lean_inc_ref(v_a_529_);
v___x_564_ = lean_apply_9(v_k_522_, v_acc_528_, v_indices_524_, v_zs_523_, v_zs2_525_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_564_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_564_);
lean_dec_ref(v___x_564_);
return _res;
}
}
}
else
{
lean_object* v___x_565_; 
lean_dec(v_todo_527_);
lean_dec(v_mask_526_);
lean_dec_ref(v_ctor_521_);
lean_inc(v_a_532_);
lean_inc_ref(v_a_531_);
lean_inc(v_a_530_);
lean_inc_ref(v_a_529_);
v___x_565_ = lean_apply_9(v_k_522_, v_acc_528_, v_indices_524_, v_zs_523_, v_zs2_525_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_565_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_565_);
lean_dec_ref(v___x_565_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___lam__0(lean_object* v_zs2_566_, lean_object* v_acc_567_, lean_object* v_ctor_568_, lean_object* v_k_569_, lean_object* v_zs_570_, lean_object* v_indices_571_, lean_object* v_tail_572_, lean_object* v_tail_573_, lean_object* v_z_x27_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; 
lean_inc_ref(v_z_x27_574_);
v___x_580_ = lean_array_push(v_zs2_566_, v_z_x27_574_);
v___x_581_ = lean_array_push(v_acc_567_, v_z_x27_574_);
return l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg(v_ctor_568_, v_k_569_, v_zs_570_, v_indices_571_, v___x_580_, v_tail_572_, v_tail_573_, v___x_581_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg___boxed(lean_object* v_ctor_584_, lean_object* v_k_585_, lean_object* v_zs_586_, lean_object* v_indices_587_, lean_object* v_zs2_588_, lean_object* v_mask_589_, lean_object* v_todo_590_, lean_object* v_acc_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v_res_597_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg(v_ctor_584_, v_k_585_, v_zs_586_, v_indices_587_, v_zs2_588_, v_mask_589_, v_todo_590_, v_acc_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
v_res_597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_597_, 0, _res.v0);
}
lean_dec(v_a_595_);
lean_dec_ref(v_a_594_);
lean_dec(v_a_593_);
lean_dec_ref(v_a_592_);
return v_res_597_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go(lean_object* v_00_u03b1_598_, lean_object* v_ctor_599_, lean_object* v_k_600_, lean_object* v_zs_601_, lean_object* v_indices_602_, lean_object* v_zs2_603_, lean_object* v_mask_604_, lean_object* v_todo_605_, lean_object* v_acc_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_){
_start:
{
return l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg(v_ctor_599_, v_k_600_, v_zs_601_, v_indices_602_, v_zs2_603_, v_mask_604_, v_todo_605_, v_acc_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___boxed(lean_object* v_00_u03b1_614_, lean_object* v_ctor_615_, lean_object* v_k_616_, lean_object* v_zs_617_, lean_object* v_indices_618_, lean_object* v_zs2_619_, lean_object* v_mask_620_, lean_object* v_todo_621_, lean_object* v_acc_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
lean_object* v_res_628_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go(v_00_u03b1_614_, v_ctor_615_, v_k_616_, v_zs_617_, v_indices_618_, v_zs2_619_, v_mask_620_, v_todo_621_, v_acc_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_);
v_res_628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_628_, 0, _res.v0);
}
lean_dec(v_a_626_);
lean_dec_ref(v_a_625_);
lean_dec(v_a_624_);
lean_dec_ref(v_a_623_);
return v_res_628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1(lean_object* v_00_u03b1_629_, lean_object* v_name_630_, uint8_t v_bi_631_, lean_object* v_type_632_, lean_object* v_k_633_, uint8_t v_kind_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___redArg(v_name_630_, v_bi_631_, v_type_632_, v_k_633_, v_kind_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1___boxed(lean_object* v_00_u03b1_642_, lean_object* v_name_643_, lean_object* v_bi_644_, lean_object* v_type_645_, lean_object* v_k_646_, lean_object* v_kind_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
uint8_t v_bi_boxed_653_; uint8_t v_kind_boxed_654_; lean_object* v_res_655_; 
v_bi_boxed_653_ = lean_unbox(v_bi_644_);
v_kind_boxed_654_ = lean_unbox(v_kind_647_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1_spec__1(v_00_u03b1_642_, v_name_643_, v_bi_boxed_653_, v_type_645_, v_k_646_, v_kind_boxed_654_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v_res_655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_655_, 0, _res.v0);
}
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
return v_res_655_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1(lean_object* v_00_u03b1_656_, lean_object* v_name_657_, lean_object* v_type_658_, lean_object* v_k_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___redArg(v_name_657_, v_type_658_, v_k_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1___boxed(lean_object* v_00_u03b1_667_, lean_object* v_name_668_, lean_object* v_type_669_, lean_object* v_k_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go_spec__1(v_00_u03b1_667_, v_name_668_, v_type_669_, v_k_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
return v_res_676_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1___closed__0(void){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = l_Array_instInhabited___redArg();
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1(lean_object* v_msg_678_){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_679_ = lean_obj_once(&l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1___closed__0, &l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1___closed__0);
v___x_680_ = lean_panic_fn_borrowed(v___x_679_, v_msg_678_);
return v___x_680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___redArg(lean_object* v_type_681_, lean_object* v_k_682_, uint8_t v_cleanupAnnotations_683_, uint8_t v_whnfType_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
lean_object* v___f_690_; lean_object* v___y_691_; uint8_t v___y_692_; 
v___f_690_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_occursInCtorTypeMask_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_690_, 0, v_k_682_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_681_, v___f_690_, v_cleanupAnnotations_683_, v_whnfType_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
if (v___y_692_ == 0)
{
uint8_t v_tag_693_; 
v_tag_693_ = 0;
struct lean_results_1 _res = {v___y_691_, v_tag_693_};
return _res;
}
else
{
uint8_t v_tag_694_; 
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_691_, v_tag_694_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___redArg___boxed(lean_object* v_type_695_, lean_object* v_k_696_, lean_object* v_cleanupAnnotations_697_, lean_object* v_whnfType_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_704_; uint8_t v_whnfType_boxed_705_; lean_object* v_res_706_; 
v_cleanupAnnotations_boxed_704_ = lean_unbox(v_cleanupAnnotations_697_);
v_whnfType_boxed_705_ = lean_unbox(v_whnfType_698_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___redArg(v_type_695_, v_k_696_, v_cleanupAnnotations_boxed_704_, v_whnfType_boxed_705_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
v_res_706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_706_, 0, _res.v0);
}
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
return v_res_706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2(lean_object* v_00_u03b1_707_, lean_object* v_type_708_, lean_object* v_k_709_, uint8_t v_cleanupAnnotations_710_, uint8_t v_whnfType_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___redArg(v_type_708_, v_k_709_, v_cleanupAnnotations_710_, v_whnfType_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___boxed(lean_object* v_00_u03b1_719_, lean_object* v_type_720_, lean_object* v_k_721_, lean_object* v_cleanupAnnotations_722_, lean_object* v_whnfType_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_729_; uint8_t v_whnfType_boxed_730_; lean_object* v_res_731_; 
v_cleanupAnnotations_boxed_729_ = lean_unbox(v_cleanupAnnotations_722_);
v_whnfType_boxed_730_ = lean_unbox(v_whnfType_723_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2(v_00_u03b1_719_, v_type_720_, v_k_721_, v_cleanupAnnotations_boxed_729_, v_whnfType_boxed_730_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v_res_731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_731_, 0, _res.v0);
}
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
return v_res_731_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__1(void){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__0));
v___x_734_ = l_Lean_stringToMessageData(v___x_733_);
return v___x_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0(lean_object* v_constName_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
lean_object* v___x_741_; lean_object* v_env_742_; lean_object* v___x_743_; 
v___x_741_ = lean_st_ref_get(v___y_739_);
v_env_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref(v_env_742_);
lean_dec(v___x_741_);
v___x_743_ = l_Lean_isInductiveCore_x3f(v_env_742_, v_constName_735_);
lean_dec_ref(v_env_742_);
if (!lean_is_scalar(v___x_743_))
{
lean_object* v_val_752_; uint8_t v_tag_753_; 
lean_dec(v_constName_735_);
v_val_752_ = lean_ctor_get(v___x_743_, 0);
lean_inc(v_val_752_);
lean_dec_ref_known(v___x_743_, 1);
v_tag_753_ = 0;
struct lean_results_1 _res = {v_val_752_, v_tag_753_};
return _res;
}
else
{
lean_object* v___x_744_; uint8_t v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_744_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1___closed__1);
v___x_745_ = 0;
v___x_746_ = l_Lean_MessageData_ofConstName(v_constName_735_, v___x_745_);
v___x_747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_744_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
v___x_748_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___closed__1);
v___x_749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_749_, 0, v___x_747_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00Lean_Meta_occursInCtorTypeMask_spec__1_spec__1___redArg(v___x_749_, v___y_736_, v___y_737_, v___y_738_, v___y_739_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0___boxed(lean_object* v_constName_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_){
_start:
{
lean_object* v_res_760_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0(v_constName_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_);
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
lean_dec(v___y_758_);
lean_dec_ref(v___y_757_);
lean_dec(v___y_756_);
lean_dec_ref(v___y_755_);
return v_res_760_;
}
}
static lean_object* _init_l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = lean_cstr_to_nat("18446744073709551616");
return v___x_763_;
}
}
static lean_object* _init_l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_767_ = ((lean_object*)(l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__4));
v___x_768_ = lean_unsigned_to_nat(4u);
v___x_769_ = lean_unsigned_to_nat(1290u);
v___x_770_ = ((lean_object*)(l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__3));
v___x_771_ = ((lean_object*)(l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__2));
v___x_772_ = l_mkPanicMessageWithDecl(v___x_771_, v___x_770_, v___x_769_, v___x_768_, v___x_767_);
return v___x_772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withSharedCtorIndices___redArg___lam__0(lean_object* v_ctor_773_, lean_object* v_k_774_, lean_object* v_zs_775_, lean_object* v_ctorRet_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
lean_object* v___x_782_; 
v___x_782_ = lean_whnf(v_ctorRet_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
if (lean_ptr_tag(v___x_782_) == 0)
{
lean_object* v_a_783_; lean_object* v___y_784_; uint8_t v___y_785_; 
v_a_783_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_a_783_);
lean_dec_ref_known(v___x_782_, 1);
{
struct lean_results_1 _res = l_Lean_Core_betaReduce(v_a_783_, v___y_779_, v___y_780_);
v___y_784_ = _res.v0;
v___y_785_ = _res.v1;
}
if (v___y_785_ == 0)
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___y_788_; uint8_t v___y_789_; 
v___x_786_ = l_Lean_Expr_getAppFn(v___y_784_);
v___x_787_ = l_Lean_Expr_constName_x21(v___x_786_);
lean_dec_ref(v___x_786_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_withSharedCtorIndices_spec__0(v___x_787_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
lean_object* v___y_791_; lean_object* v_numIndices_802_; lean_object* v___x_803_; uint8_t v___x_804_; 
v_numIndices_802_ = lean_ctor_get(v___y_788_, 2);
lean_inc(v_numIndices_802_);
lean_dec(v___y_788_);
v___x_803_ = lean_unsigned_to_nat(0u);
v___x_804_ = lean_nat_dec_eq(v_numIndices_802_, v___x_803_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; uint8_t v___x_806_; 
v___x_805_ = lean_obj_once(&l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__1, &l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__1);
v___x_806_ = lean_nat_dec_lt(v_numIndices_802_, v___x_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; 
lean_dec(v_numIndices_802_);
lean_dec(v___y_784_);
v___x_807_ = lean_obj_once(&l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__5, &l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__5_once, _init_l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__5);
v___x_808_ = l_panic___at___00Lean_Meta_withSharedCtorIndices_spec__1(v___x_807_);
v___y_791_ = v___x_808_;
goto v___jp_790_;
}
else
{
uint64_t v_n_809_; lean_object* v___x_810_; 
v_n_809_ = lean_uint64_of_nat(v_numIndices_802_);
lean_dec(v_numIndices_802_);
v___x_810_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_809_, v_n_809_, v___y_784_);
lean_dec(v___y_784_);
v___y_791_ = v___x_810_;
goto v___jp_790_;
}
}
else
{
lean_object* v___x_811_; 
lean_dec(v_numIndices_802_);
lean_dec(v___y_784_);
v___x_811_ = ((lean_object*)(l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__0));
v___y_791_ = v___x_811_;
goto v___jp_790_;
}
v___jp_790_:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
v___x_792_ = l_Lean_Expr_getAppFn(v_ctor_773_);
v___x_793_ = l_Lean_Expr_constName_x21(v___x_792_);
lean_dec_ref(v___x_792_);
{
struct lean_results_1 _res = l_Lean_Meta_occursInCtorTypeMask(v___x_793_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_796_ = ((lean_object*)(l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___closed__0));
v___x_797_ = lean_array_to_list(v___y_794_);
lean_inc_ref_n(v_zs_775_, 2);
v___x_798_ = lean_array_to_list(v_zs_775_);
return l___private_Lean_Meta_SameCtorUtils_0__Lean_Meta_withSharedCtorIndices_go___redArg(v_ctor_773_, v_k_774_, v_zs_775_, v___y_791_, v___x_796_, v___x_797_, v___x_798_, v_zs_775_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
}
else
{
uint8_t v_tag_801_; 
lean_dec_ref(v___y_791_);
lean_dec_ref(v_zs_775_);
lean_dec_ref(v_k_774_);
lean_dec_ref(v_ctor_773_);
v_tag_801_ = 1;
struct lean_results_1 _res = {v___y_794_, v_tag_801_};
return _res;
}
}
}
else
{
uint8_t v_tag_812_; 
lean_dec(v___y_784_);
lean_dec_ref(v_zs_775_);
lean_dec_ref(v_k_774_);
lean_dec_ref(v_ctor_773_);
v_tag_812_ = 1;
struct lean_results_1 _res = {v___y_788_, v_tag_812_};
return _res;
}
}
else
{
uint8_t v_tag_813_; 
lean_dec_ref(v_zs_775_);
lean_dec_ref(v_k_774_);
lean_dec_ref(v_ctor_773_);
v_tag_813_ = 1;
struct lean_results_1 _res = {v___y_784_, v_tag_813_};
return _res;
}
}
else
{
lean_object* v_a_814_; uint8_t v_tag_815_; 
lean_dec_ref(v_zs_775_);
lean_dec_ref(v_k_774_);
lean_dec_ref(v_ctor_773_);
v_a_814_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_a_814_);
lean_dec_ref_known(v___x_782_, 1);
v_tag_815_ = 1;
struct lean_results_1 _res = {v_a_814_, v_tag_815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___boxed(lean_object* v_ctor_816_, lean_object* v_k_817_, lean_object* v_zs_818_, lean_object* v_ctorRet_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
lean_object* v_res_825_; 
{
struct lean_results_1 _res = l_Lean_Meta_withSharedCtorIndices___redArg___lam__0(v_ctor_816_, v_k_817_, v_zs_818_, v_ctorRet_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
v_res_825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_825_, 0, _res.v0);
}
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
return v_res_825_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withSharedCtorIndices___redArg(lean_object* v_ctor_826_, lean_object* v_k_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_){
_start:
{
lean_object* v___f_833_; lean_object* v___x_834_; 
lean_inc_ref(v_ctor_826_);
v___f_833_ = lean_alloc_closure((void*)(l_Lean_Meta_withSharedCtorIndices___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_833_, 0, v_ctor_826_);
lean_closure_set(v___f_833_, 1, v_k_827_);
v___x_834_ = lean_infer_type(v_ctor_826_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
if (lean_ptr_tag(v___x_834_) == 0)
{
lean_object* v_a_835_; uint8_t v___x_836_; 
v_a_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_a_835_);
lean_dec_ref_known(v___x_834_, 1);
v___x_836_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_withSharedCtorIndices_spec__2___redArg(v_a_835_, v___f_833_, v___x_836_, v___x_836_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
}
else
{
lean_object* v_a_839_; uint8_t v_tag_840_; 
lean_dec_ref(v___f_833_);
v_a_839_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_a_839_);
lean_dec_ref_known(v___x_834_, 1);
v_tag_840_ = 1;
struct lean_results_1 _res = {v_a_839_, v_tag_840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withSharedCtorIndices___redArg___boxed(lean_object* v_ctor_841_, lean_object* v_k_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_){
_start:
{
lean_object* v_res_848_; 
{
struct lean_results_1 _res = l_Lean_Meta_withSharedCtorIndices___redArg(v_ctor_841_, v_k_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_);
v_res_848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_848_, 0, _res.v0);
}
lean_dec(v_a_846_);
lean_dec_ref(v_a_845_);
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
return v_res_848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withSharedCtorIndices(lean_object* v_00_u03b1_849_, lean_object* v_ctor_850_, lean_object* v_k_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
return l_Lean_Meta_withSharedCtorIndices___redArg(v_ctor_850_, v_k_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withSharedCtorIndices___boxed(lean_object* v_00_u03b1_859_, lean_object* v_ctor_860_, lean_object* v_k_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
lean_object* v_res_867_; 
{
struct lean_results_1 _res = l_Lean_Meta_withSharedCtorIndices(v_00_u03b1_859_, v_ctor_860_, v_k_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_);
v_res_867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_867_, 0, _res.v0);
}
lean_dec(v_a_865_);
lean_dec_ref(v_a_864_);
lean_dec(v_a_863_);
lean_dec_ref(v_a_862_);
return v_res_867_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_SameCtorUtils(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_SameCtorUtils(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_SameCtorUtils(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SameCtorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_SameCtorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_SameCtorUtils(builtin);
}
#ifdef __cplusplus
}
#endif
