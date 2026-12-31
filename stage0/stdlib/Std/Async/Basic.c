// Lean compiler output
// Module: Std.Async.Basic
// Imports: public import Init.System.Promise public import Init.While public import Init.Data.Range.Basic public import Init.Data.Range.Polymorphic.PRange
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
lean_object* l_Except_pure___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_Promise_result_x21___redArg(lean_object*);
lean_object* lean_task_map(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_io_get_task_state(lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_io_promise_new();
lean_object* lean_io_promise_resolve(lean_object*, lean_object*);
lean_object* l_BaseIO_chainTask___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_task_pure(lean_object*);
lean_object* lean_io_bind_task(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_liftM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Function_comp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* lean_task_bind(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_instMonadBaseIO___aux__5___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Function_const___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_MonadExcept_orElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_promise_result_opt(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Functor_mapRev___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_map_task(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0 = (const lean_object*)&l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateRefT_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateRefT_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateRefT_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateRefT_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___closed__0 = (const lean_object*)&l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_pure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_pure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_map___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_bindEIO___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_bindEIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_block___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_block(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ETask_ofPurePromise___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_pure___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_ETask_ofPurePromise___redArg___closed__0 = (const lean_object*)&l_Std_Async_ETask_ofPurePromise___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_ETask_getState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_getState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_ETask_getState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_getState___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ETask_instFunctor___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ETask_instFunctor___redArg___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ETask_instFunctor___redArg___closed__0 = (const lean_object*)&l_Std_Async_ETask_instFunctor___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_ETask_instFunctor___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ETask_instFunctor___redArg___lam__0, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_ETask_instFunctor___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_ETask_instFunctor___redArg___closed__1 = (const lean_object*)&l_Std_Async_ETask_instFunctor___redArg___closed__1_value;
static const lean_ctor_object l_Std_Async_ETask_instFunctor___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_ETask_instFunctor___redArg___closed__0_value),((lean_object*)&l_Std_Async_ETask_instFunctor___redArg___closed__1_value)}};
static const lean_object* l_Std_Async_ETask_instFunctor___redArg___closed__2 = (const lean_object*)&l_Std_Async_ETask_instFunctor___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg();
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_ETask_instFunctor___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_ETask_instFunctor___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_instMonad___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ETask_instMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ETask_instMonad___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ETask_instMonad___redArg___closed__0 = (const lean_object*)&l_Std_Async_ETask_instMonad___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_ETask_instMonad___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ETask_instMonad___redArg___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ETask_instMonad___redArg___closed__1 = (const lean_object*)&l_Std_Async_ETask_instMonad___redArg___closed__1_value;
static const lean_closure_object l_Std_Async_ETask_instMonad___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ETask_instMonad___redArg___lam__5, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ETask_instMonad___redArg___closed__2 = (const lean_object*)&l_Std_Async_ETask_instMonad___redArg___closed__2_value;
static const lean_closure_object l_Std_Async_ETask_instMonad___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ETask_instMonad___redArg___lam__7, .m_arity = 6, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_Async_ETask_instMonad___redArg___closed__0_value),((lean_object*)&l_Std_Async_ETask_instMonad___redArg___closed__2_value)} };
static const lean_object* l_Std_Async_ETask_instMonad___redArg___closed__3 = (const lean_object*)&l_Std_Async_ETask_instMonad___redArg___closed__3_value;
static const lean_closure_object l_Std_Async_ETask_instMonad___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_ETask_instMonad___redArg___lam__9, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_ETask_instMonad___redArg___closed__4 = (const lean_object*)&l_Std_Async_ETask_instMonad___redArg___closed__4_value;
static lean_once_cell_t l_Std_Async_ETask_instMonad___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_ETask_instMonad___redArg___closed__5;
static lean_once_cell_t l_Std_Async_ETask_instMonad___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_ETask_instMonad___redArg___closed__6;
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg();
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_ETask_instMonad___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_ETask_instMonad___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_pure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_pure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_map___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_block___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_block(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_ofPromise___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_AsyncTask_getState___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_getState___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Async_AsyncTask_getState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_getState___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_pure_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_pure_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ofTask_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ofTask_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_toTask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_toTask(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_get___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask___redArg___lam__0(lean_object*);
static const lean_closure_object l_Std_Async_MaybeTask_joinTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_joinTask___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_MaybeTask_joinTask___redArg___closed__0 = (const lean_object*)&l_Std_Async_MaybeTask_joinTask___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instFunctor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instFunctor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_MaybeTask_instFunctor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_instFunctor___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_MaybeTask_instFunctor___closed__0 = (const lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__0_value;
static const lean_closure_object l_Std_Async_MaybeTask_instFunctor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_instFunctor___lam__1, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__0_value)} };
static const lean_object* l_Std_Async_MaybeTask_instFunctor___closed__1 = (const lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__1_value;
static const lean_ctor_object l_Std_Async_MaybeTask_instFunctor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__0_value),((lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__1_value)}};
static const lean_object* l_Std_Async_MaybeTask_instFunctor___closed__2 = (const lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Async_MaybeTask_instFunctor = (const lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__10(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_MaybeTask_instMonad___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_instMonad___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_MaybeTask_instMonad___closed__0 = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__0_value;
static const lean_closure_object l_Std_Async_MaybeTask_instMonad___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_MaybeTask_instMonad___closed__1 = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__1_value;
static const lean_closure_object l_Std_Async_MaybeTask_instMonad___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_instMonad___lam__5, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_MaybeTask_instMonad___closed__2 = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__2_value;
static const lean_closure_object l_Std_Async_MaybeTask_instMonad___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_instMonad___lam__7, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__2_value)} };
static const lean_object* l_Std_Async_MaybeTask_instMonad___closed__3 = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__3_value;
static const lean_closure_object l_Std_Async_MaybeTask_instMonad___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_MaybeTask_instMonad___lam__10, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_MaybeTask_instMonad___closed__4 = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__4_value;
static const lean_ctor_object l_Std_Async_MaybeTask_instMonad___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_MaybeTask_instFunctor___closed__2_value),((lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__0_value),((lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__1_value),((lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__3_value),((lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__4_value)}};
static const lean_object* l_Std_Async_MaybeTask_instMonad___closed__5 = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__5_value;
static const lean_ctor_object l_Std_Async_MaybeTask_instMonad___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__5_value),((lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__2_value)}};
static const lean_object* l_Std_Async_MaybeTask_instMonad___closed__6 = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__6_value;
LEAN_EXPORT const lean_object* l_Std_Async_MaybeTask_instMonad = (const lean_object*)&l_Std_Async_MaybeTask_instMonad___closed__6_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_instFunctor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instFunctor___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instFunctor___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__0_value;
static const lean_closure_object l_Std_Async_BaseAsync_instFunctor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instFunctor___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__0_value)} };
static const lean_object* l_Std_Async_BaseAsync_instFunctor___closed__1 = (const lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__1_value;
static const lean_ctor_object l_Std_Async_BaseAsync_instFunctor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__0_value),((lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__1_value)}};
static const lean_object* l_Std_Async_BaseAsync_instFunctor___closed__2 = (const lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Async_BaseAsync_instFunctor = (const lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_instMonad___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instMonad___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instMonad___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__0_value;
static const lean_closure_object l_Std_Async_BaseAsync_instMonad___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instMonad___lam__2___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instMonad___closed__1 = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__1_value;
static const lean_closure_object l_Std_Async_BaseAsync_instMonad___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instMonad___lam__5___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__1_value)} };
static const lean_object* l_Std_Async_BaseAsync_instMonad___closed__2 = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__2_value;
static const lean_closure_object l_Std_Async_BaseAsync_instMonad___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instMonad___lam__7___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instMonad___closed__3 = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__3_value;
static const lean_closure_object l_Std_Async_BaseAsync_instMonad___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_pure___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instMonad___closed__4 = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__4_value;
static const lean_ctor_object l_Std_Async_BaseAsync_instMonad___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_instFunctor___closed__2_value),((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__4_value),((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__0_value),((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__2_value),((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__3_value)}};
static const lean_object* l_Std_Async_BaseAsync_instMonad___closed__5 = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__5_value;
static const lean_ctor_object l_Std_Async_BaseAsync_instMonad___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__5_value),((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__1_value)}};
static const lean_object* l_Std_Async_BaseAsync_instMonad___closed__6 = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__6_value;
LEAN_EXPORT const lean_object* l_Std_Async_BaseAsync_instMonad = (const lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__6_value;
static const lean_closure_object l_Std_Async_BaseAsync_instMonadLiftBaseIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_lift___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instMonadLiftBaseIO___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_instMonadLiftBaseIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_BaseAsync_instMonadLiftBaseIO = (const lean_object*)&l_Std_Async_BaseAsync_instMonadLiftBaseIO___closed__0_value;
static const lean_closure_object l_Std_Async_BaseAsync_instMonadAwaitTask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_await___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instMonadAwaitTask___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_instMonadAwaitTask___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_BaseAsync_instMonadAwaitTask = (const lean_object*)&l_Std_Async_BaseAsync_instMonadAwaitTask___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_instMonadAsyncTask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_MaybeTask_joinTask___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_instMonadAsyncTask___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask = (const lean_object*)&l_Std_Async_BaseAsync_instMonadAsyncTask___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instInhabited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_instMonadFinally___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_instMonadFinally___lam__2___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_instMonadFinally___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_instMonadFinally___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_BaseAsync_instMonadFinally = (const lean_object*)&l_Std_Async_BaseAsync_instMonadFinally___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_race___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_race___redArg___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_race___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_await___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_concurrentlyAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_instMonad___closed__6_value)} };
static const lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_concurrentlyAll___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "BaseAsync.raceAll requires at least one computation"};
static const lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__1 = (const lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__1_value;
static const lean_ctor_object l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__1_value)}};
static const lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__2 = (const lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__2_value;
static const lean_ctor_object l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__2_value)}};
static const lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__3 = (const lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_BaseAsync_raceAll___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__4___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___lam__4___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_BaseAsync_raceAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_BaseAsync_raceAll___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_BaseAsync_raceAll___redArg___closed__0 = (const lean_object*)&l_Std_Async_BaseAsync_raceAll___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_toEIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_toEIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_wait___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_wait(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___lam__0(lean_object*);
static const lean_closure_object l_Std_Async_EAsync_asTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_asTask___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_asTask___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_asTask___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_asTask___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_asTask(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_block___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_block(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instFunctor___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instFunctor___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instFunctor___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instFunctor___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_EAsync_instFunctor___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instFunctor___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_EAsync_instFunctor___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instFunctor___redArg___closed__1 = (const lean_object*)&l_Std_Async_EAsync_instFunctor___redArg___closed__1_value;
static const lean_ctor_object l_Std_Async_EAsync_instFunctor___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_EAsync_instFunctor___redArg___closed__0_value),((lean_object*)&l_Std_Async_EAsync_instFunctor___redArg___closed__1_value)}};
static const lean_object* l_Std_Async_EAsync_instFunctor___redArg___closed__2 = (const lean_object*)&l_Std_Async_EAsync_instFunctor___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instFunctor___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instFunctor___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonad___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonad___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonad___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_EAsync_instMonad___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonad___redArg___lam__2___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonad___redArg___closed__1 = (const lean_object*)&l_Std_Async_EAsync_instMonad___redArg___closed__1_value;
static const lean_closure_object l_Std_Async_EAsync_instMonad___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonad___redArg___lam__5___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_EAsync_instMonad___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instMonad___redArg___closed__2 = (const lean_object*)&l_Std_Async_EAsync_instMonad___redArg___closed__2_value;
static const lean_closure_object l_Std_Async_EAsync_instMonad___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonad___redArg___lam__7___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonad___redArg___closed__3 = (const lean_object*)&l_Std_Async_EAsync_instMonad___redArg___closed__3_value;
static lean_once_cell_t l_Std_Async_EAsync_instMonad___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonad___redArg___closed__4;
static const lean_closure_object l_Std_Async_EAsync_instMonad___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_bind___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_EAsync_instMonad___redArg___closed__5 = (const lean_object*)&l_Std_Async_EAsync_instMonad___redArg___closed__5_value;
static lean_once_cell_t l_Std_Async_EAsync_instMonad___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonad___redArg___closed__6;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instMonad___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonad___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad(lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadLiftEIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_lift___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_EAsync_instMonadLiftEIO___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadLiftEIO___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadExcept___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadExcept___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadExcept___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_EAsync_instMonadExcept___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_throw___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___closed__1 = (const lean_object*)&l_Std_Async_EAsync_instMonadExcept___redArg___closed__1_value;
static const lean_ctor_object l_Std_Async_EAsync_instMonadExcept___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_EAsync_instMonadExcept___redArg___closed__1_value),((lean_object*)&l_Std_Async_EAsync_instMonadExcept___redArg___closed__0_value)}};
static const lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___closed__2 = (const lean_object*)&l_Std_Async_EAsync_instMonadExcept___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instMonadExcept___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonadExcept___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept(lean_object*);
static const lean_ctor_object l_Std_Async_EAsync_instMonadExceptOf___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_EAsync_instMonadExcept___redArg___closed__1_value),((lean_object*)&l_Std_Async_EAsync_instMonadExcept___redArg___closed__0_value)}};
static const lean_object* l_Std_Async_EAsync_instMonadExceptOf___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadExceptOf___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instMonadExceptOf___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonadExceptOf___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadFinally___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadFinally___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instOrElse___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instOrElse___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instOrElse___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instOrElse___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instInhabited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instInhabited(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadAwaitETask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadAwaitETask___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadAwaitTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadAwaitTask___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instMonadAwaitTask___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonadAwaitTask___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError = (const lean_object*)&l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadAwaitPromise___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadAwaitPromise___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instMonadAwaitPromise___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadAsyncETask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_EAsync_asTask___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadAsyncETask___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instMonadAsyncETask___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonadAsyncETask___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0_value;
static const lean_closure_object l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__1 = (const lean_object*)&l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__1_value;
LEAN_EXPORT const lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError = (const lean_object*)&l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_forIn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_forIn___redArg___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_EAsync_forIn___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_forIn___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instForInLoopUnit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instForInLoopUnit___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instForInList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instForInList___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instForInList___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instForInList___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_EAsync_instForInList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instForInList___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_EAsync_instForInList___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_EAsync_instForInList___redArg___closed__1 = (const lean_object*)&l_Std_Async_EAsync_instForInList___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Async_EAsync_instForInList___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_instForInList___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instForInArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instForInArray___redArg___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instForInArray___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instForInArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instForInRangeNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instForInRangeNat___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instForInRcoNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instForInRcoNat___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_instForInRioNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_instForInRioNat___redArg___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_instForInRioNat___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg();
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_race___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_race___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_race___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_race___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_race___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_EAsync_race___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_race___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_race___redArg___closed__1 = (const lean_object*)&l_Std_Async_EAsync_race___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_EAsync_concurrentlyAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_concurrentlyAll___redArg___closed__0_value;
static lean_once_cell_t l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__0 = (const lean_object*)&l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__0_value;
static const lean_ctor_object l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__0_value)}};
static const lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__1 = (const lean_object*)&l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_toIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_toIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_block___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_block___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_block(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_block___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_ofIOTask___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_Async_ofIOTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_ofIOTask___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_Async_ofIOTask___redArg___closed__0 = (const lean_object*)&l_Std_Async_Async_ofIOTask___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_Async_ofIOTask___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_ofIOTask___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_Async_Async_ofIOTask___redArg___closed__0_value)} };
static const lean_object* l_Std_Async_Async_ofIOTask___redArg___closed__1 = (const lean_object*)&l_Std_Async_Async_ofIOTask___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Std_Async_Async_instMonadAsyncAsyncTask = (const lean_object*)&l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_Async_instMonadAwaitAsyncTask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___closed__0 = (const lean_object*)&l_Std_Async_Async_instMonadAwaitAsyncTask___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask = (const lean_object*)&l_Std_Async_Async_instMonadAwaitAsyncTask___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_Async_instMonadAwaitPromise___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_instMonadAwaitPromise___aux__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_Async_instMonadAwaitPromise___closed__0 = (const lean_object*)&l_Std_Async_Async_instMonadAwaitPromise___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Async_Async_instMonadAwaitPromise = (const lean_object*)&l_Std_Async_Async_instMonadAwaitPromise___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_race___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_Async_race___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_race___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_Async_race___redArg___closed__0 = (const lean_object*)&l_Std_Async_Async_race___redArg___closed__0_value;
static const lean_closure_object l_Std_Async_Async_race___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_race___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_Async_race___redArg___closed__1 = (const lean_object*)&l_Std_Async_Async_race___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_race___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_Async_concurrentlyAll___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_Async_Async_concurrentlyAll___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Async_Async_concurrentlyAll___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Async_Async_concurrentlyAll___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Async_Async_raceAll___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Async.raceAll requires at least one computation"};
static const lean_object* l_Std_Async_Async_raceAll___redArg___lam__1___closed__0 = (const lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Std_Async_Async_raceAll___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__1___closed__0_value)}};
static const lean_object* l_Std_Async_Async_raceAll___redArg___lam__1___closed__1 = (const lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__1___closed__1_value;
static const lean_ctor_object l_Std_Async_Async_raceAll___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__1___closed__1_value)}};
static const lean_object* l_Std_Async_Async_raceAll___redArg___lam__1___closed__2 = (const lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__1___closed__2_value;
static const lean_ctor_object l_Std_Async_Async_raceAll___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__1___closed__2_value)}};
static const lean_object* l_Std_Async_Async_raceAll___redArg___lam__1___closed__3 = (const lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__1___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Async_Async_raceAll___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Async_Async_raceAll___redArg___lam__5___closed__0 = (const lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__5___closed__0_value;
static const lean_ctor_object l_Std_Async_Async_raceAll___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__5___closed__0_value)}};
static const lean_object* l_Std_Async_Async_raceAll___redArg___lam__5___closed__1 = (const lean_object*)&l_Std_Async_Async_raceAll___redArg___lam__5___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_background___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_background(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__0(lean_object* v___y_1_, lean_object* v_toPure_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4_, 0, v_a_3_);
lean_ctor_set(v___x_4_, 1, v___y_1_);
v___x_5_ = lean_apply_2(v_toPure_2_, lean_box(0), v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1(lean_object* v_inst_6_, lean_object* v_inst_7_, lean_object* v_00_u03b1_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_toApplicative_11_; lean_object* v_toBind_12_; lean_object* v_toPure_13_; lean_object* v___x_14_; lean_object* v___f_15_; lean_object* v___x_16_; 
v_toApplicative_11_ = lean_ctor_get(v_inst_6_, 0);
lean_inc_ref(v_toApplicative_11_);
v_toBind_12_ = lean_ctor_get(v_inst_6_, 1);
lean_inc(v_toBind_12_);
lean_dec_ref(v_inst_6_);
v_toPure_13_ = lean_ctor_get(v_toApplicative_11_, 1);
lean_inc(v_toPure_13_);
lean_dec_ref(v_toApplicative_11_);
v___x_14_ = lean_apply_2(v_inst_7_, lean_box(0), v___y_9_);
v___f_15_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__0), 3, 2);
lean_closure_set(v___f_15_, 0, v___y_10_);
lean_closure_set(v___f_15_, 1, v_toPure_13_);
v___x_16_ = lean_apply_4(v_toBind_12_, lean_box(0), lean_box(0), v___x_14_, v___f_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad___redArg(lean_object* v_inst_17_, lean_object* v_inst_18_){
_start:
{
lean_object* v___f_19_; 
v___f_19_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1), 5, 2);
lean_closure_set(v___f_19_, 0, v_inst_17_);
lean_closure_set(v___f_19_, 1, v_inst_18_);
return v___f_19_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad(lean_object* v_m_20_, lean_object* v_t_21_, lean_object* v_n_22_, lean_object* v_inst_23_, lean_object* v_inst_24_){
_start:
{
lean_object* v___f_25_; 
v___f_25_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1), 5, 2);
lean_closure_set(v___f_25_, 0, v_inst_23_);
lean_closure_set(v___f_25_, 1, v_inst_24_);
return v___f_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0(lean_object* v_a_26_){
_start:
{
uint8_t v_tag_27_; 
v_tag_27_ = 1;
struct lean_results_1 _res = {v_a_26_, v_tag_27_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0___boxed(lean_object* v_a_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0(v_a_28_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__1(lean_object* v_inst_30_, lean_object* v_inst_31_, lean_object* v___f_32_, lean_object* v_00_u03b1_33_, lean_object* v___y_34_){
_start:
{
lean_object* v_toApplicative_35_; lean_object* v_toFunctor_36_; lean_object* v_map_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v_toApplicative_35_ = lean_ctor_get(v_inst_30_, 0);
lean_inc_ref(v_toApplicative_35_);
lean_dec_ref(v_inst_30_);
v_toFunctor_36_ = lean_ctor_get(v_toApplicative_35_, 0);
lean_inc_ref(v_toFunctor_36_);
lean_dec_ref(v_toApplicative_35_);
v_map_37_ = lean_ctor_get(v_toFunctor_36_, 0);
lean_inc(v_map_37_);
lean_dec_ref(v_toFunctor_36_);
v___x_38_ = lean_apply_2(v_inst_31_, lean_box(0), v___y_34_);
v___x_39_ = lean_apply_4(v_map_37_, lean_box(0), lean_box(0), v___f_32_, v___x_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg(lean_object* v_inst_41_, lean_object* v_inst_42_){
_start:
{
lean_object* v___f_43_; lean_object* v___f_44_; 
v___f_43_ = ((lean_object*)(l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0));
v___f_44_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__1), 5, 3);
lean_closure_set(v___f_44_, 0, v_inst_41_);
lean_closure_set(v___f_44_, 1, v_inst_42_);
lean_closure_set(v___f_44_, 2, v___f_43_);
return v___f_44_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad(lean_object* v_m_45_, lean_object* v_t_46_, lean_object* v_n_47_, lean_object* v_inst_48_, lean_object* v_inst_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Std_Async_instMonadAwaitExceptTOfMonad___redArg(v_inst_48_, v_inst_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0(lean_object* v_inst_51_, lean_object* v_00_u03b1_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lean_apply_2(v_inst_51_, lean_box(0), v___y_53_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed(lean_object* v_inst_56_, lean_object* v_00_u03b1_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0(v_inst_56_, v_00_u03b1_57_, v___y_58_, v___y_59_);
lean_dec(v___y_59_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg(lean_object* v_inst_61_){
_start:
{
lean_object* v___f_62_; 
v___f_62_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_62_, 0, v_inst_61_);
return v___f_62_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad(lean_object* v_m_63_, lean_object* v_t_64_, lean_object* v_n_65_, lean_object* v_inst_66_, lean_object* v_inst_67_){
_start:
{
lean_object* v___f_68_; 
v___f_68_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_68_, 0, v_inst_67_);
return v___f_68_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___boxed(lean_object* v_m_69_, lean_object* v_t_70_, lean_object* v_n_71_, lean_object* v_inst_72_, lean_object* v_inst_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Std_Async_instMonadAwaitReaderTOfMonad(v_m_69_, v_t_70_, v_n_71_, v_inst_72_, v_inst_73_);
lean_dec_ref(v_inst_72_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateRefT_x27___redArg(lean_object* v_inst_75_){
_start:
{
lean_object* v___f_76_; 
v___f_76_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_76_, 0, v_inst_75_);
return v___f_76_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateRefT_x27(lean_object* v_t_77_, lean_object* v_m_78_, lean_object* v_s_79_, lean_object* v_n_80_, lean_object* v_inst_81_){
_start:
{
lean_object* v___f_82_; 
v___f_82_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_82_, 0, v_inst_81_);
return v___f_82_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad__1___redArg(lean_object* v_inst_83_, lean_object* v_inst_84_){
_start:
{
lean_object* v___f_85_; 
v___f_85_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1), 5, 2);
lean_closure_set(v___f_85_, 0, v_inst_83_);
lean_closure_set(v___f_85_, 1, v_inst_84_);
return v___f_85_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad__1(lean_object* v_m_86_, lean_object* v_t_87_, lean_object* v_s_88_, lean_object* v_inst_89_, lean_object* v_inst_90_){
_start:
{
lean_object* v___f_91_; 
v___f_91_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1), 5, 2);
lean_closure_set(v___f_91_, 0, v_inst_89_);
lean_closure_set(v___f_91_, 1, v_inst_90_);
return v___f_91_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT___redArg___lam__0(lean_object* v_inst_92_, lean_object* v_00_u03b1_93_, lean_object* v_p_94_, lean_object* v_prio_95_, lean_object* v___y_96_){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_97_ = lean_apply_1(v_p_94_, v___y_96_);
v___x_98_ = lean_apply_3(v_inst_92_, lean_box(0), v___x_97_, v_prio_95_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT___redArg(lean_object* v_inst_99_){
_start:
{
lean_object* v___f_100_; 
v___f_100_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_100_, 0, v_inst_99_);
return v___f_100_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT(lean_object* v_t_101_, lean_object* v_m_102_, lean_object* v_n_103_, lean_object* v_inst_104_){
_start:
{
lean_object* v___f_105_; 
v___f_105_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_105_, 0, v_inst_104_);
return v___f_105_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateRefT_x27___redArg(lean_object* v_inst_106_){
_start:
{
lean_object* v___f_107_; 
v___f_107_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_107_, 0, v_inst_106_);
return v___f_107_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateRefT_x27(lean_object* v_t_108_, lean_object* v_m_109_, lean_object* v_s_110_, lean_object* v_n_111_, lean_object* v_inst_112_){
_start:
{
lean_object* v___f_113_; 
v___f_113_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_113_, 0, v_inst_112_);
return v___f_113_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0(lean_object* v_self_114_){
_start:
{
lean_object* v_fst_115_; 
v_fst_115_ = lean_ctor_get(v_self_114_, 0);
lean_inc(v_fst_115_);
return v_fst_115_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0___boxed(lean_object* v_self_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0(v_self_116_);
lean_dec_ref(v_self_116_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__1(lean_object* v_inst_118_, lean_object* v___f_119_, lean_object* v_s_120_, lean_object* v_toPure_121_, lean_object* v_t_122_){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = l_Functor_mapRev___redArg(v_inst_118_, v_t_122_, v___f_119_);
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
lean_ctor_set(v___x_124_, 1, v_s_120_);
v___x_125_ = lean_apply_2(v_toPure_121_, lean_box(0), v___x_124_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__2(lean_object* v_inst_126_, lean_object* v___f_127_, lean_object* v_toPure_128_, lean_object* v_inst_129_, lean_object* v_toBind_130_, lean_object* v_00_u03b1_131_, lean_object* v_p_132_, lean_object* v_prio_133_, lean_object* v_s_134_){
_start:
{
lean_object* v___f_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
lean_inc(v_s_134_);
v___f_135_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_135_, 0, v_inst_126_);
lean_closure_set(v___f_135_, 1, v___f_127_);
lean_closure_set(v___f_135_, 2, v_s_134_);
lean_closure_set(v___f_135_, 3, v_toPure_128_);
v___x_136_ = lean_apply_1(v_p_132_, v_s_134_);
v___x_137_ = lean_apply_3(v_inst_129_, lean_box(0), v___x_136_, v_prio_133_);
v___x_138_ = lean_apply_4(v_toBind_130_, lean_box(0), lean_box(0), v___x_137_, v___f_135_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg(lean_object* v_inst_140_, lean_object* v_inst_141_, lean_object* v_inst_142_){
_start:
{
lean_object* v_toApplicative_143_; lean_object* v_toBind_144_; lean_object* v_toPure_145_; lean_object* v___f_146_; lean_object* v___f_147_; 
v_toApplicative_143_ = lean_ctor_get(v_inst_140_, 0);
lean_inc_ref(v_toApplicative_143_);
v_toBind_144_ = lean_ctor_get(v_inst_140_, 1);
lean_inc(v_toBind_144_);
lean_dec_ref(v_inst_140_);
v_toPure_145_ = lean_ctor_get(v_toApplicative_143_, 1);
lean_inc(v_toPure_145_);
lean_dec_ref(v_toApplicative_143_);
v___f_146_ = ((lean_object*)(l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___closed__0));
v___f_147_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__2), 9, 5);
lean_closure_set(v___f_147_, 0, v_inst_141_);
lean_closure_set(v___f_147_, 1, v___f_146_);
lean_closure_set(v___f_147_, 2, v_toPure_145_);
lean_closure_set(v___f_147_, 3, v_inst_142_);
lean_closure_set(v___f_147_, 4, v_toBind_144_);
return v___f_147_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor(lean_object* v_m_148_, lean_object* v_t_149_, lean_object* v_s_150_, lean_object* v_inst_151_, lean_object* v_inst_152_, lean_object* v_inst_153_){
_start:
{
lean_object* v___x_154_; 
v___x_154_ = l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg(v_inst_151_, v_inst_152_, v_inst_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_pure___redArg(lean_object* v_x_155_){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_156_, 0, v_x_155_);
v___x_157_ = lean_task_pure(v___x_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_pure(lean_object* v_00_u03b1_158_, lean_object* v_00_u03b5_159_, lean_object* v_x_160_){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_161_, 0, v_x_160_);
v___x_162_ = lean_task_pure(v___x_161_);
return v___x_162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_map___redArg___lam__0(lean_object* v_f_163_, lean_object* v_x_164_){
_start:
{
if (lean_ptr_tag(v_x_164_) == 0)
{
lean_object* v_a_165_; uint8_t v_tag_166_; 
lean_dec(v_f_163_);
v_a_165_ = lean_ctor_get(v_x_164_, 0);
lean_inc(v_a_165_);
lean_dec_ref_known(v_x_164_, 1);
v_tag_166_ = 0;
struct lean_results_1 _res = {v_a_165_, v_tag_166_};
return _res;
}
else
{
lean_object* v_a_167_; lean_object* v___x_168_; uint8_t v_tag_169_; 
v_a_167_ = lean_ctor_get(v_x_164_, 0);
lean_inc(v_a_167_);
lean_dec_ref_known(v_x_164_, 1);
v___x_168_ = lean_apply_1(v_f_163_, v_a_167_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___x_168_, v_tag_169_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg___lam__0___boxed(lean_object* v_f_170_, lean_object* v_x_171_){
_start:
{
lean_object* v_res_172_; 
{
struct lean_results_1 _res = l_Std_Async_ETask_map___redArg___lam__0(v_f_170_, v_x_171_);
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg(lean_object* v_f_173_, lean_object* v_x_174_, lean_object* v_prio_175_, uint8_t v_sync_176_){
_start:
{
lean_object* v___f_177_; lean_object* v___x_178_; 
v___f_177_ = lean_alloc_closure((void*)(l_Std_Async_ETask_map___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_177_, 0, v_f_173_);
v___x_178_ = lean_task_map(v___f_177_, v_x_174_, v_prio_175_, v_sync_176_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg___boxed(lean_object* v_f_179_, lean_object* v_x_180_, lean_object* v_prio_181_, lean_object* v_sync_182_){
_start:
{
uint8_t v_sync_boxed_183_; lean_object* v_res_184_; 
v_sync_boxed_183_ = lean_unbox(v_sync_182_);
v_res_184_ = l_Std_Async_ETask_map___redArg(v_f_179_, v_x_180_, v_prio_181_, v_sync_boxed_183_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map(lean_object* v_00_u03b1_185_, lean_object* v_00_u03b2_186_, lean_object* v_00_u03b5_187_, lean_object* v_f_188_, lean_object* v_x_189_, lean_object* v_prio_190_, uint8_t v_sync_191_){
_start:
{
lean_object* v___f_192_; lean_object* v___x_193_; 
v___f_192_ = lean_alloc_closure((void*)(l_Std_Async_ETask_map___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_192_, 0, v_f_188_);
v___x_193_ = lean_task_map(v___f_192_, v_x_189_, v_prio_190_, v_sync_191_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___boxed(lean_object* v_00_u03b1_194_, lean_object* v_00_u03b2_195_, lean_object* v_00_u03b5_196_, lean_object* v_f_197_, lean_object* v_x_198_, lean_object* v_prio_199_, lean_object* v_sync_200_){
_start:
{
uint8_t v_sync_boxed_201_; lean_object* v_res_202_; 
v_sync_boxed_201_ = lean_unbox(v_sync_200_);
v_res_202_ = l_Std_Async_ETask_map(v_00_u03b1_194_, v_00_u03b2_195_, v_00_u03b5_196_, v_f_197_, v_x_198_, v_prio_199_, v_sync_boxed_201_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg___lam__0(lean_object* v_f_203_, lean_object* v_x_204_){
_start:
{
if (lean_ptr_tag(v_x_204_) == 0)
{
lean_object* v_a_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_213_; 
lean_dec_ref(v_f_203_);
v_a_205_ = lean_ctor_get(v_x_204_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v_x_204_);
if (v_isSharedCheck_213_ == 0)
{
v___x_207_ = v_x_204_;
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_a_205_);
lean_dec(v_x_204_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_210_; 
if (v_isShared_208_ == 0)
{
v___x_210_ = v___x_207_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_a_205_);
v___x_210_ = v_reuseFailAlloc_212_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_object* v___x_211_; 
v___x_211_ = lean_task_pure(v___x_210_);
return v___x_211_;
}
}
}
else
{
lean_object* v_a_214_; lean_object* v___x_215_; 
v_a_214_ = lean_ctor_get(v_x_204_, 0);
lean_inc(v_a_214_);
lean_dec_ref_known(v_x_204_, 1);
v___x_215_ = lean_apply_1(v_f_203_, v_a_214_);
return v___x_215_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg(lean_object* v_x_216_, lean_object* v_f_217_, lean_object* v_prio_218_, uint8_t v_sync_219_){
_start:
{
lean_object* v___f_220_; lean_object* v___x_221_; 
v___f_220_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_220_, 0, v_f_217_);
v___x_221_ = lean_task_bind(v_x_216_, v___f_220_, v_prio_218_, v_sync_219_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg___boxed(lean_object* v_x_222_, lean_object* v_f_223_, lean_object* v_prio_224_, lean_object* v_sync_225_){
_start:
{
uint8_t v_sync_boxed_226_; lean_object* v_res_227_; 
v_sync_boxed_226_ = lean_unbox(v_sync_225_);
v_res_227_ = l_Std_Async_ETask_bind___redArg(v_x_222_, v_f_223_, v_prio_224_, v_sync_boxed_226_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind(lean_object* v_00_u03b5_228_, lean_object* v_00_u03b1_229_, lean_object* v_00_u03b2_230_, lean_object* v_x_231_, lean_object* v_f_232_, lean_object* v_prio_233_, uint8_t v_sync_234_){
_start:
{
lean_object* v___f_235_; lean_object* v___x_236_; 
v___f_235_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_235_, 0, v_f_232_);
v___x_236_ = lean_task_bind(v_x_231_, v___f_235_, v_prio_233_, v_sync_234_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___boxed(lean_object* v_00_u03b5_237_, lean_object* v_00_u03b1_238_, lean_object* v_00_u03b2_239_, lean_object* v_x_240_, lean_object* v_f_241_, lean_object* v_prio_242_, lean_object* v_sync_243_){
_start:
{
uint8_t v_sync_boxed_244_; lean_object* v_res_245_; 
v_sync_boxed_244_ = lean_unbox(v_sync_243_);
v_res_245_ = l_Std_Async_ETask_bind(v_00_u03b5_237_, v_00_u03b1_238_, v_00_u03b2_239_, v_x_240_, v_f_241_, v_prio_242_, v_sync_boxed_244_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___lam__0(lean_object* v_f_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_a_250_; 
if (lean_ptr_tag(v_a_247_) == 0)
{
lean_object* v_a_253_; 
lean_dec_ref(v_f_246_);
v_a_253_ = lean_ctor_get(v_a_247_, 0);
lean_inc(v_a_253_);
lean_dec_ref_known(v_a_247_, 1);
v_a_250_ = v_a_253_;
goto v___jp_249_;
}
else
{
lean_object* v_a_254_; lean_object* v___x_255_; 
v_a_254_ = lean_ctor_get(v_a_247_, 0);
lean_inc(v_a_254_);
lean_dec_ref_known(v_a_247_, 1);
v___x_255_ = lean_apply_2(v_f_246_, v_a_254_, lean_box(0));
if (lean_ptr_tag(v___x_255_) == 0)
{
lean_object* v_a_256_; 
v_a_256_ = lean_ctor_get(v___x_255_, 0);
lean_inc(v_a_256_);
lean_dec_ref_known(v___x_255_, 1);
return v_a_256_;
}
else
{
lean_object* v_a_257_; 
v_a_257_ = lean_ctor_get(v___x_255_, 0);
lean_inc(v_a_257_);
lean_dec_ref_known(v___x_255_, 1);
v_a_250_ = v_a_257_;
goto v___jp_249_;
}
}
v___jp_249_:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_251_, 0, v_a_250_);
v___x_252_ = lean_task_pure(v___x_251_);
return v___x_252_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___lam__0___boxed(lean_object* v_f_258_, lean_object* v_a_259_, lean_object* v___y_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_Std_Async_ETask_bindEIO___redArg___lam__0(v_f_258_, v_a_259_);
return v_res_261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_bindEIO___redArg(lean_object* v_x_262_, lean_object* v_f_263_, lean_object* v_prio_264_, uint8_t v_sync_265_){
_start:
{
lean_object* v___f_267_; lean_object* v___x_268_; uint8_t v_tag_269_; 
v___f_267_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bindEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_267_, 0, v_f_263_);
v___x_268_ = lean_io_bind_task(v_x_262_, v___f_267_, v_prio_264_, v_sync_265_);
v_tag_269_ = 0;
struct lean_results_1 _res = {v___x_268_, v_tag_269_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___boxed(lean_object* v_x_270_, lean_object* v_f_271_, lean_object* v_prio_272_, lean_object* v_sync_273_, lean_object* v_a_274_){
_start:
{
uint8_t v_sync_boxed_275_; lean_object* v_res_276_; 
v_sync_boxed_275_ = lean_unbox(v_sync_273_);
{
struct lean_results_1 _res = l_Std_Async_ETask_bindEIO___redArg(v_x_270_, v_f_271_, v_prio_272_, v_sync_boxed_275_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_bindEIO(lean_object* v_00_u03b5_277_, lean_object* v_00_u03b1_278_, lean_object* v_00_u03b2_279_, lean_object* v_x_280_, lean_object* v_f_281_, lean_object* v_prio_282_, uint8_t v_sync_283_){
_start:
{
lean_object* v___f_285_; lean_object* v___x_286_; uint8_t v_tag_287_; 
v___f_285_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bindEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_285_, 0, v_f_281_);
v___x_286_ = lean_io_bind_task(v_x_280_, v___f_285_, v_prio_282_, v_sync_283_);
v_tag_287_ = 0;
struct lean_results_1 _res = {v___x_286_, v_tag_287_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___boxed(lean_object* v_00_u03b5_288_, lean_object* v_00_u03b1_289_, lean_object* v_00_u03b2_290_, lean_object* v_x_291_, lean_object* v_f_292_, lean_object* v_prio_293_, lean_object* v_sync_294_, lean_object* v_a_295_){
_start:
{
uint8_t v_sync_boxed_296_; lean_object* v_res_297_; 
v_sync_boxed_296_ = lean_unbox(v_sync_294_);
{
struct lean_results_1 _res = l_Std_Async_ETask_bindEIO(v_00_u03b5_288_, v_00_u03b1_289_, v_00_u03b2_290_, v_x_291_, v_f_292_, v_prio_293_, v_sync_boxed_296_);
v_res_297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_297_, 0, _res.v0);
}
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0(lean_object* v_f_298_, lean_object* v_a_299_){
_start:
{
lean_object* v_a_302_; 
if (lean_ptr_tag(v_a_299_) == 0)
{
lean_object* v_a_304_; 
lean_dec_ref(v_f_298_);
v_a_304_ = lean_ctor_get(v_a_299_, 0);
lean_inc(v_a_304_);
lean_dec_ref_known(v_a_299_, 1);
v_a_302_ = v_a_304_;
goto v___jp_301_;
}
else
{
lean_object* v_a_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_315_; 
v_a_305_ = lean_ctor_get(v_a_299_, 0);
v_isSharedCheck_315_ = !lean_is_exclusive(v_a_299_);
if (v_isSharedCheck_315_ == 0)
{
v___x_307_ = v_a_299_;
v_isShared_308_ = v_isSharedCheck_315_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_a_305_);
lean_dec(v_a_299_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_315_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_309_; 
v___x_309_ = lean_apply_2(v_f_298_, v_a_305_, lean_box(0));
if (lean_ptr_tag(v___x_309_) == 0)
{
lean_object* v_a_310_; lean_object* v___x_312_; 
v_a_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v___x_309_, 1);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 0, v_a_310_);
v___x_312_ = v___x_307_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_a_310_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
else
{
lean_object* v_a_314_; 
lean_del_object(v___x_307_);
v_a_314_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_314_);
lean_dec_ref_known(v___x_309_, 1);
v_a_302_ = v_a_314_;
goto v___jp_301_;
}
}
}
v___jp_301_:
{
lean_object* v___x_303_; 
v___x_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_303_, 0, v_a_302_);
return v___x_303_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed(lean_object* v_f_316_, lean_object* v_a_317_, lean_object* v___y_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Std_Async_ETask_mapEIO___redArg___lam__0(v_f_316_, v_a_317_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg(lean_object* v_f_320_, lean_object* v_x_321_, lean_object* v_prio_322_, uint8_t v_sync_323_){
_start:
{
lean_object* v___f_325_; lean_object* v___x_326_; 
v___f_325_ = lean_alloc_closure((void*)(l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_325_, 0, v_f_320_);
v___x_326_ = lean_io_map_task(v___f_325_, v_x_321_, v_prio_322_, v_sync_323_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___boxed(lean_object* v_f_327_, lean_object* v_x_328_, lean_object* v_prio_329_, lean_object* v_sync_330_, lean_object* v_a_331_){
_start:
{
uint8_t v_sync_boxed_332_; lean_object* v_res_333_; 
v_sync_boxed_332_ = lean_unbox(v_sync_330_);
v_res_333_ = l_Std_Async_ETask_mapEIO___redArg(v_f_327_, v_x_328_, v_prio_329_, v_sync_boxed_332_);
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO(lean_object* v_00_u03b1_334_, lean_object* v_00_u03b5_335_, lean_object* v_00_u03b2_336_, lean_object* v_f_337_, lean_object* v_x_338_, lean_object* v_prio_339_, uint8_t v_sync_340_){
_start:
{
lean_object* v___f_342_; lean_object* v___x_343_; 
v___f_342_ = lean_alloc_closure((void*)(l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_342_, 0, v_f_337_);
v___x_343_ = lean_io_map_task(v___f_342_, v_x_338_, v_prio_339_, v_sync_340_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___boxed(lean_object* v_00_u03b1_344_, lean_object* v_00_u03b5_345_, lean_object* v_00_u03b2_346_, lean_object* v_f_347_, lean_object* v_x_348_, lean_object* v_prio_349_, lean_object* v_sync_350_, lean_object* v_a_351_){
_start:
{
uint8_t v_sync_boxed_352_; lean_object* v_res_353_; 
v_sync_boxed_352_ = lean_unbox(v_sync_350_);
v_res_353_ = l_Std_Async_ETask_mapEIO(v_00_u03b1_344_, v_00_u03b5_345_, v_00_u03b2_346_, v_f_347_, v_x_348_, v_prio_349_, v_sync_boxed_352_);
return v_res_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_block___redArg(lean_object* v_x_354_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = lean_task_get_own(v_x_354_);
if (lean_obj_tag(v___x_356_) == 0)
{
lean_object* v_a_357_; uint8_t v_tag_358_; 
v_a_357_ = lean_ctor_get(v___x_356_, 0);
lean_inc(v_a_357_);
lean_dec_ref_known(v___x_356_, 1);
v_tag_358_ = 1;
struct lean_results_1 _res = {v_a_357_, v_tag_358_};
return _res;
}
else
{
lean_object* v_a_359_; uint8_t v_tag_360_; 
v_a_359_ = lean_ctor_get(v___x_356_, 0);
lean_inc(v_a_359_);
lean_dec_ref_known(v___x_356_, 1);
v_tag_360_ = 0;
struct lean_results_1 _res = {v_a_359_, v_tag_360_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___redArg___boxed(lean_object* v_x_361_, lean_object* v_a_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Std_Async_ETask_block___redArg(v_x_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
return v_res_363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_block(lean_object* v_00_u03b5_364_, lean_object* v_00_u03b1_365_, lean_object* v_x_366_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lean_task_get_own(v_x_366_);
if (lean_obj_tag(v___x_368_) == 0)
{
lean_object* v_a_369_; uint8_t v_tag_370_; 
v_a_369_ = lean_ctor_get(v___x_368_, 0);
lean_inc(v_a_369_);
lean_dec_ref_known(v___x_368_, 1);
v_tag_370_ = 1;
struct lean_results_1 _res = {v_a_369_, v_tag_370_};
return _res;
}
else
{
lean_object* v_a_371_; uint8_t v_tag_372_; 
v_a_371_ = lean_ctor_get(v___x_368_, 0);
lean_inc(v_a_371_);
lean_dec_ref_known(v___x_368_, 1);
v_tag_372_ = 0;
struct lean_results_1 _res = {v_a_371_, v_tag_372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___boxed(lean_object* v_00_u03b5_373_, lean_object* v_00_u03b1_374_, lean_object* v_x_375_, lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
{
struct lean_results_1 _res = l_Std_Async_ETask_block(v_00_u03b5_373_, v_00_u03b1_374_, v_x_375_);
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg(lean_object* v_x_378_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = l_IO_Promise_result_x21___redArg(v_x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg___boxed(lean_object* v_x_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l_Std_Async_ETask_ofPromise_x21___redArg(v_x_380_);
lean_dec(v_x_380_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21(lean_object* v_00_u03b5_382_, lean_object* v_00_u03b1_383_, lean_object* v_x_384_){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_IO_Promise_result_x21___redArg(v_x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___boxed(lean_object* v_00_u03b5_386_, lean_object* v_00_u03b1_387_, lean_object* v_x_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_Std_Async_ETask_ofPromise_x21(v_00_u03b5_386_, v_00_u03b1_387_, v_x_388_);
lean_dec(v_x_388_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___redArg(lean_object* v_x_391_){
_start:
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; uint8_t v___x_395_; lean_object* v___x_396_; 
v___x_392_ = ((lean_object*)(l_Std_Async_ETask_ofPurePromise___redArg___closed__0));
v___x_393_ = l_IO_Promise_result_x21___redArg(v_x_391_);
v___x_394_ = lean_unsigned_to_nat(0u);
v___x_395_ = 1;
v___x_396_ = lean_task_map(v___x_392_, v___x_393_, v___x_394_, v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___redArg___boxed(lean_object* v_x_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l_Std_Async_ETask_ofPurePromise___redArg(v_x_397_);
lean_dec(v_x_397_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise(lean_object* v_00_u03b1_399_, lean_object* v_00_u03b5_400_, lean_object* v_x_401_){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v___x_405_; lean_object* v___x_406_; 
v___x_402_ = ((lean_object*)(l_Std_Async_ETask_ofPurePromise___redArg___closed__0));
v___x_403_ = l_IO_Promise_result_x21___redArg(v_x_401_);
v___x_404_ = lean_unsigned_to_nat(0u);
v___x_405_ = 1;
v___x_406_ = lean_task_map(v___x_402_, v___x_403_, v___x_404_, v___x_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___boxed(lean_object* v_00_u03b1_407_, lean_object* v_00_u03b5_408_, lean_object* v_x_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Std_Async_ETask_ofPurePromise(v_00_u03b1_407_, v_00_u03b5_408_, v_x_409_);
lean_dec(v_x_409_);
return v_res_410_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_ETask_getState___redArg(lean_object* v_x_411_){
_start:
{
uint8_t v___x_413_; 
v___x_413_ = lean_io_get_task_state(v_x_411_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_getState___redArg___boxed(lean_object* v_x_414_, lean_object* v_a_415_){
_start:
{
uint8_t v_res_416_; lean_object* v_r_417_; 
v_res_416_ = l_Std_Async_ETask_getState___redArg(v_x_414_);
lean_dec_ref(v_x_414_);
v_r_417_ = lean_box(v_res_416_);
return v_r_417_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_ETask_getState(lean_object* v_00_u03b5_418_, lean_object* v_00_u03b1_419_, lean_object* v_x_420_){
_start:
{
uint8_t v___x_422_; 
v___x_422_ = lean_io_get_task_state(v_x_420_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_getState___boxed(lean_object* v_00_u03b5_423_, lean_object* v_00_u03b1_424_, lean_object* v_x_425_, lean_object* v_a_426_){
_start:
{
uint8_t v_res_427_; lean_object* v_r_428_; 
v_res_427_ = l_Std_Async_ETask_getState(v_00_u03b5_423_, v_00_u03b1_424_, v_x_425_);
lean_dec_ref(v_x_425_);
v_r_428_ = lean_box(v_res_427_);
return v_r_428_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___lam__1(lean_object* v_00_u03b1_429_, lean_object* v_00_u03b2_430_, lean_object* v_f_431_, lean_object* v_x_432_){
_start:
{
lean_object* v___f_433_; lean_object* v___x_434_; uint8_t v___x_435_; lean_object* v___x_436_; 
v___f_433_ = lean_alloc_closure((void*)(l_Std_Async_ETask_map___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_433_, 0, v_f_431_);
v___x_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = 0;
v___x_436_ = lean_task_map(v___f_433_, v_x_432_, v___x_434_, v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___lam__0(lean_object* v___f_437_, lean_object* v_00_u03b1_438_, lean_object* v_00_u03b2_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_442_, 0, lean_box(0));
lean_closure_set(v___x_442_, 1, lean_box(0));
lean_closure_set(v___x_442_, 2, v___y_440_);
v___x_443_ = lean_apply_4(v___f_437_, lean_box(0), lean_box(0), v___x_442_, v___y_441_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg(){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = ((lean_object*)(l_Std_Async_ETask_instFunctor___redArg___closed__2));
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___boxed(lean_object* v___dummy_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l_Std_Async_ETask_instFunctor___redArg();
return v_res_453_;
}
}
static lean_object* _init_l_Std_Async_ETask_instFunctor___closed__0(void){
_start:
{
lean_object* v___x_454_; 
v___x_454_ = l_Std_Async_ETask_instFunctor___redArg();
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor(lean_object* v_00_u03b5_455_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = lean_obj_once(&l_Std_Async_ETask_instFunctor___closed__0, &l_Std_Async_ETask_instFunctor___closed__0_once, _init_l_Std_Async_ETask_instFunctor___closed__0);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__0(lean_object* v_00_u03b1_457_, lean_object* v___y_458_){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_459_, 0, v___y_458_);
v___x_460_ = lean_task_pure(v___x_459_);
return v___x_460_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_ETask_instMonad___redArg___lam__1(lean_object* v_a_461_, lean_object* v_x_462_){
_start:
{
if (lean_ptr_tag(v_x_462_) == 0)
{
lean_object* v_a_463_; uint8_t v_tag_464_; 
lean_dec(v_a_461_);
v_a_463_ = lean_ctor_get(v_x_462_, 0);
lean_inc(v_a_463_);
lean_dec_ref_known(v_x_462_, 1);
v_tag_464_ = 0;
struct lean_results_1 _res = {v_a_463_, v_tag_464_};
return _res;
}
else
{
lean_object* v_a_465_; lean_object* v___x_466_; uint8_t v_tag_467_; 
v_a_465_ = lean_ctor_get(v_x_462_, 0);
lean_inc(v_a_465_);
lean_dec_ref_known(v_x_462_, 1);
v___x_466_ = lean_apply_1(v_a_461_, v_a_465_);
v_tag_467_ = 1;
struct lean_results_1 _res = {v___x_466_, v_tag_467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__1___boxed(lean_object* v_a_468_, lean_object* v_x_469_){
_start:
{
lean_object* v_res_470_; 
{
struct lean_results_1 _res = l_Std_Async_ETask_instMonad___redArg___lam__1(v_a_468_, v_x_469_);
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__2(lean_object* v_x_471_, lean_object* v_x_472_){
_start:
{
if (lean_ptr_tag(v_x_472_) == 0)
{
lean_object* v_a_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_481_; 
lean_dec_ref(v_x_471_);
v_a_473_ = lean_ctor_get(v_x_472_, 0);
v_isSharedCheck_481_ = !lean_is_exclusive(v_x_472_);
if (v_isSharedCheck_481_ == 0)
{
v___x_475_ = v_x_472_;
v_isShared_476_ = v_isSharedCheck_481_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_a_473_);
lean_dec(v_x_472_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_481_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_478_; 
if (v_isShared_476_ == 0)
{
v___x_478_ = v___x_475_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_a_473_);
v___x_478_ = v_reuseFailAlloc_480_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
lean_object* v___x_479_; 
v___x_479_ = lean_task_pure(v___x_478_);
return v___x_479_;
}
}
}
else
{
lean_object* v_a_482_; lean_object* v___f_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; uint8_t v___x_487_; lean_object* v___x_488_; 
v_a_482_ = lean_ctor_get(v_x_472_, 0);
lean_inc(v_a_482_);
lean_dec_ref_known(v_x_472_, 1);
v___f_483_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_483_, 0, v_a_482_);
v___x_484_ = lean_box(0);
v___x_485_ = lean_apply_1(v_x_471_, v___x_484_);
v___x_486_ = lean_unsigned_to_nat(0u);
v___x_487_ = 0;
v___x_488_ = lean_task_map(v___f_483_, v___x_485_, v___x_486_, v___x_487_);
return v___x_488_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__3(lean_object* v_00_u03b1_489_, lean_object* v_00_u03b2_490_, lean_object* v_f_491_, lean_object* v_x_492_){
_start:
{
lean_object* v___f_493_; lean_object* v___x_494_; uint8_t v___x_495_; lean_object* v___x_496_; 
v___f_493_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__2), 2, 1);
lean_closure_set(v___f_493_, 0, v_x_492_);
v___x_494_ = lean_unsigned_to_nat(0u);
v___x_495_ = 0;
v___x_496_ = lean_task_bind(v_f_491_, v___f_493_, v___x_494_, v___x_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__5(lean_object* v_00_u03b1_497_, lean_object* v_00_u03b2_498_, lean_object* v_x_499_, lean_object* v_f_500_){
_start:
{
lean_object* v___f_501_; lean_object* v___x_502_; uint8_t v___x_503_; lean_object* v___x_504_; 
v___f_501_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_501_, 0, v_f_500_);
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = 0;
v___x_504_ = lean_task_bind(v_x_499_, v___f_501_, v___x_502_, v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__4(lean_object* v___f_505_, lean_object* v_a_506_, lean_object* v_x_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = lean_apply_2(v___f_505_, lean_box(0), v_a_506_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__4___boxed(lean_object* v___f_509_, lean_object* v_a_510_, lean_object* v_x_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Std_Async_ETask_instMonad___redArg___lam__4(v___f_509_, v_a_510_, v_x_511_);
lean_dec(v_x_511_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__6(lean_object* v___f_513_, lean_object* v_y_514_, lean_object* v___f_515_, lean_object* v_a_516_){
_start:
{
lean_object* v___f_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v___f_517_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_517_, 0, v___f_513_);
lean_closure_set(v___f_517_, 1, v_a_516_);
v___x_518_ = lean_box(0);
v___x_519_ = lean_apply_1(v_y_514_, v___x_518_);
v___x_520_ = lean_apply_4(v___f_515_, lean_box(0), lean_box(0), v___x_519_, v___f_517_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__7(lean_object* v___f_521_, lean_object* v___f_522_, lean_object* v_00_u03b1_523_, lean_object* v_00_u03b2_524_, lean_object* v_x_525_, lean_object* v_y_526_){
_start:
{
lean_object* v___f_527_; lean_object* v___x_528_; 
lean_inc_ref(v___f_522_);
v___f_527_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__6), 4, 3);
lean_closure_set(v___f_527_, 0, v___f_521_);
lean_closure_set(v___f_527_, 1, v_y_526_);
lean_closure_set(v___f_527_, 2, v___f_522_);
v___x_528_ = lean_apply_4(v___f_522_, lean_box(0), lean_box(0), v_x_525_, v___f_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__8(lean_object* v_y_529_, lean_object* v_x_530_){
_start:
{
if (lean_ptr_tag(v_x_530_) == 0)
{
lean_object* v_a_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_539_; 
lean_dec_ref(v_y_529_);
v_a_531_ = lean_ctor_get(v_x_530_, 0);
v_isSharedCheck_539_ = !lean_is_exclusive(v_x_530_);
if (v_isSharedCheck_539_ == 0)
{
v___x_533_ = v_x_530_;
v_isShared_534_ = v_isSharedCheck_539_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_a_531_);
lean_dec(v_x_530_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_539_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_536_; 
if (v_isShared_534_ == 0)
{
v___x_536_ = v___x_533_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_a_531_);
v___x_536_ = v_reuseFailAlloc_538_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
lean_object* v___x_537_; 
v___x_537_ = lean_task_pure(v___x_536_);
return v___x_537_;
}
}
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; 
lean_dec_ref_known(v_x_530_, 1);
v___x_540_ = lean_box(0);
v___x_541_ = lean_apply_1(v_y_529_, v___x_540_);
return v___x_541_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__9(lean_object* v_00_u03b1_542_, lean_object* v_00_u03b2_543_, lean_object* v_x_544_, lean_object* v_y_545_){
_start:
{
lean_object* v___f_546_; lean_object* v___x_547_; uint8_t v___x_548_; lean_object* v___x_549_; 
v___f_546_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__8), 2, 1);
lean_closure_set(v___f_546_, 0, v_y_545_);
v___x_547_ = lean_unsigned_to_nat(0u);
v___x_548_ = 0;
v___x_549_ = lean_task_bind(v_x_544_, v___f_546_, v___x_547_, v___x_548_);
return v___x_549_;
}
}
static lean_object* _init_l_Std_Async_ETask_instMonad___redArg___closed__5(void){
_start:
{
lean_object* v___f_557_; lean_object* v___f_558_; lean_object* v___f_559_; lean_object* v___f_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v___f_557_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__4));
v___f_558_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__3));
v___f_559_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__1));
v___f_560_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__0));
v___x_561_ = lean_obj_once(&l_Std_Async_ETask_instFunctor___closed__0, &l_Std_Async_ETask_instFunctor___closed__0_once, _init_l_Std_Async_ETask_instFunctor___closed__0);
v___x_562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
lean_ctor_set(v___x_562_, 1, v___f_560_);
lean_ctor_set(v___x_562_, 2, v___f_559_);
lean_ctor_set(v___x_562_, 3, v___f_558_);
lean_ctor_set(v___x_562_, 4, v___f_557_);
return v___x_562_;
}
}
static lean_object* _init_l_Std_Async_ETask_instMonad___redArg___closed__6(void){
_start:
{
lean_object* v___f_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___f_563_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__2));
v___x_564_ = lean_obj_once(&l_Std_Async_ETask_instMonad___redArg___closed__5, &l_Std_Async_ETask_instMonad___redArg___closed__5_once, _init_l_Std_Async_ETask_instMonad___redArg___closed__5);
v___x_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
lean_ctor_set(v___x_565_, 1, v___f_563_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg(){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = lean_obj_once(&l_Std_Async_ETask_instMonad___redArg___closed__6, &l_Std_Async_ETask_instMonad___redArg___closed__6_once, _init_l_Std_Async_ETask_instMonad___redArg___closed__6);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___boxed(lean_object* v___dummy_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Std_Async_ETask_instMonad___redArg();
return v_res_569_;
}
}
static lean_object* _init_l_Std_Async_ETask_instMonad___closed__0(void){
_start:
{
lean_object* v___x_570_; 
v___x_570_ = l_Std_Async_ETask_instMonad___redArg();
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad(lean_object* v_00_u03b5_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = lean_obj_once(&l_Std_Async_ETask_instMonad___closed__0, &l_Std_Async_ETask_instMonad___closed__0_once, _init_l_Std_Async_ETask_instMonad___closed__0);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___lam__0(lean_object* v_f_573_, lean_object* v_a_574_){
_start:
{
lean_object* v_a_577_; 
if (lean_ptr_tag(v_a_574_) == 0)
{
lean_object* v_a_579_; 
lean_dec_ref(v_f_573_);
v_a_579_ = lean_ctor_get(v_a_574_, 0);
lean_inc(v_a_579_);
lean_dec_ref_known(v_a_574_, 1);
v_a_577_ = v_a_579_;
goto v___jp_576_;
}
else
{
lean_object* v_a_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_590_; 
v_a_580_ = lean_ctor_get(v_a_574_, 0);
v_isSharedCheck_590_ = !lean_is_exclusive(v_a_574_);
if (v_isSharedCheck_590_ == 0)
{
v___x_582_ = v_a_574_;
v_isShared_583_ = v_isSharedCheck_590_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_a_580_);
lean_dec(v_a_574_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_590_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___x_584_; 
v___x_584_ = lean_apply_2(v_f_573_, v_a_580_, lean_box(0));
if (lean_ptr_tag(v___x_584_) == 0)
{
lean_object* v_a_585_; lean_object* v___x_587_; 
v_a_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_a_585_);
lean_dec_ref_known(v___x_584_, 1);
if (v_isShared_583_ == 0)
{
lean_ctor_set(v___x_582_, 0, v_a_585_);
v___x_587_ = v___x_582_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_a_585_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
else
{
lean_object* v_a_589_; 
lean_del_object(v___x_582_);
v_a_589_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_a_589_);
lean_dec_ref_known(v___x_584_, 1);
v_a_577_ = v_a_589_;
goto v___jp_576_;
}
}
}
v___jp_576_:
{
lean_object* v___x_578_; 
v___x_578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_578_, 0, v_a_577_);
return v___x_578_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed(lean_object* v_f_591_, lean_object* v_a_592_, lean_object* v___y_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_Std_Async_AsyncTask_mapIO___redArg___lam__0(v_f_591_, v_a_592_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg(lean_object* v_f_595_, lean_object* v_x_596_, lean_object* v_prio_597_, uint8_t v_sync_598_){
_start:
{
lean_object* v___f_600_; lean_object* v___x_601_; 
v___f_600_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_600_, 0, v_f_595_);
v___x_601_ = lean_io_map_task(v___f_600_, v_x_596_, v_prio_597_, v_sync_598_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___boxed(lean_object* v_f_602_, lean_object* v_x_603_, lean_object* v_prio_604_, lean_object* v_sync_605_, lean_object* v_a_606_){
_start:
{
uint8_t v_sync_boxed_607_; lean_object* v_res_608_; 
v_sync_boxed_607_ = lean_unbox(v_sync_605_);
v_res_608_ = l_Std_Async_AsyncTask_mapIO___redArg(v_f_602_, v_x_603_, v_prio_604_, v_sync_boxed_607_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO(lean_object* v_00_u03b1_609_, lean_object* v_00_u03b2_610_, lean_object* v_f_611_, lean_object* v_x_612_, lean_object* v_prio_613_, uint8_t v_sync_614_){
_start:
{
lean_object* v___f_616_; lean_object* v___x_617_; 
v___f_616_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_616_, 0, v_f_611_);
v___x_617_ = lean_io_map_task(v___f_616_, v_x_612_, v_prio_613_, v_sync_614_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___boxed(lean_object* v_00_u03b1_618_, lean_object* v_00_u03b2_619_, lean_object* v_f_620_, lean_object* v_x_621_, lean_object* v_prio_622_, lean_object* v_sync_623_, lean_object* v_a_624_){
_start:
{
uint8_t v_sync_boxed_625_; lean_object* v_res_626_; 
v_sync_boxed_625_ = lean_unbox(v_sync_623_);
v_res_626_ = l_Std_Async_AsyncTask_mapIO(v_00_u03b1_618_, v_00_u03b2_619_, v_f_620_, v_x_621_, v_prio_622_, v_sync_boxed_625_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_pure___redArg(lean_object* v_x_627_){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_628_, 0, v_x_627_);
v___x_629_ = lean_task_pure(v___x_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_pure(lean_object* v_00_u03b1_630_, lean_object* v_x_631_){
_start:
{
lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_632_, 0, v_x_631_);
v___x_633_ = lean_task_pure(v___x_632_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg___lam__0(lean_object* v_f_634_, lean_object* v_x_635_){
_start:
{
if (lean_ptr_tag(v_x_635_) == 0)
{
lean_object* v_a_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_644_; 
lean_dec_ref(v_f_634_);
v_a_636_ = lean_ctor_get(v_x_635_, 0);
v_isSharedCheck_644_ = !lean_is_exclusive(v_x_635_);
if (v_isSharedCheck_644_ == 0)
{
v___x_638_ = v_x_635_;
v_isShared_639_ = v_isSharedCheck_644_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_a_636_);
lean_dec(v_x_635_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_644_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_641_; 
if (v_isShared_639_ == 0)
{
v___x_641_ = v___x_638_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_a_636_);
v___x_641_ = v_reuseFailAlloc_643_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
lean_object* v___x_642_; 
v___x_642_ = lean_task_pure(v___x_641_);
return v___x_642_;
}
}
}
else
{
lean_object* v_a_645_; lean_object* v___x_646_; 
v_a_645_ = lean_ctor_get(v_x_635_, 0);
lean_inc(v_a_645_);
lean_dec_ref_known(v_x_635_, 1);
v___x_646_ = lean_apply_1(v_f_634_, v_a_645_);
return v___x_646_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg(lean_object* v_x_647_, lean_object* v_f_648_, lean_object* v_prio_649_, uint8_t v_sync_650_){
_start:
{
lean_object* v___f_651_; lean_object* v___x_652_; 
v___f_651_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_651_, 0, v_f_648_);
v___x_652_ = lean_task_bind(v_x_647_, v___f_651_, v_prio_649_, v_sync_650_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg___boxed(lean_object* v_x_653_, lean_object* v_f_654_, lean_object* v_prio_655_, lean_object* v_sync_656_){
_start:
{
uint8_t v_sync_boxed_657_; lean_object* v_res_658_; 
v_sync_boxed_657_ = lean_unbox(v_sync_656_);
v_res_658_ = l_Std_Async_AsyncTask_bind___redArg(v_x_653_, v_f_654_, v_prio_655_, v_sync_boxed_657_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind(lean_object* v_00_u03b1_659_, lean_object* v_00_u03b2_660_, lean_object* v_x_661_, lean_object* v_f_662_, lean_object* v_prio_663_, uint8_t v_sync_664_){
_start:
{
lean_object* v___f_665_; lean_object* v___x_666_; 
v___f_665_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_665_, 0, v_f_662_);
v___x_666_ = lean_task_bind(v_x_661_, v___f_665_, v_prio_663_, v_sync_664_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___boxed(lean_object* v_00_u03b1_667_, lean_object* v_00_u03b2_668_, lean_object* v_x_669_, lean_object* v_f_670_, lean_object* v_prio_671_, lean_object* v_sync_672_){
_start:
{
uint8_t v_sync_boxed_673_; lean_object* v_res_674_; 
v_sync_boxed_673_ = lean_unbox(v_sync_672_);
v_res_674_ = l_Std_Async_AsyncTask_bind(v_00_u03b1_667_, v_00_u03b2_668_, v_x_669_, v_f_670_, v_prio_671_, v_sync_boxed_673_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_map___redArg___lam__0(lean_object* v_f_675_, lean_object* v_x_676_){
_start:
{
if (lean_ptr_tag(v_x_676_) == 0)
{
lean_object* v_a_677_; uint8_t v_tag_678_; 
lean_dec(v_f_675_);
v_a_677_ = lean_ctor_get(v_x_676_, 0);
lean_inc(v_a_677_);
lean_dec_ref_known(v_x_676_, 1);
v_tag_678_ = 0;
struct lean_results_1 _res = {v_a_677_, v_tag_678_};
return _res;
}
else
{
lean_object* v_a_679_; lean_object* v___x_680_; uint8_t v_tag_681_; 
v_a_679_ = lean_ctor_get(v_x_676_, 0);
lean_inc(v_a_679_);
lean_dec_ref_known(v_x_676_, 1);
v___x_680_ = lean_apply_1(v_f_675_, v_a_679_);
v_tag_681_ = 1;
struct lean_results_1 _res = {v___x_680_, v_tag_681_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg___lam__0___boxed(lean_object* v_f_682_, lean_object* v_x_683_){
_start:
{
lean_object* v_res_684_; 
{
struct lean_results_1 _res = l_Std_Async_AsyncTask_map___redArg___lam__0(v_f_682_, v_x_683_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg(lean_object* v_f_685_, lean_object* v_x_686_, lean_object* v_prio_687_, uint8_t v_sync_688_){
_start:
{
lean_object* v___f_689_; lean_object* v___x_690_; 
v___f_689_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_map___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_689_, 0, v_f_685_);
v___x_690_ = lean_task_map(v___f_689_, v_x_686_, v_prio_687_, v_sync_688_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg___boxed(lean_object* v_f_691_, lean_object* v_x_692_, lean_object* v_prio_693_, lean_object* v_sync_694_){
_start:
{
uint8_t v_sync_boxed_695_; lean_object* v_res_696_; 
v_sync_boxed_695_ = lean_unbox(v_sync_694_);
v_res_696_ = l_Std_Async_AsyncTask_map___redArg(v_f_691_, v_x_692_, v_prio_693_, v_sync_boxed_695_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map(lean_object* v_00_u03b1_697_, lean_object* v_00_u03b2_698_, lean_object* v_f_699_, lean_object* v_x_700_, lean_object* v_prio_701_, uint8_t v_sync_702_){
_start:
{
lean_object* v___f_703_; lean_object* v___x_704_; 
v___f_703_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_map___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_703_, 0, v_f_699_);
v___x_704_ = lean_task_map(v___f_703_, v_x_700_, v_prio_701_, v_sync_702_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___boxed(lean_object* v_00_u03b1_705_, lean_object* v_00_u03b2_706_, lean_object* v_f_707_, lean_object* v_x_708_, lean_object* v_prio_709_, lean_object* v_sync_710_){
_start:
{
uint8_t v_sync_boxed_711_; lean_object* v_res_712_; 
v_sync_boxed_711_ = lean_unbox(v_sync_710_);
v_res_712_ = l_Std_Async_AsyncTask_map(v_00_u03b1_705_, v_00_u03b2_706_, v_f_707_, v_x_708_, v_prio_709_, v_sync_boxed_711_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___lam__0(lean_object* v_f_713_, lean_object* v_a_714_){
_start:
{
lean_object* v_a_717_; 
if (lean_ptr_tag(v_a_714_) == 0)
{
lean_object* v_a_720_; 
lean_dec_ref(v_f_713_);
v_a_720_ = lean_ctor_get(v_a_714_, 0);
lean_inc(v_a_720_);
lean_dec_ref_known(v_a_714_, 1);
v_a_717_ = v_a_720_;
goto v___jp_716_;
}
else
{
lean_object* v_a_721_; lean_object* v___x_722_; 
v_a_721_ = lean_ctor_get(v_a_714_, 0);
lean_inc(v_a_721_);
lean_dec_ref_known(v_a_714_, 1);
v___x_722_ = lean_apply_2(v_f_713_, v_a_721_, lean_box(0));
if (lean_ptr_tag(v___x_722_) == 0)
{
lean_object* v_a_723_; 
v_a_723_ = lean_ctor_get(v___x_722_, 0);
lean_inc(v_a_723_);
lean_dec_ref_known(v___x_722_, 1);
return v_a_723_;
}
else
{
lean_object* v_a_724_; 
v_a_724_ = lean_ctor_get(v___x_722_, 0);
lean_inc(v_a_724_);
lean_dec_ref_known(v___x_722_, 1);
v_a_717_ = v_a_724_;
goto v___jp_716_;
}
}
v___jp_716_:
{
lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_718_, 0, v_a_717_);
v___x_719_ = lean_task_pure(v___x_718_);
return v___x_719_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___lam__0___boxed(lean_object* v_f_725_, lean_object* v_a_726_, lean_object* v___y_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Std_Async_AsyncTask_bindIO___redArg___lam__0(v_f_725_, v_a_726_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg(lean_object* v_x_729_, lean_object* v_f_730_, lean_object* v_prio_731_, uint8_t v_sync_732_){
_start:
{
lean_object* v___f_734_; lean_object* v___x_735_; 
v___f_734_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bindIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_734_, 0, v_f_730_);
v___x_735_ = lean_io_bind_task(v_x_729_, v___f_734_, v_prio_731_, v_sync_732_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___boxed(lean_object* v_x_736_, lean_object* v_f_737_, lean_object* v_prio_738_, lean_object* v_sync_739_, lean_object* v_a_740_){
_start:
{
uint8_t v_sync_boxed_741_; lean_object* v_res_742_; 
v_sync_boxed_741_ = lean_unbox(v_sync_739_);
v_res_742_ = l_Std_Async_AsyncTask_bindIO___redArg(v_x_736_, v_f_737_, v_prio_738_, v_sync_boxed_741_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO(lean_object* v_00_u03b1_743_, lean_object* v_00_u03b2_744_, lean_object* v_x_745_, lean_object* v_f_746_, lean_object* v_prio_747_, uint8_t v_sync_748_){
_start:
{
lean_object* v___f_750_; lean_object* v___x_751_; 
v___f_750_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bindIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_750_, 0, v_f_746_);
v___x_751_ = lean_io_bind_task(v_x_745_, v___f_750_, v_prio_747_, v_sync_748_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___boxed(lean_object* v_00_u03b1_752_, lean_object* v_00_u03b2_753_, lean_object* v_x_754_, lean_object* v_f_755_, lean_object* v_prio_756_, lean_object* v_sync_757_, lean_object* v_a_758_){
_start:
{
uint8_t v_sync_boxed_759_; lean_object* v_res_760_; 
v_sync_boxed_759_ = lean_unbox(v_sync_757_);
v_res_760_ = l_Std_Async_AsyncTask_bindIO(v_00_u03b1_752_, v_00_u03b2_753_, v_x_754_, v_f_755_, v_prio_756_, v_sync_boxed_759_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___redArg(lean_object* v_f_761_, lean_object* v_x_762_, lean_object* v_prio_763_, uint8_t v_sync_764_){
_start:
{
lean_object* v___f_766_; lean_object* v___x_767_; 
v___f_766_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_766_, 0, v_f_761_);
v___x_767_ = lean_io_map_task(v___f_766_, v_x_762_, v_prio_763_, v_sync_764_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___redArg___boxed(lean_object* v_f_768_, lean_object* v_x_769_, lean_object* v_prio_770_, lean_object* v_sync_771_, lean_object* v_a_772_){
_start:
{
uint8_t v_sync_boxed_773_; lean_object* v_res_774_; 
v_sync_boxed_773_ = lean_unbox(v_sync_771_);
v_res_774_ = l_Std_Async_AsyncTask_mapTaskIO___redArg(v_f_768_, v_x_769_, v_prio_770_, v_sync_boxed_773_);
return v_res_774_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO(lean_object* v_00_u03b1_775_, lean_object* v_00_u03b2_776_, lean_object* v_f_777_, lean_object* v_x_778_, lean_object* v_prio_779_, uint8_t v_sync_780_){
_start:
{
lean_object* v___f_782_; lean_object* v___x_783_; 
v___f_782_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_782_, 0, v_f_777_);
v___x_783_ = lean_io_map_task(v___f_782_, v_x_778_, v_prio_779_, v_sync_780_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___boxed(lean_object* v_00_u03b1_784_, lean_object* v_00_u03b2_785_, lean_object* v_f_786_, lean_object* v_x_787_, lean_object* v_prio_788_, lean_object* v_sync_789_, lean_object* v_a_790_){
_start:
{
uint8_t v_sync_boxed_791_; lean_object* v_res_792_; 
v_sync_boxed_791_ = lean_unbox(v_sync_789_);
v_res_792_ = l_Std_Async_AsyncTask_mapTaskIO(v_00_u03b1_784_, v_00_u03b2_785_, v_f_786_, v_x_787_, v_prio_788_, v_sync_boxed_791_);
return v_res_792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_block___redArg(lean_object* v_x_793_){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = lean_task_get_own(v_x_793_);
if (lean_obj_tag(v___x_795_) == 0)
{
lean_object* v_a_796_; uint8_t v_tag_797_; 
v_a_796_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_a_796_);
lean_dec_ref_known(v___x_795_, 1);
v_tag_797_ = 1;
struct lean_results_1 _res = {v_a_796_, v_tag_797_};
return _res;
}
else
{
lean_object* v_a_798_; uint8_t v_tag_799_; 
v_a_798_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_a_798_);
lean_dec_ref_known(v___x_795_, 1);
v_tag_799_ = 0;
struct lean_results_1 _res = {v_a_798_, v_tag_799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___redArg___boxed(lean_object* v_x_800_, lean_object* v_a_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l_Std_Async_AsyncTask_block___redArg(v_x_800_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_block(lean_object* v_00_u03b1_803_, lean_object* v_x_804_){
_start:
{
return l_Std_Async_AsyncTask_block___redArg(v_x_804_);
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___boxed(lean_object* v_00_u03b1_808_, lean_object* v_x_809_, lean_object* v_a_810_){
_start:
{
lean_object* v_res_811_; 
{
struct lean_results_1 _res = l_Std_Async_AsyncTask_block(v_00_u03b1_808_, v_x_809_);
v_res_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_811_, 0, _res.v0);
}
return v_res_811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_ofPromise___redArg___lam__0(lean_object* v_error_812_, lean_object* v_x_813_){
_start:
{
if (!lean_is_scalar(v_x_813_))
{
lean_object* v_val_816_; 
lean_dec_ref(v_error_812_);
v_val_816_ = lean_ctor_get(v_x_813_, 0);
lean_inc(v_val_816_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_val_816_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_val_816_);
lean_dec_ref(v_val_816_);
return _res;
}
else
{
lean_object* v___x_814_; uint8_t v_tag_815_; 
v___x_814_ = lean_mk_io_user_error(v_error_812_);
v_tag_815_ = 0;
struct lean_results_1 _res = {v___x_814_, v_tag_815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed(lean_object* v_error_817_, lean_object* v_x_818_){
_start:
{
lean_object* v_res_819_; 
{
struct lean_results_1 _res = l_Std_Async_AsyncTask_ofPromise___redArg___lam__0(v_error_817_, v_x_818_);
v_res_819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_819_, 0, _res.v0);
}
lean_dec(v_x_818_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg(lean_object* v_x_820_, lean_object* v_error_821_){
_start:
{
lean_object* v___f_822_; lean_object* v___x_823_; lean_object* v___x_824_; uint8_t v___x_825_; lean_object* v___x_826_; 
v___f_822_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_822_, 0, v_error_821_);
v___x_823_ = lean_io_promise_result_opt(v_x_820_);
v___x_824_ = lean_unsigned_to_nat(0u);
v___x_825_ = 1;
v___x_826_ = lean_task_map(v___f_822_, v___x_823_, v___x_824_, v___x_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___boxed(lean_object* v_x_827_, lean_object* v_error_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l_Std_Async_AsyncTask_ofPromise___redArg(v_x_827_, v_error_828_);
lean_dec(v_x_827_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise(lean_object* v_00_u03b1_830_, lean_object* v_x_831_, lean_object* v_error_832_){
_start:
{
lean_object* v___f_833_; lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; lean_object* v___x_837_; 
v___f_833_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_833_, 0, v_error_832_);
v___x_834_ = lean_io_promise_result_opt(v_x_831_);
v___x_835_ = lean_unsigned_to_nat(0u);
v___x_836_ = 1;
v___x_837_ = lean_task_map(v___f_833_, v___x_834_, v___x_835_, v___x_836_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___boxed(lean_object* v_00_u03b1_838_, lean_object* v_x_839_, lean_object* v_error_840_){
_start:
{
lean_object* v_res_841_; 
v_res_841_ = l_Std_Async_AsyncTask_ofPromise(v_00_u03b1_838_, v_x_839_, v_error_840_);
lean_dec(v_x_839_);
return v_res_841_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0(lean_object* v_error_842_, lean_object* v_x_843_){
_start:
{
if (!lean_is_scalar(v_x_843_))
{
lean_object* v_val_846_; uint8_t v_tag_847_; 
lean_dec_ref(v_error_842_);
v_val_846_ = lean_ctor_get(v_x_843_, 0);
v_tag_847_ = 1;
lean_inc(v_val_846_);
struct lean_results_1 _res = {v_val_846_, v_tag_847_};
return _res;
}
else
{
lean_object* v___x_844_; uint8_t v_tag_845_; 
v___x_844_ = lean_mk_io_user_error(v_error_842_);
v_tag_845_ = 0;
struct lean_results_1 _res = {v___x_844_, v_tag_845_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0___boxed(lean_object* v_error_848_, lean_object* v_x_849_){
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0(v_error_848_, v_x_849_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec(v_x_849_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg(lean_object* v_x_851_, lean_object* v_error_852_){
_start:
{
lean_object* v___f_853_; lean_object* v___x_854_; lean_object* v___x_855_; uint8_t v___x_856_; lean_object* v___x_857_; 
v___f_853_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_853_, 0, v_error_852_);
v___x_854_ = lean_io_promise_result_opt(v_x_851_);
v___x_855_ = lean_unsigned_to_nat(0u);
v___x_856_ = 1;
v___x_857_ = lean_task_map(v___f_853_, v___x_854_, v___x_855_, v___x_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg___boxed(lean_object* v_x_858_, lean_object* v_error_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_Std_Async_AsyncTask_ofPurePromise___redArg(v_x_858_, v_error_859_);
lean_dec(v_x_858_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise(lean_object* v_00_u03b1_861_, lean_object* v_x_862_, lean_object* v_error_863_){
_start:
{
lean_object* v___f_864_; lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v___x_867_; lean_object* v___x_868_; 
v___f_864_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_864_, 0, v_error_863_);
v___x_865_ = lean_io_promise_result_opt(v_x_862_);
v___x_866_ = lean_unsigned_to_nat(0u);
v___x_867_ = 1;
v___x_868_ = lean_task_map(v___f_864_, v___x_865_, v___x_866_, v___x_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___boxed(lean_object* v_00_u03b1_869_, lean_object* v_x_870_, lean_object* v_error_871_){
_start:
{
lean_object* v_res_872_; 
v_res_872_ = l_Std_Async_AsyncTask_ofPurePromise(v_00_u03b1_869_, v_x_870_, v_error_871_);
lean_dec(v_x_870_);
return v_res_872_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_AsyncTask_getState___redArg(lean_object* v_x_873_){
_start:
{
uint8_t v___x_875_; 
v___x_875_ = lean_io_get_task_state(v_x_873_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_getState___redArg___boxed(lean_object* v_x_876_, lean_object* v_a_877_){
_start:
{
uint8_t v_res_878_; lean_object* v_r_879_; 
v_res_878_ = l_Std_Async_AsyncTask_getState___redArg(v_x_876_);
lean_dec_ref(v_x_876_);
v_r_879_ = lean_box(v_res_878_);
return v_r_879_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_AsyncTask_getState(lean_object* v_00_u03b1_880_, lean_object* v_x_881_){
_start:
{
uint8_t v___x_883_; 
v___x_883_ = lean_io_get_task_state(v_x_881_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_getState___boxed(lean_object* v_00_u03b1_884_, lean_object* v_x_885_, lean_object* v_a_886_){
_start:
{
uint8_t v_res_887_; lean_object* v_r_888_; 
v_res_887_ = l_Std_Async_AsyncTask_getState(v_00_u03b1_884_, v_x_885_);
lean_dec_ref(v_x_885_);
v_r_888_ = lean_box(v_res_887_);
return v_r_888_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___redArg(lean_object* v_x_889_){
_start:
{
lean_object* v___x_890_; 
v___x_890_ = lean_obj_tag_nat(v_x_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___redArg___boxed(lean_object* v_x_891_){
_start:
{
lean_object* v_res_892_; 
v_res_892_ = l_Std_Async_MaybeTask_ctorIdx___impl___redArg(v_x_891_);
lean_dec_ref(v_x_891_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl(lean_object* v_00_u03b1_893_, lean_object* v_x_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = lean_obj_tag_nat(v_x_894_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___boxed(lean_object* v_00_u03b1_896_, lean_object* v_x_897_){
_start:
{
lean_object* v_res_898_; 
v_res_898_ = l_Std_Async_MaybeTask_ctorIdx___impl(v_00_u03b1_896_, v_x_897_);
lean_dec_ref(v_x_897_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim___redArg(lean_object* v_t_899_, lean_object* v_k_900_){
_start:
{
if (lean_ptr_tag(v_t_899_) == 0)
{
lean_object* v_a_901_; lean_object* v___x_902_; 
v_a_901_ = lean_ctor_get(v_t_899_, 0);
lean_inc(v_a_901_);
lean_dec_ref_known(v_t_899_, 1);
v___x_902_ = lean_apply_1(v_k_900_, v_a_901_);
return v___x_902_;
}
else
{
lean_object* v_a_903_; lean_object* v___x_904_; 
v_a_903_ = lean_ctor_get(v_t_899_, 0);
lean_inc_ref(v_a_903_);
lean_dec_ref_known(v_t_899_, 1);
v___x_904_ = lean_apply_1(v_k_900_, v_a_903_);
return v___x_904_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim(lean_object* v_00_u03b1_905_, lean_object* v_motive_906_, lean_object* v_ctorIdx_907_, lean_object* v_t_908_, lean_object* v_h_909_, lean_object* v_k_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_908_, v_k_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim___boxed(lean_object* v_00_u03b1_912_, lean_object* v_motive_913_, lean_object* v_ctorIdx_914_, lean_object* v_t_915_, lean_object* v_h_916_, lean_object* v_k_917_){
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l_Std_Async_MaybeTask_ctorElim(v_00_u03b1_912_, v_motive_913_, v_ctorIdx_914_, v_t_915_, v_h_916_, v_k_917_);
lean_dec(v_ctorIdx_914_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_pure_elim___redArg(lean_object* v_t_919_, lean_object* v_pure_920_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_919_, v_pure_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_pure_elim(lean_object* v_00_u03b1_922_, lean_object* v_motive_923_, lean_object* v_t_924_, lean_object* v_h_925_, lean_object* v_pure_926_){
_start:
{
lean_object* v___x_927_; 
v___x_927_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_924_, v_pure_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ofTask_elim___redArg(lean_object* v_t_928_, lean_object* v_ofTask_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_928_, v_ofTask_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ofTask_elim(lean_object* v_00_u03b1_931_, lean_object* v_motive_932_, lean_object* v_t_933_, lean_object* v_h_934_, lean_object* v_ofTask_935_){
_start:
{
lean_object* v___x_936_; 
v___x_936_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_933_, v_ofTask_935_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_toTask___redArg(lean_object* v_x_937_){
_start:
{
if (lean_ptr_tag(v_x_937_) == 0)
{
lean_object* v_a_938_; lean_object* v___x_939_; 
v_a_938_ = lean_ctor_get(v_x_937_, 0);
lean_inc(v_a_938_);
lean_dec_ref_known(v_x_937_, 1);
v___x_939_ = lean_task_pure(v_a_938_);
return v___x_939_;
}
else
{
lean_object* v_a_940_; 
v_a_940_ = lean_ctor_get(v_x_937_, 0);
lean_inc_ref(v_a_940_);
lean_dec_ref_known(v_x_937_, 1);
return v_a_940_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_toTask(lean_object* v_00_u03b1_941_, lean_object* v_x_942_){
_start:
{
if (lean_ptr_tag(v_x_942_) == 0)
{
lean_object* v_a_943_; lean_object* v___x_944_; 
v_a_943_ = lean_ctor_get(v_x_942_, 0);
lean_inc(v_a_943_);
lean_dec_ref_known(v_x_942_, 1);
v___x_944_ = lean_task_pure(v_a_943_);
return v___x_944_;
}
else
{
lean_object* v_a_945_; 
v_a_945_ = lean_ctor_get(v_x_942_, 0);
lean_inc_ref(v_a_945_);
lean_dec_ref_known(v_x_942_, 1);
return v_a_945_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_get___redArg(lean_object* v_x_946_){
_start:
{
if (lean_ptr_tag(v_x_946_) == 0)
{
lean_object* v_a_947_; 
v_a_947_ = lean_ctor_get(v_x_946_, 0);
lean_inc(v_a_947_);
lean_dec_ref_known(v_x_946_, 1);
return v_a_947_;
}
else
{
lean_object* v_a_948_; lean_object* v___x_949_; 
v_a_948_ = lean_ctor_get(v_x_946_, 0);
lean_inc_ref(v_a_948_);
lean_dec_ref_known(v_x_946_, 1);
v___x_949_ = lean_task_get_own(v_a_948_);
return v___x_949_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_get(lean_object* v_00_u03b1_950_, lean_object* v_x_951_){
_start:
{
if (lean_ptr_tag(v_x_951_) == 0)
{
lean_object* v_a_952_; 
v_a_952_ = lean_ctor_get(v_x_951_, 0);
lean_inc(v_a_952_);
lean_dec_ref_known(v_x_951_, 1);
return v_a_952_;
}
else
{
lean_object* v_a_953_; lean_object* v___x_954_; 
v_a_953_ = lean_ctor_get(v_x_951_, 0);
lean_inc_ref(v_a_953_);
lean_dec_ref_known(v_x_951_, 1);
v___x_954_ = lean_task_get_own(v_a_953_);
return v___x_954_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___redArg(lean_object* v_f_955_, lean_object* v_prio_956_, uint8_t v_sync_957_, lean_object* v_x_958_){
_start:
{
if (lean_ptr_tag(v_x_958_) == 0)
{
lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_967_; 
lean_dec(v_prio_956_);
v_a_959_ = lean_ctor_get(v_x_958_, 0);
v_isSharedCheck_967_ = !lean_is_exclusive(v_x_958_);
if (v_isSharedCheck_967_ == 0)
{
v___x_961_ = v_x_958_;
v_isShared_962_ = v_isSharedCheck_967_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_dec(v_x_958_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_967_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_963_; lean_object* v___x_965_; 
v___x_963_ = lean_apply_1(v_f_955_, v_a_959_);
if (v_isShared_962_ == 0)
{
lean_ctor_set(v___x_961_, 0, v___x_963_);
v___x_965_ = v___x_961_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v___x_963_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
return v___x_965_;
}
}
}
else
{
lean_object* v_a_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_976_; 
v_a_968_ = lean_ctor_get(v_x_958_, 0);
v_isSharedCheck_976_ = !lean_is_exclusive(v_x_958_);
if (v_isSharedCheck_976_ == 0)
{
v___x_970_ = v_x_958_;
v_isShared_971_ = v_isSharedCheck_976_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_a_968_);
lean_dec(v_x_958_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_976_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_972_; lean_object* v___x_974_; 
v___x_972_ = lean_task_map(v_f_955_, v_a_968_, v_prio_956_, v_sync_957_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 0, v___x_972_);
v___x_974_ = v___x_970_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v___x_972_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
return v___x_974_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___redArg___boxed(lean_object* v_f_977_, lean_object* v_prio_978_, lean_object* v_sync_979_, lean_object* v_x_980_){
_start:
{
uint8_t v_sync_boxed_981_; lean_object* v_res_982_; 
v_sync_boxed_981_ = lean_unbox(v_sync_979_);
v_res_982_ = l_Std_Async_MaybeTask_map___redArg(v_f_977_, v_prio_978_, v_sync_boxed_981_, v_x_980_);
return v_res_982_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map(lean_object* v_00_u03b1_983_, lean_object* v_00_u03b2_984_, lean_object* v_f_985_, lean_object* v_prio_986_, uint8_t v_sync_987_, lean_object* v_x_988_){
_start:
{
if (lean_ptr_tag(v_x_988_) == 0)
{
lean_object* v_a_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_997_; 
lean_dec(v_prio_986_);
v_a_989_ = lean_ctor_get(v_x_988_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v_x_988_);
if (v_isSharedCheck_997_ == 0)
{
v___x_991_ = v_x_988_;
v_isShared_992_ = v_isSharedCheck_997_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_a_989_);
lean_dec(v_x_988_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_997_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___x_995_; 
v___x_993_ = lean_apply_1(v_f_985_, v_a_989_);
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 0, v___x_993_);
v___x_995_ = v___x_991_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_993_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
else
{
lean_object* v_a_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1006_; 
v_a_998_ = lean_ctor_get(v_x_988_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v_x_988_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_1000_ = v_x_988_;
v_isShared_1001_ = v_isSharedCheck_1006_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_a_998_);
lean_dec(v_x_988_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1006_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1002_; lean_object* v___x_1004_; 
v___x_1002_ = lean_task_map(v_f_985_, v_a_998_, v_prio_986_, v_sync_987_);
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 0, v___x_1002_);
v___x_1004_ = v___x_1000_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v___x_1002_);
v___x_1004_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
return v___x_1004_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___boxed(lean_object* v_00_u03b1_1007_, lean_object* v_00_u03b2_1008_, lean_object* v_f_1009_, lean_object* v_prio_1010_, lean_object* v_sync_1011_, lean_object* v_x_1012_){
_start:
{
uint8_t v_sync_boxed_1013_; lean_object* v_res_1014_; 
v_sync_boxed_1013_ = lean_unbox(v_sync_1011_);
v_res_1014_ = l_Std_Async_MaybeTask_map(v_00_u03b1_1007_, v_00_u03b2_1008_, v_f_1009_, v_prio_1010_, v_sync_boxed_1013_, v_x_1012_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg___lam__0(lean_object* v_f_1015_, lean_object* v_x_1016_){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = lean_apply_1(v_f_1015_, v_x_1016_);
if (lean_ptr_tag(v___x_1017_) == 0)
{
lean_object* v_a_1018_; lean_object* v___x_1019_; 
v_a_1018_ = lean_ctor_get(v___x_1017_, 0);
lean_inc(v_a_1018_);
lean_dec_ref_known(v___x_1017_, 1);
v___x_1019_ = lean_task_pure(v_a_1018_);
return v___x_1019_;
}
else
{
lean_object* v_a_1020_; 
v_a_1020_ = lean_ctor_get(v___x_1017_, 0);
lean_inc_ref(v_a_1020_);
lean_dec_ref_known(v___x_1017_, 1);
return v_a_1020_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg(lean_object* v_t_1021_, lean_object* v_f_1022_, lean_object* v_prio_1023_, uint8_t v_sync_1024_){
_start:
{
if (lean_ptr_tag(v_t_1021_) == 0)
{
lean_object* v_a_1025_; lean_object* v___x_1026_; 
lean_dec(v_prio_1023_);
v_a_1025_ = lean_ctor_get(v_t_1021_, 0);
lean_inc(v_a_1025_);
lean_dec_ref_known(v_t_1021_, 1);
v___x_1026_ = lean_apply_1(v_f_1022_, v_a_1025_);
return v___x_1026_;
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1036_; 
v_a_1027_ = lean_ctor_get(v_t_1021_, 0);
v_isSharedCheck_1036_ = !lean_is_exclusive(v_t_1021_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1029_ = v_t_1021_;
v_isShared_1030_ = v_isSharedCheck_1036_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v_t_1021_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1036_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___f_1031_; lean_object* v___x_1032_; lean_object* v___x_1034_; 
v___f_1031_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1031_, 0, v_f_1022_);
v___x_1032_ = lean_task_bind(v_a_1027_, v___f_1031_, v_prio_1023_, v_sync_1024_);
if (v_isShared_1030_ == 0)
{
lean_ctor_set(v___x_1029_, 0, v___x_1032_);
v___x_1034_ = v___x_1029_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v___x_1032_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
return v___x_1034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg___boxed(lean_object* v_t_1037_, lean_object* v_f_1038_, lean_object* v_prio_1039_, lean_object* v_sync_1040_){
_start:
{
uint8_t v_sync_boxed_1041_; lean_object* v_res_1042_; 
v_sync_boxed_1041_ = lean_unbox(v_sync_1040_);
v_res_1042_ = l_Std_Async_MaybeTask_bind___redArg(v_t_1037_, v_f_1038_, v_prio_1039_, v_sync_boxed_1041_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind(lean_object* v_00_u03b1_1043_, lean_object* v_00_u03b2_1044_, lean_object* v_t_1045_, lean_object* v_f_1046_, lean_object* v_prio_1047_, uint8_t v_sync_1048_){
_start:
{
if (lean_ptr_tag(v_t_1045_) == 0)
{
lean_object* v_a_1049_; lean_object* v___x_1050_; 
lean_dec(v_prio_1047_);
v_a_1049_ = lean_ctor_get(v_t_1045_, 0);
lean_inc(v_a_1049_);
lean_dec_ref_known(v_t_1045_, 1);
v___x_1050_ = lean_apply_1(v_f_1046_, v_a_1049_);
return v___x_1050_;
}
else
{
lean_object* v_a_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1060_; 
v_a_1051_ = lean_ctor_get(v_t_1045_, 0);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_t_1045_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1053_ = v_t_1045_;
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_a_1051_);
lean_dec(v_t_1045_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___f_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
v___f_1055_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1055_, 0, v_f_1046_);
v___x_1056_ = lean_task_bind(v_a_1051_, v___f_1055_, v_prio_1047_, v_sync_1048_);
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 0, v___x_1056_);
v___x_1058_ = v___x_1053_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1056_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___boxed(lean_object* v_00_u03b1_1061_, lean_object* v_00_u03b2_1062_, lean_object* v_t_1063_, lean_object* v_f_1064_, lean_object* v_prio_1065_, lean_object* v_sync_1066_){
_start:
{
uint8_t v_sync_boxed_1067_; lean_object* v_res_1068_; 
v_sync_boxed_1067_ = lean_unbox(v_sync_1066_);
v_res_1068_ = l_Std_Async_MaybeTask_bind(v_00_u03b1_1061_, v_00_u03b2_1062_, v_t_1063_, v_f_1064_, v_prio_1065_, v_sync_boxed_1067_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask___redArg___lam__0(lean_object* v_x_1069_){
_start:
{
if (lean_ptr_tag(v_x_1069_) == 0)
{
lean_object* v_a_1070_; lean_object* v___x_1071_; 
v_a_1070_ = lean_ctor_get(v_x_1069_, 0);
lean_inc(v_a_1070_);
lean_dec_ref_known(v_x_1069_, 1);
v___x_1071_ = lean_task_pure(v_a_1070_);
return v___x_1071_;
}
else
{
lean_object* v_a_1072_; 
v_a_1072_ = lean_ctor_get(v_x_1069_, 0);
lean_inc_ref(v_a_1072_);
lean_dec_ref_known(v_x_1069_, 1);
return v_a_1072_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask___redArg(lean_object* v_t_1074_){
_start:
{
lean_object* v___f_1075_; lean_object* v___x_1076_; uint8_t v___x_1077_; lean_object* v___x_1078_; 
v___f_1075_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1076_ = lean_unsigned_to_nat(0u);
v___x_1077_ = 1;
v___x_1078_ = lean_task_bind(v_t_1074_, v___f_1075_, v___x_1076_, v___x_1077_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask(lean_object* v_00_u03b1_1079_, lean_object* v_t_1080_){
_start:
{
lean_object* v___f_1081_; lean_object* v___x_1082_; uint8_t v___x_1083_; lean_object* v___x_1084_; 
v___f_1081_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1082_ = lean_unsigned_to_nat(0u);
v___x_1083_ = 1;
v___x_1084_ = lean_task_bind(v_t_1080_, v___f_1081_, v___x_1082_, v___x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instFunctor___lam__0(lean_object* v_00_u03b1_1085_, lean_object* v_00_u03b2_1086_, lean_object* v_f_1087_, lean_object* v___y_1088_){
_start:
{
if (lean_ptr_tag(v___y_1088_) == 0)
{
lean_object* v_a_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1097_; 
v_a_1089_ = lean_ctor_get(v___y_1088_, 0);
v_isSharedCheck_1097_ = !lean_is_exclusive(v___y_1088_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1091_ = v___y_1088_;
v_isShared_1092_ = v_isSharedCheck_1097_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_a_1089_);
lean_dec(v___y_1088_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1097_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1093_; lean_object* v___x_1095_; 
v___x_1093_ = lean_apply_1(v_f_1087_, v_a_1089_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 0, v___x_1093_);
v___x_1095_ = v___x_1091_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1093_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
else
{
lean_object* v_a_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1108_; 
v_a_1098_ = lean_ctor_get(v___y_1088_, 0);
v_isSharedCheck_1108_ = !lean_is_exclusive(v___y_1088_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1100_ = v___y_1088_;
v_isShared_1101_ = v_isSharedCheck_1108_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_a_1098_);
lean_dec(v___y_1088_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1108_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1102_; uint8_t v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1106_; 
v___x_1102_ = lean_unsigned_to_nat(0u);
v___x_1103_ = 0;
v___x_1104_ = lean_task_map(v_f_1087_, v_a_1098_, v___x_1102_, v___x_1103_);
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 0, v___x_1104_);
v___x_1106_ = v___x_1100_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v___x_1104_);
v___x_1106_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
return v___x_1106_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instFunctor___lam__1(lean_object* v___f_1109_, lean_object* v_00_u03b1_1110_, lean_object* v_00_u03b2_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v___x_1114_; lean_object* v___x_1115_; 
v___x_1114_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_1114_, 0, lean_box(0));
lean_closure_set(v___x_1114_, 1, lean_box(0));
lean_closure_set(v___x_1114_, 2, v___y_1112_);
v___x_1115_ = lean_apply_4(v___f_1109_, lean_box(0), lean_box(0), v___x_1114_, v___y_1113_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__0(lean_object* v_00_u03b1_1123_, lean_object* v___y_1124_){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1125_, 0, v___y_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__1(lean_object* v_x_1126_, lean_object* v_y_1127_){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = lean_box(0);
v___x_1129_ = lean_apply_1(v_x_1126_, v___x_1128_);
if (lean_ptr_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1138_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1138_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1132_ = v___x_1129_;
v_isShared_1133_ = v_isSharedCheck_1138_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_a_1130_);
lean_dec(v___x_1129_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1138_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1134_; lean_object* v___x_1136_; 
v___x_1134_ = lean_apply_1(v_y_1127_, v_a_1130_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 0, v___x_1134_);
v___x_1136_ = v___x_1132_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v___x_1134_);
v___x_1136_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
return v___x_1136_;
}
}
}
else
{
lean_object* v_a_1139_; lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1149_; 
v_a_1139_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1149_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1149_ == 0)
{
v___x_1141_ = v___x_1129_;
v_isShared_1142_ = v_isSharedCheck_1149_;
goto v_resetjp_1140_;
}
else
{
lean_inc(v_a_1139_);
lean_dec(v___x_1129_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1149_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
lean_object* v___x_1143_; uint8_t v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1147_; 
v___x_1143_ = lean_unsigned_to_nat(0u);
v___x_1144_ = 0;
v___x_1145_ = lean_task_map(v_y_1127_, v_a_1139_, v___x_1143_, v___x_1144_);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 0, v___x_1145_);
v___x_1147_ = v___x_1141_;
goto v_reusejp_1146_;
}
else
{
lean_object* v_reuseFailAlloc_1148_; 
v_reuseFailAlloc_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1148_, 0, v___x_1145_);
v___x_1147_ = v_reuseFailAlloc_1148_;
goto v_reusejp_1146_;
}
v_reusejp_1146_:
{
return v___x_1147_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__2(lean_object* v___f_1150_, lean_object* v_x_1151_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = lean_apply_1(v___f_1150_, v_x_1151_);
if (lean_ptr_tag(v___x_1152_) == 0)
{
lean_object* v_a_1153_; lean_object* v___x_1154_; 
v_a_1153_ = lean_ctor_get(v___x_1152_, 0);
lean_inc(v_a_1153_);
lean_dec_ref_known(v___x_1152_, 1);
v___x_1154_ = lean_task_pure(v_a_1153_);
return v___x_1154_;
}
else
{
lean_object* v_a_1155_; 
v_a_1155_ = lean_ctor_get(v___x_1152_, 0);
lean_inc_ref(v_a_1155_);
lean_dec_ref_known(v___x_1152_, 1);
return v_a_1155_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__3(lean_object* v_00_u03b1_1156_, lean_object* v_00_u03b2_1157_, lean_object* v_f_1158_, lean_object* v_x_1159_){
_start:
{
lean_object* v___f_1160_; 
lean_inc_ref(v_x_1159_);
v___f_1160_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__1), 2, 1);
lean_closure_set(v___f_1160_, 0, v_x_1159_);
if (lean_ptr_tag(v_f_1158_) == 0)
{
lean_object* v_a_1161_; lean_object* v___x_1162_; 
lean_dec_ref(v___f_1160_);
v_a_1161_ = lean_ctor_get(v_f_1158_, 0);
lean_inc(v_a_1161_);
lean_dec_ref_known(v_f_1158_, 1);
v___x_1162_ = l_Std_Async_MaybeTask_instMonad___lam__1(v_x_1159_, v_a_1161_);
return v___x_1162_;
}
else
{
lean_object* v_a_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1174_; 
lean_dec_ref(v_x_1159_);
v_a_1163_ = lean_ctor_get(v_f_1158_, 0);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_f_1158_);
if (v_isSharedCheck_1174_ == 0)
{
v___x_1165_ = v_f_1158_;
v_isShared_1166_ = v_isSharedCheck_1174_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_a_1163_);
lean_dec(v_f_1158_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1174_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___f_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1172_; 
v___f_1167_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__2), 2, 1);
lean_closure_set(v___f_1167_, 0, v___f_1160_);
v___x_1168_ = lean_unsigned_to_nat(0u);
v___x_1169_ = 0;
v___x_1170_ = lean_task_bind(v_a_1163_, v___f_1167_, v___x_1168_, v___x_1169_);
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 0, v___x_1170_);
v___x_1172_ = v___x_1165_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v___x_1170_);
v___x_1172_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
return v___x_1172_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__5(lean_object* v_00_u03b1_1175_, lean_object* v_00_u03b2_1176_, lean_object* v_t_1177_, lean_object* v_f_1178_){
_start:
{
if (lean_ptr_tag(v_t_1177_) == 0)
{
lean_object* v_a_1179_; lean_object* v___x_1180_; 
v_a_1179_ = lean_ctor_get(v_t_1177_, 0);
lean_inc(v_a_1179_);
lean_dec_ref_known(v_t_1177_, 1);
v___x_1180_ = lean_apply_1(v_f_1178_, v_a_1179_);
return v___x_1180_;
}
else
{
lean_object* v_a_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1192_; 
v_a_1181_ = lean_ctor_get(v_t_1177_, 0);
v_isSharedCheck_1192_ = !lean_is_exclusive(v_t_1177_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1183_ = v_t_1177_;
v_isShared_1184_ = v_isSharedCheck_1192_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_a_1181_);
lean_dec(v_t_1177_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1192_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___f_1185_; lean_object* v___x_1186_; uint8_t v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1190_; 
v___f_1185_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1185_, 0, v_f_1178_);
v___x_1186_ = lean_unsigned_to_nat(0u);
v___x_1187_ = 0;
v___x_1188_ = lean_task_bind(v_a_1181_, v___f_1185_, v___x_1186_, v___x_1187_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 0, v___x_1188_);
v___x_1190_ = v___x_1183_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v___x_1188_);
v___x_1190_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
return v___x_1190_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__4(lean_object* v_a_1193_, lean_object* v_x_1194_){
_start:
{
lean_object* v___x_1195_; 
v___x_1195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1195_, 0, v_a_1193_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__4___boxed(lean_object* v_a_1196_, lean_object* v_x_1197_){
_start:
{
lean_object* v_res_1198_; 
v_res_1198_ = l_Std_Async_MaybeTask_instMonad___lam__4(v_a_1196_, v_x_1197_);
lean_dec(v_x_1197_);
return v_res_1198_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__6(lean_object* v_y_1199_, lean_object* v___f_1200_, lean_object* v_a_1201_){
_start:
{
lean_object* v___f_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___f_1202_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__4___boxed), 2, 1);
lean_closure_set(v___f_1202_, 0, v_a_1201_);
v___x_1203_ = lean_box(0);
v___x_1204_ = lean_apply_1(v_y_1199_, v___x_1203_);
v___x_1205_ = lean_apply_4(v___f_1200_, lean_box(0), lean_box(0), v___x_1204_, v___f_1202_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__7(lean_object* v___f_1206_, lean_object* v_00_u03b1_1207_, lean_object* v_00_u03b2_1208_, lean_object* v_x_1209_, lean_object* v_y_1210_){
_start:
{
lean_object* v___f_1211_; lean_object* v___x_1212_; 
lean_inc_ref(v___f_1206_);
v___f_1211_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__6), 3, 2);
lean_closure_set(v___f_1211_, 0, v_y_1210_);
lean_closure_set(v___f_1211_, 1, v___f_1206_);
v___x_1212_ = lean_apply_4(v___f_1206_, lean_box(0), lean_box(0), v_x_1209_, v___f_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__8(lean_object* v_y_1213_, lean_object* v_x_1214_){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1215_ = lean_box(0);
v___x_1216_ = lean_apply_1(v_y_1213_, v___x_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__8___boxed(lean_object* v_y_1217_, lean_object* v_x_1218_){
_start:
{
lean_object* v_res_1219_; 
v_res_1219_ = l_Std_Async_MaybeTask_instMonad___lam__8(v_y_1217_, v_x_1218_);
lean_dec(v_x_1218_);
return v_res_1219_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__9(lean_object* v___f_1220_, lean_object* v_x_1221_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = lean_apply_1(v___f_1220_, v_x_1221_);
if (lean_ptr_tag(v___x_1222_) == 0)
{
lean_object* v_a_1223_; lean_object* v___x_1224_; 
v_a_1223_ = lean_ctor_get(v___x_1222_, 0);
lean_inc(v_a_1223_);
lean_dec_ref_known(v___x_1222_, 1);
v___x_1224_ = lean_task_pure(v_a_1223_);
return v___x_1224_;
}
else
{
lean_object* v_a_1225_; 
v_a_1225_ = lean_ctor_get(v___x_1222_, 0);
lean_inc_ref(v_a_1225_);
lean_dec_ref_known(v___x_1222_, 1);
return v_a_1225_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__10(lean_object* v_00_u03b1_1226_, lean_object* v_00_u03b2_1227_, lean_object* v_x_1228_, lean_object* v_y_1229_){
_start:
{
lean_object* v___f_1230_; 
lean_inc_ref(v_y_1229_);
v___f_1230_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__8___boxed), 2, 1);
lean_closure_set(v___f_1230_, 0, v_y_1229_);
if (lean_ptr_tag(v_x_1228_) == 0)
{
lean_object* v_a_1231_; lean_object* v___x_1232_; 
lean_dec_ref(v___f_1230_);
v_a_1231_ = lean_ctor_get(v_x_1228_, 0);
lean_inc(v_a_1231_);
lean_dec_ref_known(v_x_1228_, 1);
v___x_1232_ = l_Std_Async_MaybeTask_instMonad___lam__8(v_y_1229_, v_a_1231_);
lean_dec(v_a_1231_);
return v___x_1232_;
}
else
{
lean_object* v_a_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1244_; 
lean_dec_ref(v_y_1229_);
v_a_1233_ = lean_ctor_get(v_x_1228_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v_x_1228_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1235_ = v_x_1228_;
v_isShared_1236_ = v_isSharedCheck_1244_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_a_1233_);
lean_dec(v_x_1228_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1244_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
lean_object* v___f_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1242_; 
v___f_1237_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__9), 2, 1);
lean_closure_set(v___f_1237_, 0, v___f_1230_);
v___x_1238_ = lean_unsigned_to_nat(0u);
v___x_1239_ = 0;
v___x_1240_ = lean_task_bind(v_a_1233_, v___f_1237_, v___x_1238_, v___x_1239_);
if (v_isShared_1236_ == 0)
{
lean_ctor_set(v___x_1235_, 0, v___x_1240_);
v___x_1242_ = v___x_1235_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v___x_1240_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___redArg(lean_object* v_x_1261_){
_start:
{
lean_object* v___x_1263_; 
v___x_1263_ = lean_apply_1(v_x_1261_, lean_box(0));
return v___x_1263_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___redArg___boxed(lean_object* v_x_1264_, lean_object* v_a_1265_){
_start:
{
lean_object* v_res_1266_; 
v_res_1266_ = l_Std_Async_BaseAsync_mk___redArg(v_x_1264_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk(lean_object* v_00_u03b1_1267_, lean_object* v_x_1268_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = lean_apply_1(v_x_1268_, lean_box(0));
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_x_1272_, lean_object* v_a_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l_Std_Async_BaseAsync_mk(v_00_u03b1_1271_, v_x_1272_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___redArg(lean_object* v_x_1275_){
_start:
{
lean_object* v___x_1277_; 
v___x_1277_ = lean_apply_1(v_x_1275_, lean_box(0));
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___redArg___boxed(lean_object* v_x_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_res_1280_; 
v_res_1280_ = l_Std_Async_BaseAsync_toRawBaseIO___redArg(v_x_1278_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO(lean_object* v_00_u03b1_1281_, lean_object* v_x_1282_){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = lean_apply_1(v_x_1282_, lean_box(0));
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___boxed(lean_object* v_00_u03b1_1285_, lean_object* v_x_1286_, lean_object* v_a_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_Std_Async_BaseAsync_toRawBaseIO(v_00_u03b1_1285_, v_x_1286_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___redArg(lean_object* v_x_1289_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_apply_1(v_x_1289_, lean_box(0));
if (lean_ptr_tag(v___x_1291_) == 0)
{
lean_object* v_a_1292_; lean_object* v___x_1293_; 
v_a_1292_ = lean_ctor_get(v___x_1291_, 0);
lean_inc(v_a_1292_);
lean_dec_ref_known(v___x_1291_, 1);
v___x_1293_ = lean_task_pure(v_a_1292_);
return v___x_1293_;
}
else
{
lean_object* v_a_1294_; 
v_a_1294_ = lean_ctor_get(v___x_1291_, 0);
lean_inc_ref(v_a_1294_);
lean_dec_ref_known(v___x_1291_, 1);
return v_a_1294_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___redArg___boxed(lean_object* v_x_1295_, lean_object* v_a_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l_Std_Async_BaseAsync_toBaseIO___redArg(v_x_1295_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO(lean_object* v_00_u03b1_1298_, lean_object* v_x_1299_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = lean_apply_1(v_x_1299_, lean_box(0));
if (lean_ptr_tag(v___x_1301_) == 0)
{
lean_object* v_a_1302_; lean_object* v___x_1303_; 
v_a_1302_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1302_);
lean_dec_ref_known(v___x_1301_, 1);
v___x_1303_ = lean_task_pure(v_a_1302_);
return v___x_1303_;
}
else
{
lean_object* v_a_1304_; 
v_a_1304_ = lean_ctor_get(v___x_1301_, 0);
lean_inc_ref(v_a_1304_);
lean_dec_ref_known(v___x_1301_, 1);
return v_a_1304_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___boxed(lean_object* v_00_u03b1_1305_, lean_object* v_x_1306_, lean_object* v_a_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Std_Async_BaseAsync_toBaseIO(v_00_u03b1_1305_, v_x_1306_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___redArg(lean_object* v_x_1309_){
_start:
{
lean_object* v___x_1311_; 
v___x_1311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1311_, 0, v_x_1309_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___redArg___boxed(lean_object* v_x_1312_, lean_object* v_a_1313_){
_start:
{
lean_object* v_res_1314_; 
v_res_1314_ = l_Std_Async_BaseAsync_ofTask___redArg(v_x_1312_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask(lean_object* v_00_u03b1_1315_, lean_object* v_x_1316_){
_start:
{
lean_object* v___x_1318_; 
v___x_1318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1318_, 0, v_x_1316_);
return v___x_1318_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___boxed(lean_object* v_00_u03b1_1319_, lean_object* v_x_1320_, lean_object* v_a_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_Std_Async_BaseAsync_ofTask(v_00_u03b1_1319_, v_x_1320_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___redArg(lean_object* v_a_1323_){
_start:
{
lean_object* v___x_1325_; 
v___x_1325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1325_, 0, v_a_1323_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___redArg___boxed(lean_object* v_a_1326_, lean_object* v_a_1327_){
_start:
{
lean_object* v_res_1328_; 
v_res_1328_ = l_Std_Async_BaseAsync_pure___redArg(v_a_1326_);
return v_res_1328_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure(lean_object* v_00_u03b1_1329_, lean_object* v_a_1330_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1332_, 0, v_a_1330_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___boxed(lean_object* v_00_u03b1_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Std_Async_BaseAsync_pure(v_00_u03b1_1333_, v_a_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___redArg(lean_object* v_f_1337_, lean_object* v_self_1338_, lean_object* v_prio_1339_, uint8_t v_sync_1340_){
_start:
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_apply_1(v_self_1338_, lean_box(0));
if (lean_ptr_tag(v___x_1342_) == 0)
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1351_; 
lean_dec(v_prio_1339_);
v_a_1343_ = lean_ctor_get(v___x_1342_, 0);
v_isSharedCheck_1351_ = !lean_is_exclusive(v___x_1342_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1345_ = v___x_1342_;
v_isShared_1346_ = v_isSharedCheck_1351_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v___x_1342_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1351_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1347_; lean_object* v___x_1349_; 
v___x_1347_ = lean_apply_1(v_f_1337_, v_a_1343_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 0, v___x_1347_);
v___x_1349_ = v___x_1345_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1350_; 
v_reuseFailAlloc_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1350_, 0, v___x_1347_);
v___x_1349_ = v_reuseFailAlloc_1350_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
return v___x_1349_;
}
}
}
else
{
lean_object* v_a_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1360_; 
v_a_1352_ = lean_ctor_get(v___x_1342_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v___x_1342_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1354_ = v___x_1342_;
v_isShared_1355_ = v_isSharedCheck_1360_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_a_1352_);
lean_dec(v___x_1342_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1360_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1356_; lean_object* v___x_1358_; 
v___x_1356_ = lean_task_map(v_f_1337_, v_a_1352_, v_prio_1339_, v_sync_1340_);
if (v_isShared_1355_ == 0)
{
lean_ctor_set(v___x_1354_, 0, v___x_1356_);
v___x_1358_ = v___x_1354_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v___x_1356_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
return v___x_1358_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___redArg___boxed(lean_object* v_f_1361_, lean_object* v_self_1362_, lean_object* v_prio_1363_, lean_object* v_sync_1364_, lean_object* v_a_1365_){
_start:
{
uint8_t v_sync_boxed_1366_; lean_object* v_res_1367_; 
v_sync_boxed_1366_ = lean_unbox(v_sync_1364_);
v_res_1367_ = l_Std_Async_BaseAsync_map___redArg(v_f_1361_, v_self_1362_, v_prio_1363_, v_sync_boxed_1366_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map(lean_object* v_00_u03b1_1368_, lean_object* v_00_u03b2_1369_, lean_object* v_f_1370_, lean_object* v_self_1371_, lean_object* v_prio_1372_, uint8_t v_sync_1373_){
_start:
{
lean_object* v___x_1375_; 
v___x_1375_ = lean_apply_1(v_self_1371_, lean_box(0));
if (lean_ptr_tag(v___x_1375_) == 0)
{
lean_object* v_a_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1384_; 
lean_dec(v_prio_1372_);
v_a_1376_ = lean_ctor_get(v___x_1375_, 0);
v_isSharedCheck_1384_ = !lean_is_exclusive(v___x_1375_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1378_ = v___x_1375_;
v_isShared_1379_ = v_isSharedCheck_1384_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_a_1376_);
lean_dec(v___x_1375_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1384_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1380_; lean_object* v___x_1382_; 
v___x_1380_ = lean_apply_1(v_f_1370_, v_a_1376_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 0, v___x_1380_);
v___x_1382_ = v___x_1378_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v___x_1380_);
v___x_1382_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
return v___x_1382_;
}
}
}
else
{
lean_object* v_a_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1393_; 
v_a_1385_ = lean_ctor_get(v___x_1375_, 0);
v_isSharedCheck_1393_ = !lean_is_exclusive(v___x_1375_);
if (v_isSharedCheck_1393_ == 0)
{
v___x_1387_ = v___x_1375_;
v_isShared_1388_ = v_isSharedCheck_1393_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_a_1385_);
lean_dec(v___x_1375_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1393_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v___x_1389_; lean_object* v___x_1391_; 
v___x_1389_ = lean_task_map(v_f_1370_, v_a_1385_, v_prio_1372_, v_sync_1373_);
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 0, v___x_1389_);
v___x_1391_ = v___x_1387_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v___x_1389_);
v___x_1391_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
return v___x_1391_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___boxed(lean_object* v_00_u03b1_1394_, lean_object* v_00_u03b2_1395_, lean_object* v_f_1396_, lean_object* v_self_1397_, lean_object* v_prio_1398_, lean_object* v_sync_1399_, lean_object* v_a_1400_){
_start:
{
uint8_t v_sync_boxed_1401_; lean_object* v_res_1402_; 
v_sync_boxed_1401_ = lean_unbox(v_sync_1399_);
v_res_1402_ = l_Std_Async_BaseAsync_map(v_00_u03b1_1394_, v_00_u03b2_1395_, v_f_1396_, v_self_1397_, v_prio_1398_, v_sync_boxed_1401_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0(lean_object* v_f_1403_, lean_object* v_a_1404_){
_start:
{
lean_object* v___x_1406_; 
v___x_1406_ = lean_apply_2(v_f_1403_, v_a_1404_, lean_box(0));
if (lean_ptr_tag(v___x_1406_) == 0)
{
lean_object* v_a_1407_; lean_object* v___x_1408_; 
v_a_1407_ = lean_ctor_get(v___x_1406_, 0);
lean_inc(v_a_1407_);
lean_dec_ref_known(v___x_1406_, 1);
v___x_1408_ = lean_task_pure(v_a_1407_);
return v___x_1408_;
}
else
{
lean_object* v_a_1409_; 
v_a_1409_ = lean_ctor_get(v___x_1406_, 0);
lean_inc_ref(v_a_1409_);
lean_dec_ref_known(v___x_1406_, 1);
return v_a_1409_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0___boxed(lean_object* v_f_1410_, lean_object* v_a_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v_res_1413_; 
v_res_1413_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0(v_f_1410_, v_a_1411_);
return v_res_1413_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(lean_object* v_prio_1414_, uint8_t v_sync_1415_, lean_object* v_t_1416_, lean_object* v_f_1417_){
_start:
{
if (lean_ptr_tag(v_t_1416_) == 0)
{
lean_object* v_a_1419_; lean_object* v___x_1420_; 
lean_dec(v_prio_1414_);
v_a_1419_ = lean_ctor_get(v_t_1416_, 0);
lean_inc(v_a_1419_);
lean_dec_ref_known(v_t_1416_, 1);
v___x_1420_ = lean_apply_2(v_f_1417_, v_a_1419_, lean_box(0));
return v___x_1420_;
}
else
{
lean_object* v_a_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1430_; 
v_a_1421_ = lean_ctor_get(v_t_1416_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v_t_1416_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1423_ = v_t_1416_;
v_isShared_1424_ = v_isSharedCheck_1430_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_a_1421_);
lean_dec(v_t_1416_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1430_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___f_1425_; lean_object* v___x_1426_; lean_object* v___x_1428_; 
v___f_1425_ = lean_alloc_closure((void*)(l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1425_, 0, v_f_1417_);
v___x_1426_ = lean_io_bind_task(v_a_1421_, v___f_1425_, v_prio_1414_, v_sync_1415_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 0, v___x_1426_);
v___x_1428_ = v___x_1423_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v___x_1426_);
v___x_1428_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
return v___x_1428_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___boxed(lean_object* v_prio_1431_, lean_object* v_sync_1432_, lean_object* v_t_1433_, lean_object* v_f_1434_, lean_object* v_a_1435_){
_start:
{
uint8_t v_sync_boxed_1436_; lean_object* v_res_1437_; 
v_sync_boxed_1436_ = lean_unbox(v_sync_1432_);
v_res_1437_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1431_, v_sync_boxed_1436_, v_t_1433_, v_f_1434_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object* v_00_u03b1_1438_, lean_object* v_00_u03b2_1439_, lean_object* v_prio_1440_, uint8_t v_sync_1441_, lean_object* v_t_1442_, lean_object* v_f_1443_){
_start:
{
lean_object* v___x_1445_; 
v___x_1445_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1440_, v_sync_1441_, v_t_1442_, v_f_1443_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___boxed(lean_object* v_00_u03b1_1446_, lean_object* v_00_u03b2_1447_, lean_object* v_prio_1448_, lean_object* v_sync_1449_, lean_object* v_t_1450_, lean_object* v_f_1451_, lean_object* v_a_1452_){
_start:
{
uint8_t v_sync_boxed_1453_; lean_object* v_res_1454_; 
v_sync_boxed_1453_ = lean_unbox(v_sync_1449_);
v_res_1454_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(v_00_u03b1_1446_, v_00_u03b2_1447_, v_prio_1448_, v_sync_boxed_1453_, v_t_1450_, v_f_1451_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___redArg(lean_object* v_self_1455_, lean_object* v_f_1456_, lean_object* v_prio_1457_, uint8_t v_sync_1458_){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = lean_apply_1(v_self_1455_, lean_box(0));
v___x_1461_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1457_, v_sync_1458_, v___x_1460_, v_f_1456_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___redArg___boxed(lean_object* v_self_1462_, lean_object* v_f_1463_, lean_object* v_prio_1464_, lean_object* v_sync_1465_, lean_object* v_a_1466_){
_start:
{
uint8_t v_sync_boxed_1467_; lean_object* v_res_1468_; 
v_sync_boxed_1467_ = lean_unbox(v_sync_1465_);
v_res_1468_ = l_Std_Async_BaseAsync_bind___redArg(v_self_1462_, v_f_1463_, v_prio_1464_, v_sync_boxed_1467_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind(lean_object* v_00_u03b1_1469_, lean_object* v_00_u03b2_1470_, lean_object* v_self_1471_, lean_object* v_f_1472_, lean_object* v_prio_1473_, uint8_t v_sync_1474_){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = lean_apply_1(v_self_1471_, lean_box(0));
v___x_1477_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1473_, v_sync_1474_, v___x_1476_, v_f_1472_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___boxed(lean_object* v_00_u03b1_1478_, lean_object* v_00_u03b2_1479_, lean_object* v_self_1480_, lean_object* v_f_1481_, lean_object* v_prio_1482_, lean_object* v_sync_1483_, lean_object* v_a_1484_){
_start:
{
uint8_t v_sync_boxed_1485_; lean_object* v_res_1486_; 
v_sync_boxed_1485_ = lean_unbox(v_sync_1483_);
v_res_1486_ = l_Std_Async_BaseAsync_bind(v_00_u03b1_1478_, v_00_u03b2_1479_, v_self_1480_, v_f_1481_, v_prio_1482_, v_sync_boxed_1485_);
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___redArg(lean_object* v_x_1487_){
_start:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1489_ = lean_apply_1(v_x_1487_, lean_box(0));
v___x_1490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___redArg___boxed(lean_object* v_x_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v_res_1493_; 
v_res_1493_ = l_Std_Async_BaseAsync_lift___redArg(v_x_1491_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift(lean_object* v_00_u03b1_1494_, lean_object* v_x_1495_){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1497_ = lean_apply_1(v_x_1495_, lean_box(0));
v___x_1498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1498_, 0, v___x_1497_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___boxed(lean_object* v_00_u03b1_1499_, lean_object* v_x_1500_, lean_object* v_a_1501_){
_start:
{
lean_object* v_res_1502_; 
v_res_1502_ = l_Std_Async_BaseAsync_lift(v_00_u03b1_1499_, v_x_1500_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___redArg(lean_object* v_self_1503_){
_start:
{
lean_object* v_val_1506_; lean_object* v___x_1508_; 
v___x_1508_ = lean_apply_1(v_self_1503_, lean_box(0));
if (lean_ptr_tag(v___x_1508_) == 0)
{
lean_object* v_a_1509_; lean_object* v___x_1510_; 
v_a_1509_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_a_1509_);
lean_dec_ref_known(v___x_1508_, 1);
v___x_1510_ = lean_task_pure(v_a_1509_);
v_val_1506_ = v___x_1510_;
goto v___jp_1505_;
}
else
{
lean_object* v_a_1511_; 
v_a_1511_ = lean_ctor_get(v___x_1508_, 0);
lean_inc_ref(v_a_1511_);
lean_dec_ref_known(v___x_1508_, 1);
v_val_1506_ = v_a_1511_;
goto v___jp_1505_;
}
v___jp_1505_:
{
lean_object* v___x_1507_; 
v___x_1507_ = lean_task_get_own(v_val_1506_);
return v___x_1507_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___redArg___boxed(lean_object* v_self_1512_, lean_object* v_a_1513_){
_start:
{
lean_object* v_res_1514_; 
v_res_1514_ = l_Std_Async_BaseAsync_wait___redArg(v_self_1512_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait(lean_object* v_00_u03b1_1515_, lean_object* v_self_1516_){
_start:
{
lean_object* v_val_1519_; lean_object* v___x_1521_; 
v___x_1521_ = lean_apply_1(v_self_1516_, lean_box(0));
if (lean_ptr_tag(v___x_1521_) == 0)
{
lean_object* v_a_1522_; lean_object* v___x_1523_; 
v_a_1522_ = lean_ctor_get(v___x_1521_, 0);
lean_inc(v_a_1522_);
lean_dec_ref_known(v___x_1521_, 1);
v___x_1523_ = lean_task_pure(v_a_1522_);
v_val_1519_ = v___x_1523_;
goto v___jp_1518_;
}
else
{
lean_object* v_a_1524_; 
v_a_1524_ = lean_ctor_get(v___x_1521_, 0);
lean_inc_ref(v_a_1524_);
lean_dec_ref_known(v___x_1521_, 1);
v_val_1519_ = v_a_1524_;
goto v___jp_1518_;
}
v___jp_1518_:
{
lean_object* v___x_1520_; 
v___x_1520_ = lean_task_get_own(v_val_1519_);
return v___x_1520_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___boxed(lean_object* v_00_u03b1_1525_, lean_object* v_self_1526_, lean_object* v_a_1527_){
_start:
{
lean_object* v_res_1528_; 
v_res_1528_ = l_Std_Async_BaseAsync_wait(v_00_u03b1_1525_, v_self_1526_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___redArg(lean_object* v_x_1529_, lean_object* v_prio_1530_){
_start:
{
lean_object* v___f_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; lean_object* v___x_1537_; 
v___f_1532_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1533_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1533_, 0, lean_box(0));
lean_closure_set(v___x_1533_, 1, v_x_1529_);
v___x_1534_ = lean_io_as_task(v___x_1533_, v_prio_1530_);
v___x_1535_ = lean_unsigned_to_nat(0u);
v___x_1536_ = 1;
v___x_1537_ = lean_task_bind(v___x_1534_, v___f_1532_, v___x_1535_, v___x_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___redArg___boxed(lean_object* v_x_1538_, lean_object* v_prio_1539_, lean_object* v_a_1540_){
_start:
{
lean_object* v_res_1541_; 
v_res_1541_ = l_Std_Async_BaseAsync_asTask___redArg(v_x_1538_, v_prio_1539_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask(lean_object* v_00_u03b1_1542_, lean_object* v_x_1543_, lean_object* v_prio_1544_){
_start:
{
lean_object* v___f_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; lean_object* v___x_1551_; 
v___f_1546_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1547_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1547_, 0, lean_box(0));
lean_closure_set(v___x_1547_, 1, v_x_1543_);
v___x_1548_ = lean_io_as_task(v___x_1547_, v_prio_1544_);
v___x_1549_ = lean_unsigned_to_nat(0u);
v___x_1550_ = 1;
v___x_1551_ = lean_task_bind(v___x_1548_, v___f_1546_, v___x_1549_, v___x_1550_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___boxed(lean_object* v_00_u03b1_1552_, lean_object* v_x_1553_, lean_object* v_prio_1554_, lean_object* v_a_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l_Std_Async_BaseAsync_asTask(v_00_u03b1_1552_, v_x_1553_, v_prio_1554_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___redArg(lean_object* v_t_1557_){
_start:
{
lean_object* v___x_1559_; 
v___x_1559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1559_, 0, v_t_1557_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___redArg___boxed(lean_object* v_t_1560_, lean_object* v_a_1561_){
_start:
{
lean_object* v_res_1562_; 
v_res_1562_ = l_Std_Async_BaseAsync_await___redArg(v_t_1560_);
return v_res_1562_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await(lean_object* v_00_u03b1_1563_, lean_object* v_t_1564_){
_start:
{
lean_object* v___x_1566_; 
v___x_1566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1566_, 0, v_t_1564_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___boxed(lean_object* v_00_u03b1_1567_, lean_object* v_t_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l_Std_Async_BaseAsync_await(v_00_u03b1_1567_, v_t_1568_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___redArg(lean_object* v_self_1571_, lean_object* v_prio_1572_){
_start:
{
lean_object* v___f_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; uint8_t v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___f_1574_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1575_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1575_, 0, lean_box(0));
lean_closure_set(v___x_1575_, 1, v_self_1571_);
v___x_1576_ = lean_io_as_task(v___x_1575_, v_prio_1572_);
v___x_1577_ = lean_unsigned_to_nat(0u);
v___x_1578_ = 1;
v___x_1579_ = lean_task_bind(v___x_1576_, v___f_1574_, v___x_1577_, v___x_1578_);
v___x_1580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1579_);
return v___x_1580_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___redArg___boxed(lean_object* v_self_1581_, lean_object* v_prio_1582_, lean_object* v_a_1583_){
_start:
{
lean_object* v_res_1584_; 
v_res_1584_ = l_Std_Async_BaseAsync_async___redArg(v_self_1581_, v_prio_1582_);
return v_res_1584_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async(lean_object* v_00_u03b1_1585_, lean_object* v_self_1586_, lean_object* v_prio_1587_){
_start:
{
lean_object* v___f_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___f_1589_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1590_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1590_, 0, lean_box(0));
lean_closure_set(v___x_1590_, 1, v_self_1586_);
v___x_1591_ = lean_io_as_task(v___x_1590_, v_prio_1587_);
v___x_1592_ = lean_unsigned_to_nat(0u);
v___x_1593_ = 1;
v___x_1594_ = lean_task_bind(v___x_1591_, v___f_1589_, v___x_1592_, v___x_1593_);
v___x_1595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1594_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___boxed(lean_object* v_00_u03b1_1596_, lean_object* v_self_1597_, lean_object* v_prio_1598_, lean_object* v_a_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Std_Async_BaseAsync_async(v_00_u03b1_1596_, v_self_1597_, v_prio_1598_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__0(lean_object* v_00_u03b1_1601_, lean_object* v_00_u03b2_1602_, lean_object* v_f_1603_, lean_object* v_self_1604_){
_start:
{
lean_object* v___x_1606_; uint8_t v___x_1607_; lean_object* v___x_1608_; 
v___x_1606_ = lean_unsigned_to_nat(0u);
v___x_1607_ = 0;
v___x_1608_ = lean_apply_1(v_self_1604_, lean_box(0));
if (lean_ptr_tag(v___x_1608_) == 0)
{
lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1617_; 
v_a_1609_ = lean_ctor_get(v___x_1608_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v___x_1608_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1611_ = v___x_1608_;
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_dec(v___x_1608_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1613_; lean_object* v___x_1615_; 
v___x_1613_ = lean_apply_1(v_f_1603_, v_a_1609_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 0, v___x_1613_);
v___x_1615_ = v___x_1611_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
else
{
lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1626_; 
v_a_1618_ = lean_ctor_get(v___x_1608_, 0);
v_isSharedCheck_1626_ = !lean_is_exclusive(v___x_1608_);
if (v_isSharedCheck_1626_ == 0)
{
v___x_1620_ = v___x_1608_;
v_isShared_1621_ = v_isSharedCheck_1626_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v___x_1608_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1626_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1622_; lean_object* v___x_1624_; 
v___x_1622_ = lean_task_map(v_f_1603_, v_a_1618_, v___x_1606_, v___x_1607_);
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1622_);
v___x_1624_ = v___x_1620_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___x_1622_);
v___x_1624_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
return v___x_1624_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__0___boxed(lean_object* v_00_u03b1_1627_, lean_object* v_00_u03b2_1628_, lean_object* v_f_1629_, lean_object* v_self_1630_, lean_object* v___y_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l_Std_Async_BaseAsync_instFunctor___lam__0(v_00_u03b1_1627_, v_00_u03b2_1628_, v_f_1629_, v_self_1630_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__1(lean_object* v___f_1633_, lean_object* v_00_u03b1_1634_, lean_object* v_00_u03b2_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; 
v___x_1639_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_1639_, 0, lean_box(0));
lean_closure_set(v___x_1639_, 1, lean_box(0));
lean_closure_set(v___x_1639_, 2, v___y_1636_);
v___x_1640_ = lean_apply_5(v___f_1633_, lean_box(0), lean_box(0), v___x_1639_, v___y_1637_, lean_box(0));
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__1___boxed(lean_object* v___f_1641_, lean_object* v_00_u03b1_1642_, lean_object* v_00_u03b2_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
lean_object* v_res_1647_; 
v_res_1647_ = l_Std_Async_BaseAsync_instFunctor___lam__1(v___f_1641_, v_00_u03b1_1642_, v_00_u03b2_1643_, v___y_1644_, v___y_1645_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__0(lean_object* v_x_1655_, lean_object* v_y_1656_){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; uint8_t v___x_1660_; lean_object* v___x_1661_; 
v___x_1658_ = lean_box(0);
v___x_1659_ = lean_unsigned_to_nat(0u);
v___x_1660_ = 0;
v___x_1661_ = lean_apply_2(v_x_1655_, v___x_1658_, lean_box(0));
if (lean_ptr_tag(v___x_1661_) == 0)
{
lean_object* v_a_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1670_; 
v_a_1662_ = lean_ctor_get(v___x_1661_, 0);
v_isSharedCheck_1670_ = !lean_is_exclusive(v___x_1661_);
if (v_isSharedCheck_1670_ == 0)
{
v___x_1664_ = v___x_1661_;
v_isShared_1665_ = v_isSharedCheck_1670_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_a_1662_);
lean_dec(v___x_1661_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1670_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v___x_1666_; lean_object* v___x_1668_; 
v___x_1666_ = lean_apply_1(v_y_1656_, v_a_1662_);
if (v_isShared_1665_ == 0)
{
lean_ctor_set(v___x_1664_, 0, v___x_1666_);
v___x_1668_ = v___x_1664_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v___x_1666_);
v___x_1668_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
return v___x_1668_;
}
}
}
else
{
lean_object* v_a_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1679_; 
v_a_1671_ = lean_ctor_get(v___x_1661_, 0);
v_isSharedCheck_1679_ = !lean_is_exclusive(v___x_1661_);
if (v_isSharedCheck_1679_ == 0)
{
v___x_1673_ = v___x_1661_;
v_isShared_1674_ = v_isSharedCheck_1679_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_a_1671_);
lean_dec(v___x_1661_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1679_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1675_; lean_object* v___x_1677_; 
v___x_1675_ = lean_task_map(v_y_1656_, v_a_1671_, v___x_1659_, v___x_1660_);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 0, v___x_1675_);
v___x_1677_ = v___x_1673_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1675_);
v___x_1677_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
return v___x_1677_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__0___boxed(lean_object* v_x_1680_, lean_object* v_y_1681_, lean_object* v___y_1682_){
_start:
{
lean_object* v_res_1683_; 
v_res_1683_ = l_Std_Async_BaseAsync_instMonad___lam__0(v_x_1680_, v_y_1681_);
return v_res_1683_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__1(lean_object* v_00_u03b1_1684_, lean_object* v_00_u03b2_1685_, lean_object* v_f_1686_, lean_object* v_x_1687_){
_start:
{
lean_object* v___f_1689_; lean_object* v___x_1690_; uint8_t v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___f_1689_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1689_, 0, v_x_1687_);
v___x_1690_ = lean_unsigned_to_nat(0u);
v___x_1691_ = 0;
v___x_1692_ = lean_apply_1(v_f_1686_, lean_box(0));
v___x_1693_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1690_, v___x_1691_, v___x_1692_, v___f_1689_);
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__1___boxed(lean_object* v_00_u03b1_1694_, lean_object* v_00_u03b2_1695_, lean_object* v_f_1696_, lean_object* v_x_1697_, lean_object* v___y_1698_){
_start:
{
lean_object* v_res_1699_; 
v_res_1699_ = l_Std_Async_BaseAsync_instMonad___lam__1(v_00_u03b1_1694_, v_00_u03b2_1695_, v_f_1696_, v_x_1697_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__2(lean_object* v_00_u03b1_1700_, lean_object* v_00_u03b2_1701_, lean_object* v_self_1702_, lean_object* v_f_1703_){
_start:
{
lean_object* v___x_1705_; uint8_t v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1705_ = lean_unsigned_to_nat(0u);
v___x_1706_ = 0;
v___x_1707_ = lean_apply_1(v_self_1702_, lean_box(0));
v___x_1708_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1705_, v___x_1706_, v___x_1707_, v_f_1703_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__2___boxed(lean_object* v_00_u03b1_1709_, lean_object* v_00_u03b2_1710_, lean_object* v_self_1711_, lean_object* v_f_1712_, lean_object* v___y_1713_){
_start:
{
lean_object* v_res_1714_; 
v_res_1714_ = l_Std_Async_BaseAsync_instMonad___lam__2(v_00_u03b1_1709_, v_00_u03b2_1710_, v_self_1711_, v_f_1712_);
return v_res_1714_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__3(lean_object* v_a_1715_, lean_object* v_x_1716_){
_start:
{
lean_object* v___x_1718_; 
v___x_1718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1718_, 0, v_a_1715_);
return v___x_1718_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__3___boxed(lean_object* v_a_1719_, lean_object* v_x_1720_, lean_object* v___y_1721_){
_start:
{
lean_object* v_res_1722_; 
v_res_1722_ = l_Std_Async_BaseAsync_instMonad___lam__3(v_a_1719_, v_x_1720_);
lean_dec(v_x_1720_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__4(lean_object* v_y_1723_, lean_object* v___f_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v___f_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___f_1727_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1727_, 0, v_a_1725_);
v___x_1728_ = lean_box(0);
v___x_1729_ = lean_apply_1(v_y_1723_, v___x_1728_);
v___x_1730_ = lean_apply_5(v___f_1724_, lean_box(0), lean_box(0), v___x_1729_, v___f_1727_, lean_box(0));
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__4___boxed(lean_object* v_y_1731_, lean_object* v___f_1732_, lean_object* v_a_1733_, lean_object* v___y_1734_){
_start:
{
lean_object* v_res_1735_; 
v_res_1735_ = l_Std_Async_BaseAsync_instMonad___lam__4(v_y_1731_, v___f_1732_, v_a_1733_);
return v_res_1735_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__5(lean_object* v___f_1736_, lean_object* v_00_u03b1_1737_, lean_object* v_00_u03b2_1738_, lean_object* v_x_1739_, lean_object* v_y_1740_){
_start:
{
lean_object* v___f_1742_; lean_object* v___x_1743_; 
lean_inc_ref(v___f_1736_);
v___f_1742_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__4___boxed), 4, 2);
lean_closure_set(v___f_1742_, 0, v_y_1740_);
lean_closure_set(v___f_1742_, 1, v___f_1736_);
v___x_1743_ = lean_apply_5(v___f_1736_, lean_box(0), lean_box(0), v_x_1739_, v___f_1742_, lean_box(0));
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__5___boxed(lean_object* v___f_1744_, lean_object* v_00_u03b1_1745_, lean_object* v_00_u03b2_1746_, lean_object* v_x_1747_, lean_object* v_y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_res_1750_; 
v_res_1750_ = l_Std_Async_BaseAsync_instMonad___lam__5(v___f_1744_, v_00_u03b1_1745_, v_00_u03b2_1746_, v_x_1747_, v_y_1748_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__6(lean_object* v_y_1751_, lean_object* v_x_1752_){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = lean_box(0);
v___x_1755_ = lean_apply_2(v_y_1751_, v___x_1754_, lean_box(0));
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__6___boxed(lean_object* v_y_1756_, lean_object* v_x_1757_, lean_object* v___y_1758_){
_start:
{
lean_object* v_res_1759_; 
v_res_1759_ = l_Std_Async_BaseAsync_instMonad___lam__6(v_y_1756_, v_x_1757_);
lean_dec(v_x_1757_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__7(lean_object* v_00_u03b1_1760_, lean_object* v_00_u03b2_1761_, lean_object* v_x_1762_, lean_object* v_y_1763_){
_start:
{
lean_object* v___f_1765_; lean_object* v___x_1766_; uint8_t v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; 
v___f_1765_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__6___boxed), 3, 1);
lean_closure_set(v___f_1765_, 0, v_y_1763_);
v___x_1766_ = lean_unsigned_to_nat(0u);
v___x_1767_ = 0;
v___x_1768_ = lean_apply_1(v_x_1762_, lean_box(0));
v___x_1769_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1766_, v___x_1767_, v___x_1768_, v___f_1765_);
return v___x_1769_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__7___boxed(lean_object* v_00_u03b1_1770_, lean_object* v_00_u03b2_1771_, lean_object* v_x_1772_, lean_object* v_y_1773_, lean_object* v___y_1774_){
_start:
{
lean_object* v_res_1775_; 
v_res_1775_ = l_Std_Async_BaseAsync_instMonad___lam__7(v_00_u03b1_1770_, v_00_u03b2_1771_, v_x_1772_, v_y_1773_);
return v_res_1775_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1(lean_object* v___f_1796_, lean_object* v_00_u03b1_1797_, lean_object* v_t_1798_, lean_object* v_prio_1799_){
_start:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; uint8_t v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
v___x_1801_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1801_, 0, lean_box(0));
lean_closure_set(v___x_1801_, 1, v_t_1798_);
v___x_1802_ = lean_io_as_task(v___x_1801_, v_prio_1799_);
v___x_1803_ = lean_unsigned_to_nat(0u);
v___x_1804_ = 1;
v___x_1805_ = lean_task_bind(v___x_1802_, v___f_1796_, v___x_1803_, v___x_1804_);
v___x_1806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1806_, 0, v___x_1805_);
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1___boxed(lean_object* v___f_1807_, lean_object* v_00_u03b1_1808_, lean_object* v_t_1809_, lean_object* v_prio_1810_, lean_object* v___y_1811_){
_start:
{
lean_object* v_res_1812_; 
v_res_1812_ = l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1(v___f_1807_, v_00_u03b1_1808_, v_t_1809_, v_prio_1810_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instInhabited___redArg(lean_object* v_inst_1816_){
_start:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1817_, 0, v_inst_1816_);
v___x_1818_ = lean_alloc_closure((void*)(l_instMonadBaseIO___aux__5___boxed), 3, 2);
lean_closure_set(v___x_1818_, 0, lean_box(0));
lean_closure_set(v___x_1818_, 1, v___x_1817_);
v___x_1819_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_mk___boxed), 3, 2);
lean_closure_set(v___x_1819_, 0, lean_box(0));
lean_closure_set(v___x_1819_, 1, v___x_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instInhabited(lean_object* v_00_u03b1_1820_, lean_object* v_inst_1821_){
_start:
{
lean_object* v___x_1822_; 
v___x_1822_ = l_Std_Async_BaseAsync_instInhabited___redArg(v_inst_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__0(lean_object* v_res_1823_, lean_object* v_snd_1824_){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1825_, 0, v_res_1823_);
lean_ctor_set(v___x_1825_, 1, v_snd_1824_);
return v___x_1825_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__1(lean_object* v_f_1826_, lean_object* v_res_1827_){
_start:
{
lean_object* v___f_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; lean_object* v___x_1833_; 
lean_inc_n(v_res_1827_, 2);
v___f_1829_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonadFinally___lam__0), 2, 1);
lean_closure_set(v___f_1829_, 0, v_res_1827_);
v___x_1830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1830_, 0, v_res_1827_);
v___x_1831_ = lean_unsigned_to_nat(0u);
v___x_1832_ = 0;
v___x_1833_ = lean_apply_2(v_f_1826_, v___x_1830_, lean_box(0));
if (lean_ptr_tag(v___x_1833_) == 0)
{
lean_object* v_a_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1842_; 
lean_dec_ref(v___f_1829_);
v_a_1834_ = lean_ctor_get(v___x_1833_, 0);
v_isSharedCheck_1842_ = !lean_is_exclusive(v___x_1833_);
if (v_isSharedCheck_1842_ == 0)
{
v___x_1836_ = v___x_1833_;
v_isShared_1837_ = v_isSharedCheck_1842_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_a_1834_);
lean_dec(v___x_1833_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1842_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; lean_object* v___x_1840_; 
v___x_1838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1838_, 0, v_res_1827_);
lean_ctor_set(v___x_1838_, 1, v_a_1834_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 0, v___x_1838_);
v___x_1840_ = v___x_1836_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1838_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
}
}
}
else
{
lean_object* v_a_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1851_; 
lean_dec(v_res_1827_);
v_a_1843_ = lean_ctor_get(v___x_1833_, 0);
v_isSharedCheck_1851_ = !lean_is_exclusive(v___x_1833_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1845_ = v___x_1833_;
v_isShared_1846_ = v_isSharedCheck_1851_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_a_1843_);
lean_dec(v___x_1833_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1851_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v___x_1847_; lean_object* v___x_1849_; 
v___x_1847_ = lean_task_map(v___f_1829_, v_a_1843_, v___x_1831_, v___x_1832_);
if (v_isShared_1846_ == 0)
{
lean_ctor_set(v___x_1845_, 0, v___x_1847_);
v___x_1849_ = v___x_1845_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v___x_1847_);
v___x_1849_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
return v___x_1849_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__1___boxed(lean_object* v_f_1852_, lean_object* v_res_1853_, lean_object* v___y_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l_Std_Async_BaseAsync_instMonadFinally___lam__1(v_f_1852_, v_res_1853_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__2(lean_object* v_00_u03b1_1856_, lean_object* v_00_u03b2_1857_, lean_object* v_x_1858_, lean_object* v_f_1859_){
_start:
{
lean_object* v___f_1861_; lean_object* v___x_1862_; uint8_t v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; 
v___f_1861_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonadFinally___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1861_, 0, v_f_1859_);
v___x_1862_ = lean_unsigned_to_nat(0u);
v___x_1863_ = 0;
v___x_1864_ = lean_apply_1(v_x_1858_, lean_box(0));
v___x_1865_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1862_, v___x_1863_, v___x_1864_, v___f_1861_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__2___boxed(lean_object* v_00_u03b1_1866_, lean_object* v_00_u03b2_1867_, lean_object* v_x_1868_, lean_object* v_f_1869_, lean_object* v___y_1870_){
_start:
{
lean_object* v_res_1871_; 
v_res_1871_ = l_Std_Async_BaseAsync_instMonadFinally___lam__2(v_00_u03b1_1866_, v_00_u03b2_1867_, v_x_1868_, v_f_1869_);
return v_res_1871_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___redArg(lean_object* v_except_1874_){
_start:
{
lean_object* v_a_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1883_; 
v_a_1876_ = lean_ctor_get(v_except_1874_, 0);
v_isSharedCheck_1883_ = !lean_is_exclusive(v_except_1874_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1878_ = v_except_1874_;
v_isShared_1879_ = v_isSharedCheck_1883_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_a_1876_);
lean_dec(v_except_1874_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1883_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1881_; 
if (v_isShared_1879_ == 0)
{
lean_ctor_set_tag(v___x_1878_, 0);
v___x_1881_ = v___x_1878_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_a_1876_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___redArg___boxed(lean_object* v_except_1884_, lean_object* v_a_1885_){
_start:
{
lean_object* v_res_1886_; 
v_res_1886_ = l_Std_Async_BaseAsync_ofExcept___redArg(v_except_1884_);
return v_res_1886_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept(lean_object* v_00_u03b1_1887_, lean_object* v_except_1888_){
_start:
{
lean_object* v_a_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1897_; 
v_a_1890_ = lean_ctor_get(v_except_1888_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_except_1888_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1892_ = v_except_1888_;
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_a_1890_);
lean_dec(v_except_1888_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1895_; 
if (v_isShared_1893_ == 0)
{
lean_ctor_set_tag(v___x_1892_, 0);
v___x_1895_ = v___x_1892_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_a_1890_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
return v___x_1895_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___boxed(lean_object* v_00_u03b1_1898_, lean_object* v_except_1899_, lean_object* v_a_1900_){
_start:
{
lean_object* v_res_1901_; 
v_res_1901_ = l_Std_Async_BaseAsync_ofExcept(v_00_u03b1_1898_, v_except_1899_);
return v_res_1901_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__1(lean_object* v_resultX_1902_, lean_object* v_resultY_1903_){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1905_, 0, v_resultX_1902_);
lean_ctor_set(v___x_1905_, 1, v_resultY_1903_);
v___x_1906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__1___boxed(lean_object* v_resultX_1907_, lean_object* v_resultY_1908_, lean_object* v___y_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__1(v_resultX_1907_, v_resultY_1908_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__0(lean_object* v_taskY_1911_, lean_object* v_resultX_1912_){
_start:
{
lean_object* v___f_1914_; lean_object* v___x_1915_; uint8_t v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___f_1914_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1914_, 0, v_resultX_1912_);
v___x_1915_ = lean_unsigned_to_nat(0u);
v___x_1916_ = 0;
v___x_1917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1917_, 0, v_taskY_1911_);
v___x_1918_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1915_, v___x_1916_, v___x_1917_, v___f_1914_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__0___boxed(lean_object* v_taskY_1919_, lean_object* v_resultX_1920_, lean_object* v___y_1921_){
_start:
{
lean_object* v_res_1922_; 
v_res_1922_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__0(v_taskY_1919_, v_resultX_1920_);
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__2(lean_object* v_taskX_1923_, lean_object* v_taskY_1924_){
_start:
{
lean_object* v___f_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___f_1926_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1926_, 0, v_taskY_1924_);
v___x_1927_ = lean_unsigned_to_nat(0u);
v___x_1928_ = 0;
v___x_1929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1929_, 0, v_taskX_1923_);
v___x_1930_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1927_, v___x_1928_, v___x_1929_, v___f_1926_);
return v___x_1930_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__2___boxed(lean_object* v_taskX_1931_, lean_object* v_taskY_1932_, lean_object* v___y_1933_){
_start:
{
lean_object* v_res_1934_; 
v_res_1934_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__2(v_taskX_1931_, v_taskY_1932_);
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__3(lean_object* v_y_1935_, lean_object* v_prio_1936_, lean_object* v___f_1937_, lean_object* v_taskX_1938_){
_start:
{
lean_object* v___f_1940_; lean_object* v___x_1941_; uint8_t v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; uint8_t v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___f_1940_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_1940_, 0, v_taskX_1938_);
v___x_1941_ = lean_unsigned_to_nat(0u);
v___x_1942_ = 0;
v___x_1943_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1943_, 0, lean_box(0));
lean_closure_set(v___x_1943_, 1, v_y_1935_);
v___x_1944_ = lean_io_as_task(v___x_1943_, v_prio_1936_);
v___x_1945_ = 1;
v___x_1946_ = lean_task_bind(v___x_1944_, v___f_1937_, v___x_1941_, v___x_1945_);
v___x_1947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1947_, 0, v___x_1946_);
v___x_1948_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1941_, v___x_1942_, v___x_1947_, v___f_1940_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__3___boxed(lean_object* v_y_1949_, lean_object* v_prio_1950_, lean_object* v___f_1951_, lean_object* v_taskX_1952_, lean_object* v___y_1953_){
_start:
{
lean_object* v_res_1954_; 
v_res_1954_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__3(v_y_1949_, v_prio_1950_, v___f_1951_, v_taskX_1952_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg(lean_object* v_x_1955_, lean_object* v_y_1956_, lean_object* v_prio_1957_){
_start:
{
lean_object* v___f_1959_; lean_object* v___f_1960_; lean_object* v___x_1961_; uint8_t v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___f_1959_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
lean_inc(v_prio_1957_);
v___f_1960_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1960_, 0, v_y_1956_);
lean_closure_set(v___f_1960_, 1, v_prio_1957_);
lean_closure_set(v___f_1960_, 2, v___f_1959_);
v___x_1961_ = lean_unsigned_to_nat(0u);
v___x_1962_ = 0;
v___x_1963_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1963_, 0, lean_box(0));
lean_closure_set(v___x_1963_, 1, v_x_1955_);
v___x_1964_ = lean_io_as_task(v___x_1963_, v_prio_1957_);
v___x_1965_ = 1;
v___x_1966_ = lean_task_bind(v___x_1964_, v___f_1959_, v___x_1961_, v___x_1965_);
v___x_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1966_);
v___x_1968_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1961_, v___x_1962_, v___x_1967_, v___f_1960_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___boxed(lean_object* v_x_1969_, lean_object* v_y_1970_, lean_object* v_prio_1971_, lean_object* v_a_1972_){
_start:
{
lean_object* v_res_1973_; 
v_res_1973_ = l_Std_Async_BaseAsync_concurrently___redArg(v_x_1969_, v_y_1970_, v_prio_1971_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently(lean_object* v_00_u03b1_1974_, lean_object* v_00_u03b2_1975_, lean_object* v_x_1976_, lean_object* v_y_1977_, lean_object* v_prio_1978_){
_start:
{
lean_object* v___f_1980_; lean_object* v___f_1981_; lean_object* v___x_1982_; uint8_t v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___f_1980_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
lean_inc(v_prio_1978_);
v___f_1981_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_1981_, 0, v_y_1977_);
lean_closure_set(v___f_1981_, 1, v_prio_1978_);
lean_closure_set(v___f_1981_, 2, v___f_1980_);
v___x_1982_ = lean_unsigned_to_nat(0u);
v___x_1983_ = 0;
v___x_1984_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1984_, 0, lean_box(0));
lean_closure_set(v___x_1984_, 1, v_x_1976_);
v___x_1985_ = lean_io_as_task(v___x_1984_, v_prio_1978_);
v___x_1986_ = 1;
v___x_1987_ = lean_task_bind(v___x_1985_, v___f_1980_, v___x_1982_, v___x_1986_);
v___x_1988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1987_);
v___x_1989_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1982_, v___x_1983_, v___x_1988_, v___f_1981_);
return v___x_1989_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___boxed(lean_object* v_00_u03b1_1990_, lean_object* v_00_u03b2_1991_, lean_object* v_x_1992_, lean_object* v_y_1993_, lean_object* v_prio_1994_, lean_object* v_a_1995_){
_start:
{
lean_object* v_res_1996_; 
v_res_1996_ = l_Std_Async_BaseAsync_concurrently(v_00_u03b1_1990_, v_00_u03b2_1991_, v_x_1992_, v_y_1993_, v_prio_1994_);
return v_res_1996_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__2(lean_object* v_promise_1997_, lean_object* v_value_1998_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = lean_io_promise_resolve(v_value_1998_, v_promise_1997_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__2___boxed(lean_object* v_promise_2001_, lean_object* v_value_2002_, lean_object* v___y_2003_){
_start:
{
lean_object* v_res_2004_; 
v_res_2004_ = l_Std_Async_BaseAsync_race___redArg___lam__2(v_promise_2001_, v_value_2002_);
lean_dec(v_promise_2001_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__0(lean_object* v_promise_2005_, lean_object* v_____r_2006_){
_start:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; 
v___x_2008_ = l_IO_Promise_result_x21___redArg(v_promise_2005_);
v___x_2009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2009_, 0, v___x_2008_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__0___boxed(lean_object* v_promise_2010_, lean_object* v_____r_2011_, lean_object* v___y_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = l_Std_Async_BaseAsync_race___redArg___lam__0(v_promise_2010_, v_____r_2011_);
lean_dec(v_promise_2010_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__1(lean_object* v_task_u2082_2014_, lean_object* v___x_2015_, lean_object* v___x_2016_, uint8_t v___x_2017_, lean_object* v___f_2018_, lean_object* v_____r_2019_){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
lean_inc(v___x_2016_);
v___x_2021_ = l_BaseIO_chainTask___redArg(v_task_u2082_2014_, v___x_2015_, v___x_2016_, v___x_2017_);
v___x_2022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2021_);
v___x_2023_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2016_, v___x_2017_, v___x_2022_, v___f_2018_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__1___boxed(lean_object* v_task_u2082_2024_, lean_object* v___x_2025_, lean_object* v___x_2026_, lean_object* v___x_2027_, lean_object* v___f_2028_, lean_object* v_____r_2029_, lean_object* v___y_2030_){
_start:
{
uint8_t v___x_551__boxed_2031_; lean_object* v_res_2032_; 
v___x_551__boxed_2031_ = lean_unbox(v___x_2027_);
v_res_2032_ = l_Std_Async_BaseAsync_race___redArg___lam__1(v_task_u2082_2024_, v___x_2025_, v___x_2026_, v___x_551__boxed_2031_, v___f_2028_, v_____r_2029_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__3(lean_object* v___f_2033_, lean_object* v___f_2034_, lean_object* v___f_2035_, lean_object* v_task_u2081_2036_, lean_object* v_task_u2082_2037_){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; uint8_t v___x_2042_; lean_object* v___x_2043_; lean_object* v___f_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; 
v___x_2039_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_2039_, 0, lean_box(0));
lean_closure_set(v___x_2039_, 1, lean_box(0));
lean_closure_set(v___x_2039_, 2, v___f_2033_);
lean_closure_set(v___x_2039_, 3, lean_box(0));
v___x_2040_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2040_, 0, lean_box(0));
lean_closure_set(v___x_2040_, 1, lean_box(0));
lean_closure_set(v___x_2040_, 2, lean_box(0));
lean_closure_set(v___x_2040_, 3, v___x_2039_);
lean_closure_set(v___x_2040_, 4, v___f_2034_);
v___x_2041_ = lean_unsigned_to_nat(0u);
v___x_2042_ = 0;
v___x_2043_ = lean_box(v___x_2042_);
lean_inc_ref(v___x_2040_);
v___f_2044_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__1___boxed), 7, 5);
lean_closure_set(v___f_2044_, 0, v_task_u2082_2037_);
lean_closure_set(v___f_2044_, 1, v___x_2040_);
lean_closure_set(v___f_2044_, 2, v___x_2041_);
lean_closure_set(v___f_2044_, 3, v___x_2043_);
lean_closure_set(v___f_2044_, 4, v___f_2035_);
v___x_2045_ = l_BaseIO_chainTask___redArg(v_task_u2081_2036_, v___x_2040_, v___x_2041_, v___x_2042_);
v___x_2046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2046_, 0, v___x_2045_);
v___x_2047_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2041_, v___x_2042_, v___x_2046_, v___f_2044_);
return v___x_2047_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__3___boxed(lean_object* v___f_2048_, lean_object* v___f_2049_, lean_object* v___f_2050_, lean_object* v_task_u2081_2051_, lean_object* v_task_u2082_2052_, lean_object* v___y_2053_){
_start:
{
lean_object* v_res_2054_; 
v_res_2054_ = l_Std_Async_BaseAsync_race___redArg___lam__3(v___f_2048_, v___f_2049_, v___f_2050_, v_task_u2081_2051_, v_task_u2082_2052_);
return v_res_2054_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__4(lean_object* v___f_2055_, lean_object* v___f_2056_, lean_object* v___f_2057_, lean_object* v_y_2058_, lean_object* v_prio_2059_, lean_object* v___f_2060_, lean_object* v_task_u2081_2061_){
_start:
{
lean_object* v___f_2063_; lean_object* v___x_2064_; uint8_t v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; uint8_t v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; 
v___f_2063_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__3___boxed), 6, 4);
lean_closure_set(v___f_2063_, 0, v___f_2055_);
lean_closure_set(v___f_2063_, 1, v___f_2056_);
lean_closure_set(v___f_2063_, 2, v___f_2057_);
lean_closure_set(v___f_2063_, 3, v_task_u2081_2061_);
v___x_2064_ = lean_unsigned_to_nat(0u);
v___x_2065_ = 0;
v___x_2066_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2066_, 0, lean_box(0));
lean_closure_set(v___x_2066_, 1, v_y_2058_);
v___x_2067_ = lean_io_as_task(v___x_2066_, v_prio_2059_);
v___x_2068_ = 1;
v___x_2069_ = lean_task_bind(v___x_2067_, v___f_2060_, v___x_2064_, v___x_2068_);
v___x_2070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
v___x_2071_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2064_, v___x_2065_, v___x_2070_, v___f_2063_);
return v___x_2071_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__4___boxed(lean_object* v___f_2072_, lean_object* v___f_2073_, lean_object* v___f_2074_, lean_object* v_y_2075_, lean_object* v_prio_2076_, lean_object* v___f_2077_, lean_object* v_task_u2081_2078_, lean_object* v___y_2079_){
_start:
{
lean_object* v_res_2080_; 
v_res_2080_ = l_Std_Async_BaseAsync_race___redArg___lam__4(v___f_2072_, v___f_2073_, v___f_2074_, v_y_2075_, v_prio_2076_, v___f_2077_, v_task_u2081_2078_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__5(lean_object* v___f_2081_, lean_object* v_y_2082_, lean_object* v_prio_2083_, lean_object* v___f_2084_, lean_object* v_x_2085_, lean_object* v___f_2086_, lean_object* v_promise_2087_){
_start:
{
lean_object* v___f_2089_; lean_object* v___f_2090_; lean_object* v___f_2091_; lean_object* v___x_2092_; uint8_t v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; uint8_t v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; 
lean_inc(v_promise_2087_);
v___f_2089_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_2089_, 0, v_promise_2087_);
v___f_2090_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2090_, 0, v_promise_2087_);
lean_inc(v_prio_2083_);
v___f_2091_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__4___boxed), 8, 6);
lean_closure_set(v___f_2091_, 0, v___f_2081_);
lean_closure_set(v___f_2091_, 1, v___f_2089_);
lean_closure_set(v___f_2091_, 2, v___f_2090_);
lean_closure_set(v___f_2091_, 3, v_y_2082_);
lean_closure_set(v___f_2091_, 4, v_prio_2083_);
lean_closure_set(v___f_2091_, 5, v___f_2084_);
v___x_2092_ = lean_unsigned_to_nat(0u);
v___x_2093_ = 0;
v___x_2094_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2094_, 0, lean_box(0));
lean_closure_set(v___x_2094_, 1, v_x_2085_);
v___x_2095_ = lean_io_as_task(v___x_2094_, v_prio_2083_);
v___x_2096_ = 1;
v___x_2097_ = lean_task_bind(v___x_2095_, v___f_2086_, v___x_2092_, v___x_2096_);
v___x_2098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2097_);
v___x_2099_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2092_, v___x_2093_, v___x_2098_, v___f_2091_);
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__5___boxed(lean_object* v___f_2100_, lean_object* v_y_2101_, lean_object* v_prio_2102_, lean_object* v___f_2103_, lean_object* v_x_2104_, lean_object* v___f_2105_, lean_object* v_promise_2106_, lean_object* v___y_2107_){
_start:
{
lean_object* v_res_2108_; 
v_res_2108_ = l_Std_Async_BaseAsync_race___redArg___lam__5(v___f_2100_, v_y_2101_, v_prio_2102_, v___f_2103_, v_x_2104_, v___f_2105_, v_promise_2106_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg(lean_object* v_x_2110_, lean_object* v_y_2111_, lean_object* v_prio_2112_){
_start:
{
lean_object* v___f_2114_; lean_object* v___f_2115_; lean_object* v___f_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___f_2114_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2115_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2116_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__5___boxed), 8, 6);
lean_closure_set(v___f_2116_, 0, v___f_2115_);
lean_closure_set(v___f_2116_, 1, v_y_2111_);
lean_closure_set(v___f_2116_, 2, v_prio_2112_);
lean_closure_set(v___f_2116_, 3, v___f_2114_);
lean_closure_set(v___f_2116_, 4, v_x_2110_);
lean_closure_set(v___f_2116_, 5, v___f_2114_);
v___x_2117_ = lean_unsigned_to_nat(0u);
v___x_2118_ = 0;
v___x_2119_ = lean_io_promise_new();
v___x_2120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2119_);
v___x_2121_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2117_, v___x_2118_, v___x_2120_, v___f_2116_);
return v___x_2121_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___boxed(lean_object* v_x_2122_, lean_object* v_y_2123_, lean_object* v_prio_2124_, lean_object* v_a_2125_){
_start:
{
lean_object* v_res_2126_; 
v_res_2126_ = l_Std_Async_BaseAsync_race___redArg(v_x_2122_, v_y_2123_, v_prio_2124_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race(lean_object* v_00_u03b1_2127_, lean_object* v_inst_2128_, lean_object* v_x_2129_, lean_object* v_y_2130_, lean_object* v_prio_2131_){
_start:
{
lean_object* v___f_2133_; lean_object* v___f_2134_; lean_object* v___f_2135_; lean_object* v___x_2136_; uint8_t v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; 
v___f_2133_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2134_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2135_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__5___boxed), 8, 6);
lean_closure_set(v___f_2135_, 0, v___f_2134_);
lean_closure_set(v___f_2135_, 1, v_y_2130_);
lean_closure_set(v___f_2135_, 2, v_prio_2131_);
lean_closure_set(v___f_2135_, 3, v___f_2133_);
lean_closure_set(v___f_2135_, 4, v_x_2129_);
lean_closure_set(v___f_2135_, 5, v___f_2133_);
v___x_2136_ = lean_unsigned_to_nat(0u);
v___x_2137_ = 0;
v___x_2138_ = lean_io_promise_new();
v___x_2139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2138_);
v___x_2140_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2136_, v___x_2137_, v___x_2139_, v___f_2135_);
return v___x_2140_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___boxed(lean_object* v_00_u03b1_2141_, lean_object* v_inst_2142_, lean_object* v_x_2143_, lean_object* v_y_2144_, lean_object* v_prio_2145_, lean_object* v_a_2146_){
_start:
{
lean_object* v_res_2147_; 
v_res_2147_ = l_Std_Async_BaseAsync_race(v_00_u03b1_2141_, v_inst_2142_, v_x_2143_, v_y_2144_, v_prio_2145_);
lean_dec(v_inst_2142_);
return v_res_2147_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1(lean_object* v_prio_2148_, lean_object* v___f_2149_, lean_object* v_x_2150_){
_start:
{
lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; uint8_t v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2152_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2152_, 0, lean_box(0));
lean_closure_set(v___x_2152_, 1, v_x_2150_);
v___x_2153_ = lean_io_as_task(v___x_2152_, v_prio_2148_);
v___x_2154_ = lean_unsigned_to_nat(0u);
v___x_2155_ = 1;
v___x_2156_ = lean_task_bind(v___x_2153_, v___f_2149_, v___x_2154_, v___x_2155_);
v___x_2157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
return v___x_2157_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object* v_prio_2158_, lean_object* v___f_2159_, lean_object* v_x_2160_, lean_object* v___y_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1(v_prio_2158_, v___f_2159_, v_x_2160_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0(lean_object* v___x_2164_, lean_object* v_tasks_2165_){
_start:
{
lean_object* v___x_2167_; size_t v_sz_2168_; size_t v___x_2169_; lean_object* v___x_146__overap_2170_; lean_object* v___x_2171_; 
v___x_2167_ = ((lean_object*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___closed__0));
v_sz_2168_ = lean_array_size(v_tasks_2165_);
v___x_2169_ = ((size_t)0ULL);
v___x_146__overap_2170_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2164_, v___x_2167_, v_sz_2168_, v___x_2169_, v_tasks_2165_);
v___x_2171_ = lean_apply_1(v___x_146__overap_2170_, lean_box(0));
return v___x_2171_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object* v___x_2172_, lean_object* v_tasks_2173_, lean_object* v___y_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0(v___x_2172_, v_tasks_2173_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg(lean_object* v_xs_2178_, lean_object* v_prio_2179_){
_start:
{
lean_object* v___f_2181_; lean_object* v___f_2182_; lean_object* v___x_2183_; lean_object* v___f_2184_; lean_object* v___x_2185_; uint8_t v___x_2186_; size_t v_sz_2187_; size_t v___x_2188_; lean_object* v___x_94__overap_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___f_2181_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2182_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2182_, 0, v_prio_2179_);
lean_closure_set(v___f_2182_, 1, v___f_2181_);
v___x_2183_ = ((lean_object*)(l_Std_Async_BaseAsync_instMonad));
v___f_2184_ = ((lean_object*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___closed__0));
v___x_2185_ = lean_unsigned_to_nat(0u);
v___x_2186_ = 0;
v_sz_2187_ = lean_array_size(v_xs_2178_);
v___x_2188_ = ((size_t)0ULL);
v___x_94__overap_2189_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2183_, v___f_2182_, v_sz_2187_, v___x_2188_, v_xs_2178_);
v___x_2190_ = lean_apply_1(v___x_94__overap_2189_, lean_box(0));
v___x_2191_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2185_, v___x_2186_, v___x_2190_, v___f_2184_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___boxed(lean_object* v_xs_2192_, lean_object* v_prio_2193_, lean_object* v_a_2194_){
_start:
{
lean_object* v_res_2195_; 
v_res_2195_ = l_Std_Async_BaseAsync_concurrentlyAll___redArg(v_xs_2192_, v_prio_2193_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll(lean_object* v_00_u03b1_2196_, lean_object* v_xs_2197_, lean_object* v_prio_2198_){
_start:
{
lean_object* v___f_2200_; lean_object* v___f_2201_; lean_object* v___x_2202_; lean_object* v___f_2203_; lean_object* v___x_2204_; uint8_t v___x_2205_; size_t v_sz_2206_; size_t v___x_2207_; lean_object* v___x_123__overap_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___f_2200_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2201_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2201_, 0, v_prio_2198_);
lean_closure_set(v___f_2201_, 1, v___f_2200_);
v___x_2202_ = ((lean_object*)(l_Std_Async_BaseAsync_instMonad));
v___f_2203_ = ((lean_object*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___closed__0));
v___x_2204_ = lean_unsigned_to_nat(0u);
v___x_2205_ = 0;
v_sz_2206_ = lean_array_size(v_xs_2197_);
v___x_2207_ = ((size_t)0ULL);
v___x_123__overap_2208_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2202_, v___f_2201_, v_sz_2206_, v___x_2207_, v_xs_2197_);
v___x_2209_ = lean_apply_1(v___x_123__overap_2208_, lean_box(0));
v___x_2210_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2204_, v___x_2205_, v___x_2209_, v___f_2203_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___boxed(lean_object* v_00_u03b1_2211_, lean_object* v_xs_2212_, lean_object* v_prio_2213_, lean_object* v_a_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l_Std_Async_BaseAsync_concurrentlyAll(v_00_u03b1_2211_, v_xs_2212_, v_prio_2213_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__0(lean_object* v_____do__lift_2216_){
_start:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2218_, 0, v_____do__lift_2216_);
v___x_2219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
return v___x_2219_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__0___boxed(lean_object* v_____do__lift_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v_res_2222_; 
v_res_2222_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__0(v_____do__lift_2220_);
return v_res_2222_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2(lean_object* v_promise_2230_, lean_object* v___f_2231_, uint8_t v_____do__lift_2232_){
_start:
{
if (v_____do__lift_2232_ == 0)
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; 
v___x_2234_ = l_IO_Promise_result_x21___redArg(v_promise_2230_);
v___x_2235_ = lean_unsigned_to_nat(0u);
v___x_2236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2234_);
v___x_2237_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2235_, v_____do__lift_2232_, v___x_2236_, v___f_2231_);
return v___x_2237_;
}
else
{
lean_object* v___x_2238_; 
lean_dec_ref(v___f_2231_);
v___x_2238_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__3));
return v___x_2238_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2___boxed(lean_object* v_promise_2239_, lean_object* v___f_2240_, lean_object* v_____do__lift_2241_, lean_object* v___y_2242_){
_start:
{
uint8_t v_____do__lift_788__boxed_2243_; lean_object* v_res_2244_; 
v_____do__lift_788__boxed_2243_ = lean_unbox(v_____do__lift_2241_);
v_res_2244_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__2(v_promise_2239_, v___f_2240_, v_____do__lift_788__boxed_2243_);
lean_dec(v_promise_2239_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__3(lean_object* v___f_2245_, lean_object* v___f_2246_, uint8_t v___x_2247_, lean_object* v_task_u2081_2248_){
_start:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2250_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_2250_, 0, lean_box(0));
lean_closure_set(v___x_2250_, 1, lean_box(0));
lean_closure_set(v___x_2250_, 2, v___f_2245_);
lean_closure_set(v___x_2250_, 3, lean_box(0));
v___x_2251_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2251_, 0, lean_box(0));
lean_closure_set(v___x_2251_, 1, lean_box(0));
lean_closure_set(v___x_2251_, 2, lean_box(0));
lean_closure_set(v___x_2251_, 3, v___x_2250_);
lean_closure_set(v___x_2251_, 4, v___f_2246_);
v___x_2252_ = lean_unsigned_to_nat(0u);
v___x_2253_ = l_BaseIO_chainTask___redArg(v_task_u2081_2248_, v___x_2251_, v___x_2252_, v___x_2247_);
v___x_2254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2253_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__3___boxed(lean_object* v___f_2255_, lean_object* v___f_2256_, lean_object* v___x_2257_, lean_object* v_task_u2081_2258_, lean_object* v___y_2259_){
_start:
{
uint8_t v___x_815__boxed_2260_; lean_object* v_res_2261_; 
v___x_815__boxed_2260_ = lean_unbox(v___x_2257_);
v_res_2261_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__3(v___f_2255_, v___f_2256_, v___x_815__boxed_2260_, v_task_u2081_2258_);
return v_res_2261_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__1(lean_object* v_x_2262_, lean_object* v_prio_2263_, lean_object* v___f_2264_, uint8_t v___x_2265_, lean_object* v___f_2266_, lean_object* v_____r_2267_){
_start:
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; uint8_t v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2269_ = lean_unsigned_to_nat(0u);
v___x_2270_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2270_, 0, lean_box(0));
lean_closure_set(v___x_2270_, 1, v_x_2262_);
v___x_2271_ = lean_io_as_task(v___x_2270_, v_prio_2263_);
v___x_2272_ = 1;
v___x_2273_ = lean_task_bind(v___x_2271_, v___f_2264_, v___x_2269_, v___x_2272_);
v___x_2274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2273_);
v___x_2275_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2269_, v___x_2265_, v___x_2274_, v___f_2266_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__1___boxed(lean_object* v_x_2276_, lean_object* v_prio_2277_, lean_object* v___f_2278_, lean_object* v___x_2279_, lean_object* v___f_2280_, lean_object* v_____r_2281_, lean_object* v___y_2282_){
_start:
{
uint8_t v___x_836__boxed_2283_; lean_object* v_res_2284_; 
v___x_836__boxed_2283_ = lean_unbox(v___x_2279_);
v_res_2284_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__1(v_x_2276_, v_prio_2277_, v___f_2278_, v___x_836__boxed_2283_, v___f_2280_, v_____r_2281_);
return v_res_2284_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__4(lean_object* v___f_2287_, lean_object* v___f_2288_, lean_object* v_prio_2289_, lean_object* v___f_2290_, lean_object* v_isEmpty_2291_, lean_object* v_x_2292_){
_start:
{
uint8_t v___x_2294_; lean_object* v___x_2295_; lean_object* v___f_2296_; lean_object* v___x_2297_; lean_object* v___f_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2294_ = 0;
v___x_2295_ = lean_box(v___x_2294_);
v___f_2296_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_2296_, 0, v___f_2287_);
lean_closure_set(v___f_2296_, 1, v___f_2288_);
lean_closure_set(v___f_2296_, 2, v___x_2295_);
v___x_2297_ = lean_box(v___x_2294_);
v___f_2298_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__1___boxed), 7, 5);
lean_closure_set(v___f_2298_, 0, v_x_2292_);
lean_closure_set(v___f_2298_, 1, v_prio_2289_);
lean_closure_set(v___f_2298_, 2, v___f_2290_);
lean_closure_set(v___f_2298_, 3, v___x_2297_);
lean_closure_set(v___f_2298_, 4, v___f_2296_);
v___x_2299_ = lean_unsigned_to_nat(0u);
v___x_2300_ = lean_box(v___x_2294_);
v___x_2301_ = lean_st_ref_swap(v_isEmpty_2291_, v___x_2300_);
lean_dec(v___x_2301_);
v___x_2302_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__4___closed__0));
v___x_2303_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2299_, v___x_2294_, v___x_2302_, v___f_2298_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__4___boxed(lean_object* v___f_2304_, lean_object* v___f_2305_, lean_object* v_prio_2306_, lean_object* v___f_2307_, lean_object* v_isEmpty_2308_, lean_object* v_x_2309_, lean_object* v___y_2310_){
_start:
{
lean_object* v_res_2311_; 
v_res_2311_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__4(v___f_2304_, v___f_2305_, v_prio_2306_, v___f_2307_, v_isEmpty_2308_, v_x_2309_);
lean_dec(v_isEmpty_2308_);
return v_res_2311_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__5(lean_object* v_isEmpty_2312_, lean_object* v___f_2313_, lean_object* v_____r_2314_){
_start:
{
lean_object* v___x_2316_; uint8_t v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2316_ = lean_unsigned_to_nat(0u);
v___x_2317_ = 0;
v___x_2318_ = lean_st_ref_get(v_isEmpty_2312_);
v___x_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2318_);
v___x_2320_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2316_, v___x_2317_, v___x_2319_, v___f_2313_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__5___boxed(lean_object* v_isEmpty_2321_, lean_object* v___f_2322_, lean_object* v_____r_2323_, lean_object* v___y_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__5(v_isEmpty_2321_, v___f_2322_, v_____r_2323_);
lean_dec(v_isEmpty_2321_);
return v_res_2325_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__6(lean_object* v___f_2326_, lean_object* v___f_2327_, lean_object* v_prio_2328_, lean_object* v___f_2329_, lean_object* v___f_2330_, lean_object* v_inst_2331_, lean_object* v_xs_2332_, lean_object* v_isEmpty_2333_){
_start:
{
lean_object* v___f_2335_; lean_object* v___f_2336_; lean_object* v___x_2337_; uint8_t v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; 
lean_inc(v_isEmpty_2333_);
v___f_2335_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_2335_, 0, v___f_2326_);
lean_closure_set(v___f_2335_, 1, v___f_2327_);
lean_closure_set(v___f_2335_, 2, v_prio_2328_);
lean_closure_set(v___f_2335_, 3, v___f_2329_);
lean_closure_set(v___f_2335_, 4, v_isEmpty_2333_);
v___f_2336_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_2336_, 0, v_isEmpty_2333_);
lean_closure_set(v___f_2336_, 1, v___f_2330_);
v___x_2337_ = lean_unsigned_to_nat(0u);
v___x_2338_ = 0;
v___x_2339_ = lean_apply_3(v_inst_2331_, v_xs_2332_, v___f_2335_, lean_box(0));
v___x_2340_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2337_, v___x_2338_, v___x_2339_, v___f_2336_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__6___boxed(lean_object* v___f_2341_, lean_object* v___f_2342_, lean_object* v_prio_2343_, lean_object* v___f_2344_, lean_object* v___f_2345_, lean_object* v_inst_2346_, lean_object* v_xs_2347_, lean_object* v_isEmpty_2348_, lean_object* v___y_2349_){
_start:
{
lean_object* v_res_2350_; 
v_res_2350_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__6(v___f_2341_, v___f_2342_, v_prio_2343_, v___f_2344_, v___f_2345_, v_inst_2346_, v_xs_2347_, v_isEmpty_2348_);
return v_res_2350_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__7(lean_object* v___f_2351_, lean_object* v___f_2352_, lean_object* v_prio_2353_, lean_object* v___f_2354_, lean_object* v_inst_2355_, lean_object* v_xs_2356_, lean_object* v_promise_2357_){
_start:
{
lean_object* v___f_2359_; lean_object* v___f_2360_; lean_object* v___f_2361_; uint8_t v___x_2362_; lean_object* v___x_2363_; uint8_t v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; 
lean_inc(v_promise_2357_);
v___f_2359_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2359_, 0, v_promise_2357_);
lean_closure_set(v___f_2359_, 1, v___f_2351_);
v___f_2360_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_2360_, 0, v_promise_2357_);
v___f_2361_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__6___boxed), 9, 7);
lean_closure_set(v___f_2361_, 0, v___f_2352_);
lean_closure_set(v___f_2361_, 1, v___f_2360_);
lean_closure_set(v___f_2361_, 2, v_prio_2353_);
lean_closure_set(v___f_2361_, 3, v___f_2354_);
lean_closure_set(v___f_2361_, 4, v___f_2359_);
lean_closure_set(v___f_2361_, 5, v_inst_2355_);
lean_closure_set(v___f_2361_, 6, v_xs_2356_);
v___x_2362_ = 1;
v___x_2363_ = lean_unsigned_to_nat(0u);
v___x_2364_ = 0;
v___x_2365_ = lean_box(v___x_2362_);
v___x_2366_ = lean_st_mk_ref(v___x_2365_);
v___x_2367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
v___x_2368_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2363_, v___x_2364_, v___x_2367_, v___f_2361_);
return v___x_2368_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__7___boxed(lean_object* v___f_2369_, lean_object* v___f_2370_, lean_object* v_prio_2371_, lean_object* v___f_2372_, lean_object* v_inst_2373_, lean_object* v_xs_2374_, lean_object* v_promise_2375_, lean_object* v___y_2376_){
_start:
{
lean_object* v_res_2377_; 
v_res_2377_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__7(v___f_2369_, v___f_2370_, v_prio_2371_, v___f_2372_, v_inst_2373_, v_xs_2374_, v_promise_2375_);
return v_res_2377_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg(lean_object* v_inst_2379_, lean_object* v_xs_2380_, lean_object* v_prio_2381_){
_start:
{
lean_object* v___f_2383_; lean_object* v___f_2384_; lean_object* v___f_2385_; lean_object* v___f_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___f_2383_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___closed__0));
v___f_2384_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2385_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2386_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__7___boxed), 8, 6);
lean_closure_set(v___f_2386_, 0, v___f_2383_);
lean_closure_set(v___f_2386_, 1, v___f_2385_);
lean_closure_set(v___f_2386_, 2, v_prio_2381_);
lean_closure_set(v___f_2386_, 3, v___f_2384_);
lean_closure_set(v___f_2386_, 4, v_inst_2379_);
lean_closure_set(v___f_2386_, 5, v_xs_2380_);
v___x_2387_ = lean_unsigned_to_nat(0u);
v___x_2388_ = 0;
v___x_2389_ = lean_io_promise_new();
v___x_2390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2390_, 0, v___x_2389_);
v___x_2391_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2387_, v___x_2388_, v___x_2390_, v___f_2386_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___boxed(lean_object* v_inst_2392_, lean_object* v_xs_2393_, lean_object* v_prio_2394_, lean_object* v_a_2395_){
_start:
{
lean_object* v_res_2396_; 
v_res_2396_ = l_Std_Async_BaseAsync_raceAll___redArg(v_inst_2392_, v_xs_2393_, v_prio_2394_);
return v_res_2396_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll(lean_object* v_00_u03b1_2397_, lean_object* v_c_2398_, lean_object* v_inst_2399_, lean_object* v_inst_2400_, lean_object* v_xs_2401_, lean_object* v_prio_2402_){
_start:
{
lean_object* v___f_2404_; lean_object* v___f_2405_; lean_object* v___f_2406_; lean_object* v___f_2407_; lean_object* v___x_2408_; uint8_t v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; 
v___f_2404_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___closed__0));
v___f_2405_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2406_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2407_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__7___boxed), 8, 6);
lean_closure_set(v___f_2407_, 0, v___f_2404_);
lean_closure_set(v___f_2407_, 1, v___f_2406_);
lean_closure_set(v___f_2407_, 2, v_prio_2402_);
lean_closure_set(v___f_2407_, 3, v___f_2405_);
lean_closure_set(v___f_2407_, 4, v_inst_2400_);
lean_closure_set(v___f_2407_, 5, v_xs_2401_);
v___x_2408_ = lean_unsigned_to_nat(0u);
v___x_2409_ = 0;
v___x_2410_ = lean_io_promise_new();
v___x_2411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2410_);
v___x_2412_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2408_, v___x_2409_, v___x_2411_, v___f_2407_);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___boxed(lean_object* v_00_u03b1_2413_, lean_object* v_c_2414_, lean_object* v_inst_2415_, lean_object* v_inst_2416_, lean_object* v_xs_2417_, lean_object* v_prio_2418_, lean_object* v_a_2419_){
_start:
{
lean_object* v_res_2420_; 
v_res_2420_ = l_Std_Async_BaseAsync_raceAll(v_00_u03b1_2413_, v_c_2414_, v_inst_2415_, v_inst_2416_, v_xs_2417_, v_prio_2418_);
lean_dec(v_inst_2415_);
return v_res_2420_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___redArg(lean_object* v_x_2421_){
_start:
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_apply_1(v_x_2421_, lean_box(0));
if (lean_ptr_tag(v___x_2423_) == 0)
{
lean_object* v_a_2424_; lean_object* v___x_2425_; 
v_a_2424_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_a_2424_);
lean_dec_ref_known(v___x_2423_, 1);
v___x_2425_ = lean_task_pure(v_a_2424_);
return v___x_2425_;
}
else
{
lean_object* v_a_2426_; 
v_a_2426_ = lean_ctor_get(v___x_2423_, 0);
lean_inc_ref(v_a_2426_);
lean_dec_ref_known(v___x_2423_, 1);
return v_a_2426_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___redArg___boxed(lean_object* v_x_2427_, lean_object* v_a_2428_){
_start:
{
lean_object* v_res_2429_; 
v_res_2429_ = l_Std_Async_EAsync_toBaseIO___redArg(v_x_2427_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO(lean_object* v_00_u03b5_2430_, lean_object* v_00_u03b1_2431_, lean_object* v_x_2432_){
_start:
{
lean_object* v___x_2434_; 
v___x_2434_ = lean_apply_1(v_x_2432_, lean_box(0));
if (lean_ptr_tag(v___x_2434_) == 0)
{
lean_object* v_a_2435_; lean_object* v___x_2436_; 
v_a_2435_ = lean_ctor_get(v___x_2434_, 0);
lean_inc(v_a_2435_);
lean_dec_ref_known(v___x_2434_, 1);
v___x_2436_ = lean_task_pure(v_a_2435_);
return v___x_2436_;
}
else
{
lean_object* v_a_2437_; 
v_a_2437_ = lean_ctor_get(v___x_2434_, 0);
lean_inc_ref(v_a_2437_);
lean_dec_ref_known(v___x_2434_, 1);
return v_a_2437_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___boxed(lean_object* v_00_u03b5_2438_, lean_object* v_00_u03b1_2439_, lean_object* v_x_2440_, lean_object* v_a_2441_){
_start:
{
lean_object* v_res_2442_; 
v_res_2442_ = l_Std_Async_EAsync_toBaseIO(v_00_u03b5_2438_, v_00_u03b1_2439_, v_x_2440_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___redArg(lean_object* v_x_2443_){
_start:
{
lean_object* v___x_2445_; 
v___x_2445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2445_, 0, v_x_2443_);
return v___x_2445_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___redArg___boxed(lean_object* v_x_2446_, lean_object* v_a_2447_){
_start:
{
lean_object* v_res_2448_; 
v_res_2448_ = l_Std_Async_EAsync_ofTask___redArg(v_x_2446_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask(lean_object* v_00_u03b5_2449_, lean_object* v_00_u03b1_2450_, lean_object* v_x_2451_){
_start:
{
lean_object* v___x_2453_; 
v___x_2453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2453_, 0, v_x_2451_);
return v___x_2453_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___boxed(lean_object* v_00_u03b5_2454_, lean_object* v_00_u03b1_2455_, lean_object* v_x_2456_, lean_object* v_a_2457_){
_start:
{
lean_object* v_res_2458_; 
v_res_2458_ = l_Std_Async_EAsync_ofTask(v_00_u03b5_2454_, v_00_u03b1_2455_, v_x_2456_);
return v_res_2458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_toEIO___redArg(lean_object* v_x_2459_){
_start:
{
lean_object* v___x_2461_; 
v___x_2461_ = lean_apply_1(v_x_2459_, lean_box(0));
if (lean_ptr_tag(v___x_2461_) == 0)
{
lean_object* v_a_2462_; lean_object* v___x_2463_; uint8_t v_tag_2464_; 
v_a_2462_ = lean_ctor_get(v___x_2461_, 0);
lean_inc(v_a_2462_);
lean_dec_ref_known(v___x_2461_, 1);
v___x_2463_ = lean_task_pure(v_a_2462_);
v_tag_2464_ = 0;
struct lean_results_1 _res = {v___x_2463_, v_tag_2464_};
return _res;
}
else
{
lean_object* v_a_2465_; uint8_t v_tag_2466_; 
v_a_2465_ = lean_ctor_get(v___x_2461_, 0);
lean_inc_ref(v_a_2465_);
lean_dec_ref_known(v___x_2461_, 1);
v_tag_2466_ = 0;
struct lean_results_1 _res = {v_a_2465_, v_tag_2466_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___redArg___boxed(lean_object* v_x_2467_, lean_object* v_a_2468_){
_start:
{
lean_object* v_res_2469_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_toEIO___redArg(v_x_2467_);
v_res_2469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2469_, 0, _res.v0);
}
return v_res_2469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_toEIO(lean_object* v_00_u03b5_2470_, lean_object* v_00_u03b1_2471_, lean_object* v_x_2472_){
_start:
{
lean_object* v___x_2474_; 
v___x_2474_ = lean_apply_1(v_x_2472_, lean_box(0));
if (lean_ptr_tag(v___x_2474_) == 0)
{
lean_object* v_a_2475_; lean_object* v___x_2476_; uint8_t v_tag_2477_; 
v_a_2475_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_a_2475_);
lean_dec_ref_known(v___x_2474_, 1);
v___x_2476_ = lean_task_pure(v_a_2475_);
v_tag_2477_ = 0;
struct lean_results_1 _res = {v___x_2476_, v_tag_2477_};
return _res;
}
else
{
lean_object* v_a_2478_; uint8_t v_tag_2479_; 
v_a_2478_ = lean_ctor_get(v___x_2474_, 0);
lean_inc_ref(v_a_2478_);
lean_dec_ref_known(v___x_2474_, 1);
v_tag_2479_ = 0;
struct lean_results_1 _res = {v_a_2478_, v_tag_2479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___boxed(lean_object* v_00_u03b5_2480_, lean_object* v_00_u03b1_2481_, lean_object* v_x_2482_, lean_object* v_a_2483_){
_start:
{
lean_object* v_res_2484_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_toEIO(v_00_u03b5_2480_, v_00_u03b1_2481_, v_x_2482_);
v_res_2484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2484_, 0, _res.v0);
}
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___redArg(lean_object* v_x_2485_){
_start:
{
lean_object* v___x_2487_; 
v___x_2487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2487_, 0, v_x_2485_);
return v___x_2487_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___redArg___boxed(lean_object* v_x_2488_, lean_object* v_a_2489_){
_start:
{
lean_object* v_res_2490_; 
v_res_2490_ = l_Std_Async_EAsync_ofETask___redArg(v_x_2488_);
return v_res_2490_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask(lean_object* v_00_u03b5_2491_, lean_object* v_00_u03b1_2492_, lean_object* v_x_2493_){
_start:
{
lean_object* v___x_2495_; 
v___x_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2495_, 0, v_x_2493_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___boxed(lean_object* v_00_u03b5_2496_, lean_object* v_00_u03b1_2497_, lean_object* v_x_2498_, lean_object* v_a_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l_Std_Async_EAsync_ofETask(v_00_u03b5_2496_, v_00_u03b1_2497_, v_x_2498_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___redArg(lean_object* v_a_2501_){
_start:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2503_, 0, v_a_2501_);
v___x_2504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2503_);
return v___x_2504_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___redArg___boxed(lean_object* v_a_2505_, lean_object* v_a_2506_){
_start:
{
lean_object* v_res_2507_; 
v_res_2507_ = l_Std_Async_EAsync_pure___redArg(v_a_2505_);
return v_res_2507_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure(lean_object* v_00_u03b1_2508_, lean_object* v_00_u03b5_2509_, lean_object* v_a_2510_){
_start:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2512_, 0, v_a_2510_);
v___x_2513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2513_, 0, v___x_2512_);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___boxed(lean_object* v_00_u03b1_2514_, lean_object* v_00_u03b5_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l_Std_Async_EAsync_pure(v_00_u03b1_2514_, v_00_u03b5_2515_, v_a_2516_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___redArg(lean_object* v_f_2519_, lean_object* v_self_2520_){
_start:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; uint8_t v___x_2524_; lean_object* v___x_2525_; lean_object* v___y_2527_; 
lean_inc(v_f_2519_);
v___x_2522_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_2522_, 0, lean_box(0));
lean_closure_set(v___x_2522_, 1, lean_box(0));
lean_closure_set(v___x_2522_, 2, lean_box(0));
lean_closure_set(v___x_2522_, 3, v_f_2519_);
v___x_2523_ = lean_unsigned_to_nat(0u);
v___x_2524_ = 0;
v___x_2525_ = lean_apply_1(v_self_2520_, lean_box(0));
if (lean_ptr_tag(v___x_2525_) == 0)
{
lean_object* v_a_2529_; 
lean_dec_ref(v___x_2522_);
v_a_2529_ = lean_ctor_get(v___x_2525_, 0);
lean_inc(v_a_2529_);
lean_dec_ref_known(v___x_2525_, 1);
if (lean_obj_tag(v_a_2529_) == 0)
{
lean_object* v_a_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2537_; 
lean_dec(v_f_2519_);
v_a_2530_ = lean_ctor_get(v_a_2529_, 0);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_a_2529_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2532_ = v_a_2529_;
v_isShared_2533_ = v_isSharedCheck_2537_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_a_2530_);
lean_dec(v_a_2529_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2537_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v___x_2535_; 
if (v_isShared_2533_ == 0)
{
v___x_2535_ = v___x_2532_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_a_2530_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
v___y_2527_ = v___x_2535_;
goto v___jp_2526_;
}
}
}
else
{
lean_object* v_a_2538_; lean_object* v___x_2540_; uint8_t v_isShared_2541_; uint8_t v_isSharedCheck_2546_; 
v_a_2538_ = lean_ctor_get(v_a_2529_, 0);
v_isSharedCheck_2546_ = !lean_is_exclusive(v_a_2529_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2540_ = v_a_2529_;
v_isShared_2541_ = v_isSharedCheck_2546_;
goto v_resetjp_2539_;
}
else
{
lean_inc(v_a_2538_);
lean_dec(v_a_2529_);
v___x_2540_ = lean_box(0);
v_isShared_2541_ = v_isSharedCheck_2546_;
goto v_resetjp_2539_;
}
v_resetjp_2539_:
{
lean_object* v___x_2542_; lean_object* v___x_2544_; 
v___x_2542_ = lean_apply_1(v_f_2519_, v_a_2538_);
if (v_isShared_2541_ == 0)
{
lean_ctor_set(v___x_2540_, 0, v___x_2542_);
v___x_2544_ = v___x_2540_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v___x_2542_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
v___y_2527_ = v___x_2544_;
goto v___jp_2526_;
}
}
}
}
else
{
lean_object* v_a_2547_; lean_object* v___x_2549_; uint8_t v_isShared_2550_; uint8_t v_isSharedCheck_2555_; 
lean_dec(v_f_2519_);
v_a_2547_ = lean_ctor_get(v___x_2525_, 0);
v_isSharedCheck_2555_ = !lean_is_exclusive(v___x_2525_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2549_ = v___x_2525_;
v_isShared_2550_ = v_isSharedCheck_2555_;
goto v_resetjp_2548_;
}
else
{
lean_inc(v_a_2547_);
lean_dec(v___x_2525_);
v___x_2549_ = lean_box(0);
v_isShared_2550_ = v_isSharedCheck_2555_;
goto v_resetjp_2548_;
}
v_resetjp_2548_:
{
lean_object* v___x_2551_; lean_object* v___x_2553_; 
v___x_2551_ = lean_task_map(v___x_2522_, v_a_2547_, v___x_2523_, v___x_2524_);
if (v_isShared_2550_ == 0)
{
lean_ctor_set(v___x_2549_, 0, v___x_2551_);
v___x_2553_ = v___x_2549_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v___x_2551_);
v___x_2553_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
return v___x_2553_;
}
}
}
v___jp_2526_:
{
lean_object* v___x_2528_; 
v___x_2528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2528_, 0, v___y_2527_);
return v___x_2528_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___redArg___boxed(lean_object* v_f_2556_, lean_object* v_self_2557_, lean_object* v_a_2558_){
_start:
{
lean_object* v_res_2559_; 
v_res_2559_ = l_Std_Async_EAsync_map___redArg(v_f_2556_, v_self_2557_);
return v_res_2559_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map(lean_object* v_00_u03b1_2560_, lean_object* v_00_u03b2_2561_, lean_object* v_00_u03b5_2562_, lean_object* v_f_2563_, lean_object* v_self_2564_){
_start:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; uint8_t v___x_2568_; lean_object* v___x_2569_; lean_object* v___y_2571_; 
lean_inc(v_f_2563_);
v___x_2566_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_2566_, 0, lean_box(0));
lean_closure_set(v___x_2566_, 1, lean_box(0));
lean_closure_set(v___x_2566_, 2, lean_box(0));
lean_closure_set(v___x_2566_, 3, v_f_2563_);
v___x_2567_ = lean_unsigned_to_nat(0u);
v___x_2568_ = 0;
v___x_2569_ = lean_apply_1(v_self_2564_, lean_box(0));
if (lean_ptr_tag(v___x_2569_) == 0)
{
lean_object* v_a_2573_; 
lean_dec_ref(v___x_2566_);
v_a_2573_ = lean_ctor_get(v___x_2569_, 0);
lean_inc(v_a_2573_);
lean_dec_ref_known(v___x_2569_, 1);
if (lean_obj_tag(v_a_2573_) == 0)
{
lean_object* v_a_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2581_; 
lean_dec(v_f_2563_);
v_a_2574_ = lean_ctor_get(v_a_2573_, 0);
v_isSharedCheck_2581_ = !lean_is_exclusive(v_a_2573_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2576_ = v_a_2573_;
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_a_2574_);
lean_dec(v_a_2573_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2579_; 
if (v_isShared_2577_ == 0)
{
v___x_2579_ = v___x_2576_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v_a_2574_);
v___x_2579_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
v___y_2571_ = v___x_2579_;
goto v___jp_2570_;
}
}
}
else
{
lean_object* v_a_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2590_; 
v_a_2582_ = lean_ctor_get(v_a_2573_, 0);
v_isSharedCheck_2590_ = !lean_is_exclusive(v_a_2573_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2584_ = v_a_2573_;
v_isShared_2585_ = v_isSharedCheck_2590_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_a_2582_);
lean_dec(v_a_2573_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2590_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
lean_object* v___x_2586_; lean_object* v___x_2588_; 
v___x_2586_ = lean_apply_1(v_f_2563_, v_a_2582_);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 0, v___x_2586_);
v___x_2588_ = v___x_2584_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v___x_2586_);
v___x_2588_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
v___y_2571_ = v___x_2588_;
goto v___jp_2570_;
}
}
}
}
else
{
lean_object* v_a_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2599_; 
lean_dec(v_f_2563_);
v_a_2591_ = lean_ctor_get(v___x_2569_, 0);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2569_);
if (v_isSharedCheck_2599_ == 0)
{
v___x_2593_ = v___x_2569_;
v_isShared_2594_ = v_isSharedCheck_2599_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_a_2591_);
lean_dec(v___x_2569_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2599_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
lean_object* v___x_2595_; lean_object* v___x_2597_; 
v___x_2595_ = lean_task_map(v___x_2566_, v_a_2591_, v___x_2567_, v___x_2568_);
if (v_isShared_2594_ == 0)
{
lean_ctor_set(v___x_2593_, 0, v___x_2595_);
v___x_2597_ = v___x_2593_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2595_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
}
v___jp_2570_:
{
lean_object* v___x_2572_; 
v___x_2572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2572_, 0, v___y_2571_);
return v___x_2572_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___boxed(lean_object* v_00_u03b1_2600_, lean_object* v_00_u03b2_2601_, lean_object* v_00_u03b5_2602_, lean_object* v_f_2603_, lean_object* v_self_2604_, lean_object* v_a_2605_){
_start:
{
lean_object* v_res_2606_; 
v_res_2606_ = l_Std_Async_EAsync_map(v_00_u03b1_2600_, v_00_u03b2_2601_, v_00_u03b5_2602_, v_f_2603_, v_self_2604_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___lam__0(lean_object* v_f_2607_, lean_object* v_x_2608_){
_start:
{
if (lean_ptr_tag(v_x_2608_) == 0)
{
lean_object* v_a_2610_; lean_object* v___x_2612_; uint8_t v_isShared_2613_; uint8_t v_isSharedCheck_2618_; 
lean_dec_ref(v_f_2607_);
v_a_2610_ = lean_ctor_get(v_x_2608_, 0);
v_isSharedCheck_2618_ = !lean_is_exclusive(v_x_2608_);
if (v_isSharedCheck_2618_ == 0)
{
v___x_2612_ = v_x_2608_;
v_isShared_2613_ = v_isSharedCheck_2618_;
goto v_resetjp_2611_;
}
else
{
lean_inc(v_a_2610_);
lean_dec(v_x_2608_);
v___x_2612_ = lean_box(0);
v_isShared_2613_ = v_isSharedCheck_2618_;
goto v_resetjp_2611_;
}
v_resetjp_2611_:
{
lean_object* v___x_2615_; 
if (v_isShared_2613_ == 0)
{
v___x_2615_ = v___x_2612_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v_a_2610_);
v___x_2615_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
lean_object* v___x_2616_; 
v___x_2616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2615_);
return v___x_2616_;
}
}
}
else
{
lean_object* v_a_2619_; lean_object* v___x_2620_; 
v_a_2619_ = lean_ctor_get(v_x_2608_, 0);
lean_inc(v_a_2619_);
lean_dec_ref_known(v_x_2608_, 1);
v___x_2620_ = lean_apply_2(v_f_2607_, v_a_2619_, lean_box(0));
return v___x_2620_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___lam__0___boxed(lean_object* v_f_2621_, lean_object* v_x_2622_, lean_object* v___y_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l_Std_Async_EAsync_bind___redArg___lam__0(v_f_2621_, v_x_2622_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg(lean_object* v_self_2625_, lean_object* v_f_2626_){
_start:
{
lean_object* v___f_2628_; lean_object* v___x_2629_; uint8_t v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___f_2628_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2628_, 0, v_f_2626_);
v___x_2629_ = lean_unsigned_to_nat(0u);
v___x_2630_ = 0;
v___x_2631_ = lean_apply_1(v_self_2625_, lean_box(0));
v___x_2632_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2629_, v___x_2630_, v___x_2631_, v___f_2628_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___boxed(lean_object* v_self_2633_, lean_object* v_f_2634_, lean_object* v_a_2635_){
_start:
{
lean_object* v_res_2636_; 
v_res_2636_ = l_Std_Async_EAsync_bind___redArg(v_self_2633_, v_f_2634_);
return v_res_2636_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind(lean_object* v_00_u03b5_2637_, lean_object* v_00_u03b1_2638_, lean_object* v_00_u03b2_2639_, lean_object* v_self_2640_, lean_object* v_f_2641_){
_start:
{
lean_object* v___f_2643_; lean_object* v___x_2644_; uint8_t v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___f_2643_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2643_, 0, v_f_2641_);
v___x_2644_ = lean_unsigned_to_nat(0u);
v___x_2645_ = 0;
v___x_2646_ = lean_apply_1(v_self_2640_, lean_box(0));
v___x_2647_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2644_, v___x_2645_, v___x_2646_, v___f_2643_);
return v___x_2647_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___boxed(lean_object* v_00_u03b5_2648_, lean_object* v_00_u03b1_2649_, lean_object* v_00_u03b2_2650_, lean_object* v_self_2651_, lean_object* v_f_2652_, lean_object* v_a_2653_){
_start:
{
lean_object* v_res_2654_; 
v_res_2654_ = l_Std_Async_EAsync_bind(v_00_u03b5_2648_, v_00_u03b1_2649_, v_00_u03b2_2650_, v_self_2651_, v_f_2652_);
return v_res_2654_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___redArg(lean_object* v_x_2655_){
_start:
{
lean_object* v_val_2658_; lean_object* v___x_2660_; 
v___x_2660_ = lean_apply_1(v_x_2655_, lean_box(0));
if (lean_ptr_tag(v___x_2660_) == 0)
{
lean_object* v_a_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2668_; 
v_a_2661_ = lean_ctor_get(v___x_2660_, 0);
v_isSharedCheck_2668_ = !lean_is_exclusive(v___x_2660_);
if (v_isSharedCheck_2668_ == 0)
{
v___x_2663_ = v___x_2660_;
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_a_2661_);
lean_dec(v___x_2660_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2666_; 
if (v_isShared_2664_ == 0)
{
lean_ctor_set_tag(v___x_2663_, 1);
v___x_2666_ = v___x_2663_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v_a_2661_);
v___x_2666_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
v_val_2658_ = v___x_2666_;
goto v___jp_2657_;
}
}
}
else
{
lean_object* v_a_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2676_; 
v_a_2669_ = lean_ctor_get(v___x_2660_, 0);
v_isSharedCheck_2676_ = !lean_is_exclusive(v___x_2660_);
if (v_isSharedCheck_2676_ == 0)
{
v___x_2671_ = v___x_2660_;
v_isShared_2672_ = v_isSharedCheck_2676_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_a_2669_);
lean_dec(v___x_2660_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2676_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___x_2674_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set_tag(v___x_2671_, 0);
v___x_2674_ = v___x_2671_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v_a_2669_);
v___x_2674_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
v_val_2658_ = v___x_2674_;
goto v___jp_2657_;
}
}
}
v___jp_2657_:
{
lean_object* v___x_2659_; 
v___x_2659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2659_, 0, v_val_2658_);
return v___x_2659_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___redArg___boxed(lean_object* v_x_2677_, lean_object* v_a_2678_){
_start:
{
lean_object* v_res_2679_; 
v_res_2679_ = l_Std_Async_EAsync_lift___redArg(v_x_2677_);
return v_res_2679_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift(lean_object* v_00_u03b5_2680_, lean_object* v_00_u03b1_2681_, lean_object* v_x_2682_){
_start:
{
lean_object* v_val_2685_; lean_object* v___x_2687_; 
v___x_2687_ = lean_apply_1(v_x_2682_, lean_box(0));
if (lean_ptr_tag(v___x_2687_) == 0)
{
lean_object* v_a_2688_; lean_object* v___x_2690_; uint8_t v_isShared_2691_; uint8_t v_isSharedCheck_2695_; 
v_a_2688_ = lean_ctor_get(v___x_2687_, 0);
v_isSharedCheck_2695_ = !lean_is_exclusive(v___x_2687_);
if (v_isSharedCheck_2695_ == 0)
{
v___x_2690_ = v___x_2687_;
v_isShared_2691_ = v_isSharedCheck_2695_;
goto v_resetjp_2689_;
}
else
{
lean_inc(v_a_2688_);
lean_dec(v___x_2687_);
v___x_2690_ = lean_box(0);
v_isShared_2691_ = v_isSharedCheck_2695_;
goto v_resetjp_2689_;
}
v_resetjp_2689_:
{
lean_object* v___x_2693_; 
if (v_isShared_2691_ == 0)
{
lean_ctor_set_tag(v___x_2690_, 1);
v___x_2693_ = v___x_2690_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v_a_2688_);
v___x_2693_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
v_val_2685_ = v___x_2693_;
goto v___jp_2684_;
}
}
}
else
{
lean_object* v_a_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2703_; 
v_a_2696_ = lean_ctor_get(v___x_2687_, 0);
v_isSharedCheck_2703_ = !lean_is_exclusive(v___x_2687_);
if (v_isSharedCheck_2703_ == 0)
{
v___x_2698_ = v___x_2687_;
v_isShared_2699_ = v_isSharedCheck_2703_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_a_2696_);
lean_dec(v___x_2687_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2703_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___x_2701_; 
if (v_isShared_2699_ == 0)
{
lean_ctor_set_tag(v___x_2698_, 0);
v___x_2701_ = v___x_2698_;
goto v_reusejp_2700_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_a_2696_);
v___x_2701_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2700_;
}
v_reusejp_2700_:
{
v_val_2685_ = v___x_2701_;
goto v___jp_2684_;
}
}
}
v___jp_2684_:
{
lean_object* v___x_2686_; 
v___x_2686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2686_, 0, v_val_2685_);
return v___x_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___boxed(lean_object* v_00_u03b5_2704_, lean_object* v_00_u03b1_2705_, lean_object* v_x_2706_, lean_object* v_a_2707_){
_start:
{
lean_object* v_res_2708_; 
v_res_2708_ = l_Std_Async_EAsync_lift(v_00_u03b5_2704_, v_00_u03b1_2705_, v_x_2706_);
return v_res_2708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_wait___redArg(lean_object* v_self_2709_){
_start:
{
lean_object* v_val_2712_; lean_object* v___x_2718_; 
v___x_2718_ = lean_apply_1(v_self_2709_, lean_box(0));
if (lean_ptr_tag(v___x_2718_) == 0)
{
lean_object* v_a_2719_; lean_object* v___x_2720_; 
v_a_2719_ = lean_ctor_get(v___x_2718_, 0);
lean_inc(v_a_2719_);
lean_dec_ref_known(v___x_2718_, 1);
v___x_2720_ = lean_task_pure(v_a_2719_);
v_val_2712_ = v___x_2720_;
goto v___jp_2711_;
}
else
{
lean_object* v_a_2721_; 
v_a_2721_ = lean_ctor_get(v___x_2718_, 0);
lean_inc_ref(v_a_2721_);
lean_dec_ref_known(v___x_2718_, 1);
v_val_2712_ = v_a_2721_;
goto v___jp_2711_;
}
v___jp_2711_:
{
lean_object* v___x_2713_; 
v___x_2713_ = lean_task_get_own(v_val_2712_);
if (lean_obj_tag(v___x_2713_) == 0)
{
lean_object* v_a_2714_; uint8_t v_tag_2715_; 
v_a_2714_ = lean_ctor_get(v___x_2713_, 0);
lean_inc(v_a_2714_);
lean_dec_ref_known(v___x_2713_, 1);
v_tag_2715_ = 1;
struct lean_results_1 _res = {v_a_2714_, v_tag_2715_};
return _res;
}
else
{
lean_object* v_a_2716_; uint8_t v_tag_2717_; 
v_a_2716_ = lean_ctor_get(v___x_2713_, 0);
lean_inc(v_a_2716_);
lean_dec_ref_known(v___x_2713_, 1);
v_tag_2717_ = 0;
struct lean_results_1 _res = {v_a_2716_, v_tag_2717_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___redArg___boxed(lean_object* v_self_2722_, lean_object* v_a_2723_){
_start:
{
lean_object* v_res_2724_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_wait___redArg(v_self_2722_);
v_res_2724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2724_, 0, _res.v0);
}
return v_res_2724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_wait(lean_object* v_00_u03b5_2725_, lean_object* v_00_u03b1_2726_, lean_object* v_self_2727_){
_start:
{
lean_object* v_val_2730_; lean_object* v___x_2736_; 
v___x_2736_ = lean_apply_1(v_self_2727_, lean_box(0));
if (lean_ptr_tag(v___x_2736_) == 0)
{
lean_object* v_a_2737_; lean_object* v___x_2738_; 
v_a_2737_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_a_2737_);
lean_dec_ref_known(v___x_2736_, 1);
v___x_2738_ = lean_task_pure(v_a_2737_);
v_val_2730_ = v___x_2738_;
goto v___jp_2729_;
}
else
{
lean_object* v_a_2739_; 
v_a_2739_ = lean_ctor_get(v___x_2736_, 0);
lean_inc_ref(v_a_2739_);
lean_dec_ref_known(v___x_2736_, 1);
v_val_2730_ = v_a_2739_;
goto v___jp_2729_;
}
v___jp_2729_:
{
lean_object* v___x_2731_; 
v___x_2731_ = lean_task_get_own(v_val_2730_);
if (lean_obj_tag(v___x_2731_) == 0)
{
lean_object* v_a_2732_; uint8_t v_tag_2733_; 
v_a_2732_ = lean_ctor_get(v___x_2731_, 0);
lean_inc(v_a_2732_);
lean_dec_ref_known(v___x_2731_, 1);
v_tag_2733_ = 1;
struct lean_results_1 _res = {v_a_2732_, v_tag_2733_};
return _res;
}
else
{
lean_object* v_a_2734_; uint8_t v_tag_2735_; 
v_a_2734_ = lean_ctor_get(v___x_2731_, 0);
lean_inc(v_a_2734_);
lean_dec_ref_known(v___x_2731_, 1);
v_tag_2735_ = 0;
struct lean_results_1 _res = {v_a_2734_, v_tag_2735_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___boxed(lean_object* v_00_u03b5_2740_, lean_object* v_00_u03b1_2741_, lean_object* v_self_2742_, lean_object* v_a_2743_){
_start:
{
lean_object* v_res_2744_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_wait(v_00_u03b5_2740_, v_00_u03b1_2741_, v_self_2742_);
v_res_2744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2744_, 0, _res.v0);
}
return v_res_2744_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___lam__0(lean_object* v_x_2745_){
_start:
{
if (lean_ptr_tag(v_x_2745_) == 0)
{
lean_object* v_a_2746_; lean_object* v___x_2747_; 
v_a_2746_ = lean_ctor_get(v_x_2745_, 0);
lean_inc(v_a_2746_);
lean_dec_ref_known(v_x_2745_, 1);
v___x_2747_ = lean_task_pure(v_a_2746_);
return v___x_2747_;
}
else
{
lean_object* v_a_2748_; 
v_a_2748_ = lean_ctor_get(v_x_2745_, 0);
lean_inc_ref(v_a_2748_);
lean_dec_ref_known(v_x_2745_, 1);
return v_a_2748_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_asTask___redArg(lean_object* v_x_2750_, lean_object* v_prio_2751_){
_start:
{
lean_object* v___f_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; uint8_t v___x_2757_; lean_object* v___x_2758_; uint8_t v_tag_2759_; 
v___f_2753_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2754_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2754_, 0, lean_box(0));
lean_closure_set(v___x_2754_, 1, v_x_2750_);
v___x_2755_ = lean_io_as_task(v___x_2754_, v_prio_2751_);
v___x_2756_ = lean_unsigned_to_nat(0u);
v___x_2757_ = 1;
v___x_2758_ = lean_task_bind(v___x_2755_, v___f_2753_, v___x_2756_, v___x_2757_);
v_tag_2759_ = 0;
struct lean_results_1 _res = {v___x_2758_, v_tag_2759_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___boxed(lean_object* v_x_2760_, lean_object* v_prio_2761_, lean_object* v_a_2762_){
_start:
{
lean_object* v_res_2763_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_asTask___redArg(v_x_2760_, v_prio_2761_);
v_res_2763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2763_, 0, _res.v0);
}
return v_res_2763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_asTask(lean_object* v_00_u03b5_2764_, lean_object* v_00_u03b1_2765_, lean_object* v_x_2766_, lean_object* v_prio_2767_){
_start:
{
lean_object* v___f_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; uint8_t v___x_2773_; lean_object* v___x_2774_; uint8_t v_tag_2775_; 
v___f_2769_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2770_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2770_, 0, lean_box(0));
lean_closure_set(v___x_2770_, 1, v_x_2766_);
v___x_2771_ = lean_io_as_task(v___x_2770_, v_prio_2767_);
v___x_2772_ = lean_unsigned_to_nat(0u);
v___x_2773_ = 1;
v___x_2774_ = lean_task_bind(v___x_2771_, v___f_2769_, v___x_2772_, v___x_2773_);
v_tag_2775_ = 0;
struct lean_results_1 _res = {v___x_2774_, v_tag_2775_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___boxed(lean_object* v_00_u03b5_2776_, lean_object* v_00_u03b1_2777_, lean_object* v_x_2778_, lean_object* v_prio_2779_, lean_object* v_a_2780_){
_start:
{
lean_object* v_res_2781_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_asTask(v_00_u03b5_2776_, v_00_u03b1_2777_, v_x_2778_, v_prio_2779_);
v_res_2781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2781_, 0, _res.v0);
}
return v_res_2781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_block___redArg(lean_object* v_x_2782_, lean_object* v_prio_2783_){
_start:
{
lean_object* v___f_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; uint8_t v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; 
v___f_2785_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2786_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2786_, 0, lean_box(0));
lean_closure_set(v___x_2786_, 1, v_x_2782_);
v___x_2787_ = lean_io_as_task(v___x_2786_, v_prio_2783_);
v___x_2788_ = lean_unsigned_to_nat(0u);
v___x_2789_ = 1;
v___x_2790_ = lean_task_bind(v___x_2787_, v___f_2785_, v___x_2788_, v___x_2789_);
v___x_2791_ = lean_task_get_own(v___x_2790_);
if (lean_obj_tag(v___x_2791_) == 0)
{
lean_object* v_a_2792_; uint8_t v_tag_2793_; 
v_a_2792_ = lean_ctor_get(v___x_2791_, 0);
lean_inc(v_a_2792_);
lean_dec_ref_known(v___x_2791_, 1);
v_tag_2793_ = 1;
struct lean_results_1 _res = {v_a_2792_, v_tag_2793_};
return _res;
}
else
{
lean_object* v_a_2794_; uint8_t v_tag_2795_; 
v_a_2794_ = lean_ctor_get(v___x_2791_, 0);
lean_inc(v_a_2794_);
lean_dec_ref_known(v___x_2791_, 1);
v_tag_2795_ = 0;
struct lean_results_1 _res = {v_a_2794_, v_tag_2795_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___redArg___boxed(lean_object* v_x_2796_, lean_object* v_prio_2797_, lean_object* v_a_2798_){
_start:
{
lean_object* v_res_2799_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_block___redArg(v_x_2796_, v_prio_2797_);
v_res_2799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2799_, 0, _res.v0);
}
return v_res_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_block(lean_object* v_00_u03b5_2800_, lean_object* v_00_u03b1_2801_, lean_object* v_x_2802_, lean_object* v_prio_2803_){
_start:
{
lean_object* v___f_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; uint8_t v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; 
v___f_2805_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2806_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2806_, 0, lean_box(0));
lean_closure_set(v___x_2806_, 1, v_x_2802_);
v___x_2807_ = lean_io_as_task(v___x_2806_, v_prio_2803_);
v___x_2808_ = lean_unsigned_to_nat(0u);
v___x_2809_ = 1;
v___x_2810_ = lean_task_bind(v___x_2807_, v___f_2805_, v___x_2808_, v___x_2809_);
v___x_2811_ = lean_task_get_own(v___x_2810_);
if (lean_obj_tag(v___x_2811_) == 0)
{
lean_object* v_a_2812_; uint8_t v_tag_2813_; 
v_a_2812_ = lean_ctor_get(v___x_2811_, 0);
lean_inc(v_a_2812_);
lean_dec_ref_known(v___x_2811_, 1);
v_tag_2813_ = 1;
struct lean_results_1 _res = {v_a_2812_, v_tag_2813_};
return _res;
}
else
{
lean_object* v_a_2814_; uint8_t v_tag_2815_; 
v_a_2814_ = lean_ctor_get(v___x_2811_, 0);
lean_inc(v_a_2814_);
lean_dec_ref_known(v___x_2811_, 1);
v_tag_2815_ = 0;
struct lean_results_1 _res = {v_a_2814_, v_tag_2815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___boxed(lean_object* v_00_u03b5_2816_, lean_object* v_00_u03b1_2817_, lean_object* v_x_2818_, lean_object* v_prio_2819_, lean_object* v_a_2820_){
_start:
{
lean_object* v_res_2821_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_block(v_00_u03b5_2816_, v_00_u03b1_2817_, v_x_2818_, v_prio_2819_);
v_res_2821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2821_, 0, _res.v0);
}
return v_res_2821_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___redArg(lean_object* v_e_2822_){
_start:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; 
v___x_2824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2824_, 0, v_e_2822_);
v___x_2825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2825_, 0, v___x_2824_);
return v___x_2825_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___redArg___boxed(lean_object* v_e_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v_res_2828_; 
v_res_2828_ = l_Std_Async_EAsync_throw___redArg(v_e_2826_);
return v_res_2828_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw(lean_object* v_00_u03b5_2829_, lean_object* v_00_u03b1_2830_, lean_object* v_e_2831_){
_start:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2833_, 0, v_e_2831_);
v___x_2834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2833_);
return v___x_2834_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___boxed(lean_object* v_00_u03b5_2835_, lean_object* v_00_u03b1_2836_, lean_object* v_e_2837_, lean_object* v_a_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Std_Async_EAsync_throw(v_00_u03b5_2835_, v_00_u03b1_2836_, v_e_2837_);
return v_res_2839_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___lam__0(lean_object* v_f_2840_, lean_object* v_x_2841_){
_start:
{
if (lean_ptr_tag(v_x_2841_) == 0)
{
lean_object* v_a_2843_; lean_object* v___x_2844_; 
v_a_2843_ = lean_ctor_get(v_x_2841_, 0);
lean_inc(v_a_2843_);
lean_dec_ref_known(v_x_2841_, 1);
v___x_2844_ = lean_apply_2(v_f_2840_, v_a_2843_, lean_box(0));
return v___x_2844_;
}
else
{
lean_object* v___x_2845_; 
lean_dec_ref(v_f_2840_);
v___x_2845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2845_, 0, v_x_2841_);
return v___x_2845_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed(lean_object* v_f_2846_, lean_object* v_x_2847_, lean_object* v___y_2848_){
_start:
{
lean_object* v_res_2849_; 
v_res_2849_ = l_Std_Async_EAsync_tryCatch___redArg___lam__0(v_f_2846_, v_x_2847_);
return v_res_2849_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg(lean_object* v_x_2850_, lean_object* v_f_2851_, lean_object* v_prio_2852_, uint8_t v_sync_2853_){
_start:
{
lean_object* v___f_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___f_2855_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2855_, 0, v_f_2851_);
v___x_2856_ = lean_apply_1(v_x_2850_, lean_box(0));
v___x_2857_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_2852_, v_sync_2853_, v___x_2856_, v___f_2855_);
return v___x_2857_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___boxed(lean_object* v_x_2858_, lean_object* v_f_2859_, lean_object* v_prio_2860_, lean_object* v_sync_2861_, lean_object* v_a_2862_){
_start:
{
uint8_t v_sync_boxed_2863_; lean_object* v_res_2864_; 
v_sync_boxed_2863_ = lean_unbox(v_sync_2861_);
v_res_2864_ = l_Std_Async_EAsync_tryCatch___redArg(v_x_2858_, v_f_2859_, v_prio_2860_, v_sync_boxed_2863_);
return v_res_2864_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch(lean_object* v_00_u03b5_2865_, lean_object* v_00_u03b1_2866_, lean_object* v_x_2867_, lean_object* v_f_2868_, lean_object* v_prio_2869_, uint8_t v_sync_2870_){
_start:
{
lean_object* v___f_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; 
v___f_2872_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2872_, 0, v_f_2868_);
v___x_2873_ = lean_apply_1(v_x_2867_, lean_box(0));
v___x_2874_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_2869_, v_sync_2870_, v___x_2873_, v___f_2872_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___boxed(lean_object* v_00_u03b5_2875_, lean_object* v_00_u03b1_2876_, lean_object* v_x_2877_, lean_object* v_f_2878_, lean_object* v_prio_2879_, lean_object* v_sync_2880_, lean_object* v_a_2881_){
_start:
{
uint8_t v_sync_boxed_2882_; lean_object* v_res_2883_; 
v_sync_boxed_2882_ = lean_unbox(v_sync_2880_);
v_res_2883_ = l_Std_Async_EAsync_tryCatch(v_00_u03b5_2875_, v_00_u03b1_2876_, v_x_2877_, v_f_2878_, v_prio_2879_, v_sync_boxed_2882_);
return v_res_2883_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0(lean_object* v_a_2884_, lean_object* v_____do__lift_2885_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2885_) == 0)
{
lean_object* v_a_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2895_; 
lean_dec(v_a_2884_);
v_a_2887_ = lean_ctor_get(v_____do__lift_2885_, 0);
v_isSharedCheck_2895_ = !lean_is_exclusive(v_____do__lift_2885_);
if (v_isSharedCheck_2895_ == 0)
{
v___x_2889_ = v_____do__lift_2885_;
v_isShared_2890_ = v_isSharedCheck_2895_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_a_2887_);
lean_dec(v_____do__lift_2885_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2895_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
lean_object* v___x_2892_; 
if (v_isShared_2890_ == 0)
{
v___x_2892_ = v___x_2889_;
goto v_reusejp_2891_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v_a_2887_);
v___x_2892_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2891_;
}
v_reusejp_2891_:
{
lean_object* v___x_2893_; 
v___x_2893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2893_, 0, v___x_2892_);
return v___x_2893_;
}
}
}
else
{
lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2903_; 
v_isSharedCheck_2903_ = !lean_is_exclusive(v_____do__lift_2885_);
if (v_isSharedCheck_2903_ == 0)
{
lean_object* v_unused_2904_; 
v_unused_2904_ = lean_ctor_get(v_____do__lift_2885_, 0);
lean_dec(v_unused_2904_);
v___x_2897_ = v_____do__lift_2885_;
v_isShared_2898_ = v_isSharedCheck_2903_;
goto v_resetjp_2896_;
}
else
{
lean_dec(v_____do__lift_2885_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2903_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2900_; 
if (v_isShared_2898_ == 0)
{
lean_ctor_set_tag(v___x_2897_, 0);
lean_ctor_set(v___x_2897_, 0, v_a_2884_);
v___x_2900_ = v___x_2897_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2902_; 
v_reuseFailAlloc_2902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2902_, 0, v_a_2884_);
v___x_2900_ = v_reuseFailAlloc_2902_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
lean_object* v___x_2901_; 
v___x_2901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2901_, 0, v___x_2900_);
return v___x_2901_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0___boxed(lean_object* v_a_2905_, lean_object* v_____do__lift_2906_, lean_object* v___y_2907_){
_start:
{
lean_object* v_res_2908_; 
v_res_2908_ = l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0(v_a_2905_, v_____do__lift_2906_);
return v_res_2908_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1(lean_object* v_a_2909_, lean_object* v_____do__lift_2910_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2910_) == 0)
{
lean_object* v_a_2912_; lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2920_; 
lean_dec(v_a_2909_);
v_a_2912_ = lean_ctor_get(v_____do__lift_2910_, 0);
v_isSharedCheck_2920_ = !lean_is_exclusive(v_____do__lift_2910_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2914_ = v_____do__lift_2910_;
v_isShared_2915_ = v_isSharedCheck_2920_;
goto v_resetjp_2913_;
}
else
{
lean_inc(v_a_2912_);
lean_dec(v_____do__lift_2910_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2920_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
lean_object* v___x_2917_; 
if (v_isShared_2915_ == 0)
{
v___x_2917_ = v___x_2914_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v_a_2912_);
v___x_2917_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
lean_object* v___x_2918_; 
v___x_2918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2918_, 0, v___x_2917_);
return v___x_2918_;
}
}
}
else
{
lean_object* v_a_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2930_; 
v_a_2921_ = lean_ctor_get(v_____do__lift_2910_, 0);
v_isSharedCheck_2930_ = !lean_is_exclusive(v_____do__lift_2910_);
if (v_isSharedCheck_2930_ == 0)
{
v___x_2923_ = v_____do__lift_2910_;
v_isShared_2924_ = v_isSharedCheck_2930_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_a_2921_);
lean_dec(v_____do__lift_2910_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2930_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2925_; lean_object* v___x_2927_; 
v___x_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2925_, 0, v_a_2909_);
lean_ctor_set(v___x_2925_, 1, v_a_2921_);
if (v_isShared_2924_ == 0)
{
lean_ctor_set(v___x_2923_, 0, v___x_2925_);
v___x_2927_ = v___x_2923_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v___x_2925_);
v___x_2927_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
lean_object* v___x_2928_; 
v___x_2928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2928_, 0, v___x_2927_);
return v___x_2928_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1___boxed(lean_object* v_a_2931_, lean_object* v_____do__lift_2932_, lean_object* v___y_2933_){
_start:
{
lean_object* v_res_2934_; 
v_res_2934_ = l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1(v_a_2931_, v_____do__lift_2932_);
return v_res_2934_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2(lean_object* v_f_2935_, lean_object* v_x_2936_){
_start:
{
if (lean_ptr_tag(v_x_2936_) == 0)
{
lean_object* v_a_2938_; lean_object* v___f_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; uint8_t v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v_a_2938_ = lean_ctor_get(v_x_2936_, 0);
lean_inc(v_a_2938_);
lean_dec_ref_known(v_x_2936_, 1);
v___f_2939_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2939_, 0, v_a_2938_);
v___x_2940_ = lean_box(0);
v___x_2941_ = lean_unsigned_to_nat(0u);
v___x_2942_ = 0;
v___x_2943_ = lean_apply_2(v_f_2935_, v___x_2940_, lean_box(0));
v___x_2944_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2941_, v___x_2942_, v___x_2943_, v___f_2939_);
return v___x_2944_;
}
else
{
lean_object* v_a_2945_; lean_object* v___x_2947_; uint8_t v_isShared_2948_; uint8_t v_isSharedCheck_2957_; 
v_a_2945_ = lean_ctor_get(v_x_2936_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v_x_2936_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2947_ = v_x_2936_;
v_isShared_2948_ = v_isSharedCheck_2957_;
goto v_resetjp_2946_;
}
else
{
lean_inc(v_a_2945_);
lean_dec(v_x_2936_);
v___x_2947_ = lean_box(0);
v_isShared_2948_ = v_isSharedCheck_2957_;
goto v_resetjp_2946_;
}
v_resetjp_2946_:
{
lean_object* v___f_2949_; lean_object* v___x_2951_; 
lean_inc(v_a_2945_);
v___f_2949_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_2949_, 0, v_a_2945_);
if (v_isShared_2948_ == 0)
{
v___x_2951_ = v___x_2947_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_a_2945_);
v___x_2951_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
lean_object* v___x_2952_; uint8_t v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2952_ = lean_unsigned_to_nat(0u);
v___x_2953_ = 0;
v___x_2954_ = lean_apply_2(v_f_2935_, v___x_2951_, lean_box(0));
v___x_2955_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2952_, v___x_2953_, v___x_2954_, v___f_2949_);
return v___x_2955_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2___boxed(lean_object* v_f_2958_, lean_object* v_x_2959_, lean_object* v___y_2960_){
_start:
{
lean_object* v_res_2961_; 
v_res_2961_ = l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2(v_f_2958_, v_x_2959_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object* v_x_2962_, lean_object* v_f_2963_, lean_object* v_prio_2964_, uint8_t v_sync_2965_){
_start:
{
lean_object* v___f_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; 
v___f_2967_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_2967_, 0, v_f_2963_);
v___x_2968_ = lean_apply_1(v_x_2962_, lean_box(0));
v___x_2969_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_2964_, v_sync_2965_, v___x_2968_, v___f_2967_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___boxed(lean_object* v_x_2970_, lean_object* v_f_2971_, lean_object* v_prio_2972_, lean_object* v_sync_2973_, lean_object* v_a_2974_){
_start:
{
uint8_t v_sync_boxed_2975_; lean_object* v_res_2976_; 
v_sync_boxed_2975_ = lean_unbox(v_sync_2973_);
v_res_2976_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v_x_2970_, v_f_2971_, v_prio_2972_, v_sync_boxed_2975_);
return v_res_2976_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27(lean_object* v_00_u03b5_2977_, lean_object* v_00_u03b1_2978_, lean_object* v_00_u03b2_2979_, lean_object* v_x_2980_, lean_object* v_f_2981_, lean_object* v_prio_2982_, uint8_t v_sync_2983_){
_start:
{
lean_object* v___x_2985_; 
v___x_2985_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v_x_2980_, v_f_2981_, v_prio_2982_, v_sync_2983_);
return v___x_2985_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___boxed(lean_object* v_00_u03b5_2986_, lean_object* v_00_u03b1_2987_, lean_object* v_00_u03b2_2988_, lean_object* v_x_2989_, lean_object* v_f_2990_, lean_object* v_prio_2991_, lean_object* v_sync_2992_, lean_object* v_a_2993_){
_start:
{
uint8_t v_sync_boxed_2994_; lean_object* v_res_2995_; 
v_sync_boxed_2994_ = lean_unbox(v_sync_2992_);
v_res_2995_ = l_Std_Async_EAsync_tryFinally_x27(v_00_u03b5_2986_, v_00_u03b1_2987_, v_00_u03b2_2988_, v_x_2989_, v_f_2990_, v_prio_2991_, v_sync_boxed_2994_);
return v_res_2995_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___redArg(lean_object* v_x_2996_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2998_, 0, v_x_2996_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___redArg___boxed(lean_object* v_x_2999_, lean_object* v_a_3000_){
_start:
{
lean_object* v_res_3001_; 
v_res_3001_ = l_Std_Async_EAsync_await___redArg(v_x_2999_);
return v_res_3001_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await(lean_object* v_00_u03b5_3002_, lean_object* v_00_u03b1_3003_, lean_object* v_x_3004_){
_start:
{
lean_object* v___x_3006_; 
v___x_3006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3006_, 0, v_x_3004_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___boxed(lean_object* v_00_u03b5_3007_, lean_object* v_00_u03b1_3008_, lean_object* v_x_3009_, lean_object* v_a_3010_){
_start:
{
lean_object* v_res_3011_; 
v_res_3011_ = l_Std_Async_EAsync_await(v_00_u03b5_3007_, v_00_u03b1_3008_, v_x_3009_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___redArg(lean_object* v_self_3012_, lean_object* v_prio_3013_){
_start:
{
lean_object* v___f_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; uint8_t v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___f_3015_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_3016_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3016_, 0, lean_box(0));
lean_closure_set(v___x_3016_, 1, v_self_3012_);
v___x_3017_ = lean_io_as_task(v___x_3016_, v_prio_3013_);
v___x_3018_ = lean_unsigned_to_nat(0u);
v___x_3019_ = 1;
v___x_3020_ = lean_task_bind(v___x_3017_, v___f_3015_, v___x_3018_, v___x_3019_);
v___x_3021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3021_, 0, v___x_3020_);
v___x_3022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
return v___x_3022_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___redArg___boxed(lean_object* v_self_3023_, lean_object* v_prio_3024_, lean_object* v_a_3025_){
_start:
{
lean_object* v_res_3026_; 
v_res_3026_ = l_Std_Async_EAsync_async___redArg(v_self_3023_, v_prio_3024_);
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async(lean_object* v_00_u03b5_3027_, lean_object* v_00_u03b1_3028_, lean_object* v_self_3029_, lean_object* v_prio_3030_){
_start:
{
lean_object* v___f_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; uint8_t v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; 
v___f_3032_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_3033_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3033_, 0, lean_box(0));
lean_closure_set(v___x_3033_, 1, v_self_3029_);
v___x_3034_ = lean_io_as_task(v___x_3033_, v_prio_3030_);
v___x_3035_ = lean_unsigned_to_nat(0u);
v___x_3036_ = 1;
v___x_3037_ = lean_task_bind(v___x_3034_, v___f_3032_, v___x_3035_, v___x_3036_);
v___x_3038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3037_);
v___x_3039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3039_, 0, v___x_3038_);
return v___x_3039_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___boxed(lean_object* v_00_u03b5_3040_, lean_object* v_00_u03b1_3041_, lean_object* v_self_3042_, lean_object* v_prio_3043_, lean_object* v_a_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l_Std_Async_EAsync_async(v_00_u03b5_3040_, v_00_u03b1_3041_, v_self_3042_, v_prio_3043_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__0(lean_object* v_00_u03b1_3046_, lean_object* v_00_u03b2_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; uint8_t v___x_3053_; lean_object* v___x_3054_; lean_object* v___y_3056_; 
lean_inc(v___y_3048_);
v___x_3051_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_3051_, 0, lean_box(0));
lean_closure_set(v___x_3051_, 1, lean_box(0));
lean_closure_set(v___x_3051_, 2, lean_box(0));
lean_closure_set(v___x_3051_, 3, v___y_3048_);
v___x_3052_ = lean_unsigned_to_nat(0u);
v___x_3053_ = 0;
v___x_3054_ = lean_apply_1(v___y_3049_, lean_box(0));
if (lean_ptr_tag(v___x_3054_) == 0)
{
lean_object* v_a_3058_; 
lean_dec_ref(v___x_3051_);
v_a_3058_ = lean_ctor_get(v___x_3054_, 0);
lean_inc(v_a_3058_);
lean_dec_ref_known(v___x_3054_, 1);
if (lean_obj_tag(v_a_3058_) == 0)
{
lean_object* v_a_3059_; lean_object* v___x_3061_; uint8_t v_isShared_3062_; uint8_t v_isSharedCheck_3066_; 
lean_dec(v___y_3048_);
v_a_3059_ = lean_ctor_get(v_a_3058_, 0);
v_isSharedCheck_3066_ = !lean_is_exclusive(v_a_3058_);
if (v_isSharedCheck_3066_ == 0)
{
v___x_3061_ = v_a_3058_;
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
else
{
lean_inc(v_a_3059_);
lean_dec(v_a_3058_);
v___x_3061_ = lean_box(0);
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
v_resetjp_3060_:
{
lean_object* v___x_3064_; 
if (v_isShared_3062_ == 0)
{
v___x_3064_ = v___x_3061_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v_a_3059_);
v___x_3064_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
v___y_3056_ = v___x_3064_;
goto v___jp_3055_;
}
}
}
else
{
lean_object* v_a_3067_; lean_object* v___x_3069_; uint8_t v_isShared_3070_; uint8_t v_isSharedCheck_3075_; 
v_a_3067_ = lean_ctor_get(v_a_3058_, 0);
v_isSharedCheck_3075_ = !lean_is_exclusive(v_a_3058_);
if (v_isSharedCheck_3075_ == 0)
{
v___x_3069_ = v_a_3058_;
v_isShared_3070_ = v_isSharedCheck_3075_;
goto v_resetjp_3068_;
}
else
{
lean_inc(v_a_3067_);
lean_dec(v_a_3058_);
v___x_3069_ = lean_box(0);
v_isShared_3070_ = v_isSharedCheck_3075_;
goto v_resetjp_3068_;
}
v_resetjp_3068_:
{
lean_object* v___x_3071_; lean_object* v___x_3073_; 
v___x_3071_ = lean_apply_1(v___y_3048_, v_a_3067_);
if (v_isShared_3070_ == 0)
{
lean_ctor_set(v___x_3069_, 0, v___x_3071_);
v___x_3073_ = v___x_3069_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v___x_3071_);
v___x_3073_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
v___y_3056_ = v___x_3073_;
goto v___jp_3055_;
}
}
}
}
else
{
lean_object* v_a_3076_; lean_object* v___x_3078_; uint8_t v_isShared_3079_; uint8_t v_isSharedCheck_3084_; 
lean_dec(v___y_3048_);
v_a_3076_ = lean_ctor_get(v___x_3054_, 0);
v_isSharedCheck_3084_ = !lean_is_exclusive(v___x_3054_);
if (v_isSharedCheck_3084_ == 0)
{
v___x_3078_ = v___x_3054_;
v_isShared_3079_ = v_isSharedCheck_3084_;
goto v_resetjp_3077_;
}
else
{
lean_inc(v_a_3076_);
lean_dec(v___x_3054_);
v___x_3078_ = lean_box(0);
v_isShared_3079_ = v_isSharedCheck_3084_;
goto v_resetjp_3077_;
}
v_resetjp_3077_:
{
lean_object* v___x_3080_; lean_object* v___x_3082_; 
v___x_3080_ = lean_task_map(v___x_3051_, v_a_3076_, v___x_3052_, v___x_3053_);
if (v_isShared_3079_ == 0)
{
lean_ctor_set(v___x_3078_, 0, v___x_3080_);
v___x_3082_ = v___x_3078_;
goto v_reusejp_3081_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v___x_3080_);
v___x_3082_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3081_;
}
v_reusejp_3081_:
{
return v___x_3082_;
}
}
}
v___jp_3055_:
{
lean_object* v___x_3057_; 
v___x_3057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3057_, 0, v___y_3056_);
return v___x_3057_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__0___boxed(lean_object* v_00_u03b1_3085_, lean_object* v_00_u03b2_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_){
_start:
{
lean_object* v_res_3090_; 
v_res_3090_ = l_Std_Async_EAsync_instFunctor___redArg___lam__0(v_00_u03b1_3085_, v_00_u03b2_3086_, v___y_3087_, v___y_3088_);
return v_res_3090_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__1(lean_object* v___f_3091_, lean_object* v_00_u03b1_3092_, lean_object* v_00_u03b2_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_){
_start:
{
lean_object* v___x_3097_; lean_object* v___x_3098_; 
v___x_3097_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_3097_, 0, lean_box(0));
lean_closure_set(v___x_3097_, 1, lean_box(0));
lean_closure_set(v___x_3097_, 2, v___y_3094_);
v___x_3098_ = lean_apply_5(v___f_3091_, lean_box(0), lean_box(0), v___x_3097_, v___y_3095_, lean_box(0));
return v___x_3098_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__1___boxed(lean_object* v___f_3099_, lean_object* v_00_u03b1_3100_, lean_object* v_00_u03b2_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_){
_start:
{
lean_object* v_res_3105_; 
v_res_3105_ = l_Std_Async_EAsync_instFunctor___redArg___lam__1(v___f_3099_, v_00_u03b1_3100_, v_00_u03b2_3101_, v___y_3102_, v___y_3103_);
return v_res_3105_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg(){
_start:
{
lean_object* v___x_3113_; 
v___x_3113_ = ((lean_object*)(l_Std_Async_EAsync_instFunctor___redArg___closed__2));
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___boxed(lean_object* v___dummy_3114_){
_start:
{
lean_object* v_res_3115_; 
v_res_3115_ = l_Std_Async_EAsync_instFunctor___redArg();
return v_res_3115_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instFunctor___closed__0(void){
_start:
{
lean_object* v___x_3116_; 
v___x_3116_ = l_Std_Async_EAsync_instFunctor___redArg();
return v___x_3116_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor(lean_object* v_00_u03b5_3117_){
_start:
{
lean_object* v___x_3118_; 
v___x_3118_ = lean_obj_once(&l_Std_Async_EAsync_instFunctor___closed__0, &l_Std_Async_EAsync_instFunctor___closed__0_once, _init_l_Std_Async_EAsync_instFunctor___closed__0);
return v___x_3118_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__0(lean_object* v_00_u03b1_3119_, lean_object* v___y_3120_){
_start:
{
lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3122_, 0, v___y_3120_);
v___x_3123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3123_, 0, v___x_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__0___boxed(lean_object* v_00_u03b1_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
lean_object* v_res_3127_; 
v_res_3127_ = l_Std_Async_EAsync_instMonad___redArg___lam__0(v_00_u03b1_3124_, v___y_3125_);
return v_res_3127_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__1(lean_object* v_x_3128_, lean_object* v_x_3129_){
_start:
{
if (lean_ptr_tag(v_x_3129_) == 0)
{
lean_object* v_a_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3139_; 
lean_dec_ref(v_x_3128_);
v_a_3131_ = lean_ctor_get(v_x_3129_, 0);
v_isSharedCheck_3139_ = !lean_is_exclusive(v_x_3129_);
if (v_isSharedCheck_3139_ == 0)
{
v___x_3133_ = v_x_3129_;
v_isShared_3134_ = v_isSharedCheck_3139_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_a_3131_);
lean_dec(v_x_3129_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3139_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
lean_object* v___x_3136_; 
if (v_isShared_3134_ == 0)
{
v___x_3136_ = v___x_3133_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3138_; 
v_reuseFailAlloc_3138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3138_, 0, v_a_3131_);
v___x_3136_ = v_reuseFailAlloc_3138_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
lean_object* v___x_3137_; 
v___x_3137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
return v___x_3137_;
}
}
}
else
{
lean_object* v_a_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; uint8_t v___x_3144_; lean_object* v___x_3145_; lean_object* v___y_3147_; 
v_a_3140_ = lean_ctor_get(v_x_3129_, 0);
lean_inc_n(v_a_3140_, 2);
lean_dec_ref_known(v_x_3129_, 1);
v___x_3141_ = lean_box(0);
v___x_3142_ = lean_alloc_closure((void*)(l_Except_map___boxed), 5, 4);
lean_closure_set(v___x_3142_, 0, lean_box(0));
lean_closure_set(v___x_3142_, 1, lean_box(0));
lean_closure_set(v___x_3142_, 2, lean_box(0));
lean_closure_set(v___x_3142_, 3, v_a_3140_);
v___x_3143_ = lean_unsigned_to_nat(0u);
v___x_3144_ = 0;
v___x_3145_ = lean_apply_2(v_x_3128_, v___x_3141_, lean_box(0));
if (lean_ptr_tag(v___x_3145_) == 0)
{
lean_object* v_a_3149_; 
lean_dec_ref(v___x_3142_);
v_a_3149_ = lean_ctor_get(v___x_3145_, 0);
lean_inc(v_a_3149_);
lean_dec_ref_known(v___x_3145_, 1);
if (lean_obj_tag(v_a_3149_) == 0)
{
lean_object* v_a_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3157_; 
lean_dec(v_a_3140_);
v_a_3150_ = lean_ctor_get(v_a_3149_, 0);
v_isSharedCheck_3157_ = !lean_is_exclusive(v_a_3149_);
if (v_isSharedCheck_3157_ == 0)
{
v___x_3152_ = v_a_3149_;
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_a_3150_);
lean_dec(v_a_3149_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3157_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___x_3155_; 
if (v_isShared_3153_ == 0)
{
v___x_3155_ = v___x_3152_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_a_3150_);
v___x_3155_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
v___y_3147_ = v___x_3155_;
goto v___jp_3146_;
}
}
}
else
{
lean_object* v_a_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3166_; 
v_a_3158_ = lean_ctor_get(v_a_3149_, 0);
v_isSharedCheck_3166_ = !lean_is_exclusive(v_a_3149_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3160_ = v_a_3149_;
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_a_3158_);
lean_dec(v_a_3149_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
lean_object* v___x_3162_; lean_object* v___x_3164_; 
v___x_3162_ = lean_apply_1(v_a_3140_, v_a_3158_);
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 0, v___x_3162_);
v___x_3164_ = v___x_3160_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v___x_3162_);
v___x_3164_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
v___y_3147_ = v___x_3164_;
goto v___jp_3146_;
}
}
}
}
else
{
lean_object* v_a_3167_; lean_object* v___x_3169_; uint8_t v_isShared_3170_; uint8_t v_isSharedCheck_3175_; 
lean_dec(v_a_3140_);
v_a_3167_ = lean_ctor_get(v___x_3145_, 0);
v_isSharedCheck_3175_ = !lean_is_exclusive(v___x_3145_);
if (v_isSharedCheck_3175_ == 0)
{
v___x_3169_ = v___x_3145_;
v_isShared_3170_ = v_isSharedCheck_3175_;
goto v_resetjp_3168_;
}
else
{
lean_inc(v_a_3167_);
lean_dec(v___x_3145_);
v___x_3169_ = lean_box(0);
v_isShared_3170_ = v_isSharedCheck_3175_;
goto v_resetjp_3168_;
}
v_resetjp_3168_:
{
lean_object* v___x_3171_; lean_object* v___x_3173_; 
v___x_3171_ = lean_task_map(v___x_3142_, v_a_3167_, v___x_3143_, v___x_3144_);
if (v_isShared_3170_ == 0)
{
lean_ctor_set(v___x_3169_, 0, v___x_3171_);
v___x_3173_ = v___x_3169_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3174_; 
v_reuseFailAlloc_3174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3174_, 0, v___x_3171_);
v___x_3173_ = v_reuseFailAlloc_3174_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
return v___x_3173_;
}
}
}
v___jp_3146_:
{
lean_object* v___x_3148_; 
v___x_3148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3148_, 0, v___y_3147_);
return v___x_3148_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__1___boxed(lean_object* v_x_3176_, lean_object* v_x_3177_, lean_object* v___y_3178_){
_start:
{
lean_object* v_res_3179_; 
v_res_3179_ = l_Std_Async_EAsync_instMonad___redArg___lam__1(v_x_3176_, v_x_3177_);
return v_res_3179_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__2(lean_object* v_00_u03b1_3180_, lean_object* v_00_u03b2_3181_, lean_object* v_f_3182_, lean_object* v_x_3183_){
_start:
{
lean_object* v___f_3185_; lean_object* v___x_3186_; uint8_t v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; 
v___f_3185_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3185_, 0, v_x_3183_);
v___x_3186_ = lean_unsigned_to_nat(0u);
v___x_3187_ = 0;
v___x_3188_ = lean_apply_1(v_f_3182_, lean_box(0));
v___x_3189_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3186_, v___x_3187_, v___x_3188_, v___f_3185_);
return v___x_3189_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__2___boxed(lean_object* v_00_u03b1_3190_, lean_object* v_00_u03b2_3191_, lean_object* v_f_3192_, lean_object* v_x_3193_, lean_object* v___y_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l_Std_Async_EAsync_instMonad___redArg___lam__2(v_00_u03b1_3190_, v_00_u03b2_3191_, v_f_3192_, v_x_3193_);
return v_res_3195_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__3(lean_object* v___f_3196_, lean_object* v_a_3197_, lean_object* v_x_3198_){
_start:
{
if (lean_ptr_tag(v_x_3198_) == 0)
{
lean_object* v_a_3200_; lean_object* v___x_3202_; uint8_t v_isShared_3203_; uint8_t v_isSharedCheck_3208_; 
lean_dec(v_a_3197_);
lean_dec_ref(v___f_3196_);
v_a_3200_ = lean_ctor_get(v_x_3198_, 0);
v_isSharedCheck_3208_ = !lean_is_exclusive(v_x_3198_);
if (v_isSharedCheck_3208_ == 0)
{
v___x_3202_ = v_x_3198_;
v_isShared_3203_ = v_isSharedCheck_3208_;
goto v_resetjp_3201_;
}
else
{
lean_inc(v_a_3200_);
lean_dec(v_x_3198_);
v___x_3202_ = lean_box(0);
v_isShared_3203_ = v_isSharedCheck_3208_;
goto v_resetjp_3201_;
}
v_resetjp_3201_:
{
lean_object* v___x_3205_; 
if (v_isShared_3203_ == 0)
{
v___x_3205_ = v___x_3202_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v_a_3200_);
v___x_3205_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
lean_object* v___x_3206_; 
v___x_3206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3206_, 0, v___x_3205_);
return v___x_3206_;
}
}
}
else
{
lean_object* v___x_3209_; 
lean_dec_ref_known(v_x_3198_, 1);
v___x_3209_ = lean_apply_3(v___f_3196_, lean_box(0), v_a_3197_, lean_box(0));
return v___x_3209_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__3___boxed(lean_object* v___f_3210_, lean_object* v_a_3211_, lean_object* v_x_3212_, lean_object* v___y_3213_){
_start:
{
lean_object* v_res_3214_; 
v_res_3214_ = l_Std_Async_EAsync_instMonad___redArg___lam__3(v___f_3210_, v_a_3211_, v_x_3212_);
return v_res_3214_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__4(lean_object* v___f_3215_, lean_object* v_y_3216_, lean_object* v_x_3217_){
_start:
{
if (lean_ptr_tag(v_x_3217_) == 0)
{
lean_object* v___x_3219_; 
lean_dec_ref(v_y_3216_);
lean_dec_ref(v___f_3215_);
v___x_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3219_, 0, v_x_3217_);
return v___x_3219_;
}
else
{
lean_object* v_a_3220_; lean_object* v___f_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; uint8_t v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
v_a_3220_ = lean_ctor_get(v_x_3217_, 0);
lean_inc(v_a_3220_);
lean_dec_ref_known(v_x_3217_, 1);
v___f_3221_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_3221_, 0, v___f_3215_);
lean_closure_set(v___f_3221_, 1, v_a_3220_);
v___x_3222_ = lean_box(0);
v___x_3223_ = lean_unsigned_to_nat(0u);
v___x_3224_ = 0;
v___x_3225_ = lean_apply_2(v_y_3216_, v___x_3222_, lean_box(0));
v___x_3226_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3223_, v___x_3224_, v___x_3225_, v___f_3221_);
return v___x_3226_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__4___boxed(lean_object* v___f_3227_, lean_object* v_y_3228_, lean_object* v_x_3229_, lean_object* v___y_3230_){
_start:
{
lean_object* v_res_3231_; 
v_res_3231_ = l_Std_Async_EAsync_instMonad___redArg___lam__4(v___f_3227_, v_y_3228_, v_x_3229_);
return v_res_3231_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__5(lean_object* v___f_3232_, lean_object* v_00_u03b1_3233_, lean_object* v_00_u03b2_3234_, lean_object* v_x_3235_, lean_object* v_y_3236_){
_start:
{
lean_object* v___f_3238_; lean_object* v___x_3239_; uint8_t v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v___f_3238_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3238_, 0, v___f_3232_);
lean_closure_set(v___f_3238_, 1, v_y_3236_);
v___x_3239_ = lean_unsigned_to_nat(0u);
v___x_3240_ = 0;
v___x_3241_ = lean_apply_1(v_x_3235_, lean_box(0));
v___x_3242_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3239_, v___x_3240_, v___x_3241_, v___f_3238_);
return v___x_3242_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__5___boxed(lean_object* v___f_3243_, lean_object* v_00_u03b1_3244_, lean_object* v_00_u03b2_3245_, lean_object* v_x_3246_, lean_object* v_y_3247_, lean_object* v___y_3248_){
_start:
{
lean_object* v_res_3249_; 
v_res_3249_ = l_Std_Async_EAsync_instMonad___redArg___lam__5(v___f_3243_, v_00_u03b1_3244_, v_00_u03b2_3245_, v_x_3246_, v_y_3247_);
return v_res_3249_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__6(lean_object* v_y_3250_, lean_object* v_x_3251_){
_start:
{
if (lean_ptr_tag(v_x_3251_) == 0)
{
lean_object* v_a_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3261_; 
lean_dec_ref(v_y_3250_);
v_a_3253_ = lean_ctor_get(v_x_3251_, 0);
v_isSharedCheck_3261_ = !lean_is_exclusive(v_x_3251_);
if (v_isSharedCheck_3261_ == 0)
{
v___x_3255_ = v_x_3251_;
v_isShared_3256_ = v_isSharedCheck_3261_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_a_3253_);
lean_dec(v_x_3251_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3261_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3258_; 
if (v_isShared_3256_ == 0)
{
v___x_3258_ = v___x_3255_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v_a_3253_);
v___x_3258_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
lean_object* v___x_3259_; 
v___x_3259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3259_, 0, v___x_3258_);
return v___x_3259_;
}
}
}
else
{
lean_object* v___x_3262_; lean_object* v___x_3263_; 
lean_dec_ref_known(v_x_3251_, 1);
v___x_3262_ = lean_box(0);
v___x_3263_ = lean_apply_2(v_y_3250_, v___x_3262_, lean_box(0));
return v___x_3263_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__6___boxed(lean_object* v_y_3264_, lean_object* v_x_3265_, lean_object* v___y_3266_){
_start:
{
lean_object* v_res_3267_; 
v_res_3267_ = l_Std_Async_EAsync_instMonad___redArg___lam__6(v_y_3264_, v_x_3265_);
return v_res_3267_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__7(lean_object* v_00_u03b1_3268_, lean_object* v_00_u03b2_3269_, lean_object* v_x_3270_, lean_object* v_y_3271_){
_start:
{
lean_object* v___f_3273_; lean_object* v___x_3274_; uint8_t v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v___f_3273_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3273_, 0, v_y_3271_);
v___x_3274_ = lean_unsigned_to_nat(0u);
v___x_3275_ = 0;
v___x_3276_ = lean_apply_1(v_x_3270_, lean_box(0));
v___x_3277_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3274_, v___x_3275_, v___x_3276_, v___f_3273_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__7___boxed(lean_object* v_00_u03b1_3278_, lean_object* v_00_u03b2_3279_, lean_object* v_x_3280_, lean_object* v_y_3281_, lean_object* v___y_3282_){
_start:
{
lean_object* v_res_3283_; 
v_res_3283_ = l_Std_Async_EAsync_instMonad___redArg___lam__7(v_00_u03b1_3278_, v_00_u03b2_3279_, v_x_3280_, v_y_3281_);
return v_res_3283_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonad___redArg___closed__4(void){
_start:
{
lean_object* v___f_3289_; lean_object* v___f_3290_; lean_object* v___f_3291_; lean_object* v___f_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; 
v___f_3289_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__3));
v___f_3290_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__2));
v___f_3291_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__1));
v___f_3292_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__0));
v___x_3293_ = lean_obj_once(&l_Std_Async_EAsync_instFunctor___closed__0, &l_Std_Async_EAsync_instFunctor___closed__0_once, _init_l_Std_Async_EAsync_instFunctor___closed__0);
v___x_3294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3294_, 0, v___x_3293_);
lean_ctor_set(v___x_3294_, 1, v___f_3292_);
lean_ctor_set(v___x_3294_, 2, v___f_3291_);
lean_ctor_set(v___x_3294_, 3, v___f_3290_);
lean_ctor_set(v___x_3294_, 4, v___f_3289_);
return v___x_3294_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonad___redArg___closed__6(void){
_start:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; 
v___x_3296_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__5));
v___x_3297_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___redArg___closed__4, &l_Std_Async_EAsync_instMonad___redArg___closed__4_once, _init_l_Std_Async_EAsync_instMonad___redArg___closed__4);
v___x_3298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3298_, 0, v___x_3297_);
lean_ctor_set(v___x_3298_, 1, v___x_3296_);
return v___x_3298_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg(){
_start:
{
lean_object* v___x_3300_; 
v___x_3300_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___redArg___closed__6, &l_Std_Async_EAsync_instMonad___redArg___closed__6_once, _init_l_Std_Async_EAsync_instMonad___redArg___closed__6);
return v___x_3300_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___boxed(lean_object* v___dummy_3301_){
_start:
{
lean_object* v_res_3302_; 
v_res_3302_ = l_Std_Async_EAsync_instMonad___redArg();
return v_res_3302_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonad___closed__0(void){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad(lean_object* v_00_u03b5_3304_){
_start:
{
lean_object* v___x_3305_; 
v___x_3305_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO___redArg(){
_start:
{
lean_object* v___x_3308_; 
v___x_3308_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO___redArg___closed__0));
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO___redArg___boxed(lean_object* v___dummy_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Std_Async_EAsync_instMonadLiftEIO___redArg();
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO(lean_object* v_00_u03b5_3311_){
_start:
{
lean_object* v___x_3312_; 
v___x_3312_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO___redArg___closed__0));
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___lam__1(lean_object* v_00_u03b1_3313_, lean_object* v_x_3314_, lean_object* v_f_3315_){
_start:
{
lean_object* v___f_3317_; lean_object* v___x_3318_; uint8_t v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; 
v___f_3317_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3317_, 0, v_f_3315_);
v___x_3318_ = lean_unsigned_to_nat(0u);
v___x_3319_ = 0;
v___x_3320_ = lean_apply_1(v_x_3314_, lean_box(0));
v___x_3321_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3318_, v___x_3319_, v___x_3320_, v___f_3317_);
return v___x_3321_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___lam__1___boxed(lean_object* v_00_u03b1_3322_, lean_object* v_x_3323_, lean_object* v_f_3324_, lean_object* v___y_3325_){
_start:
{
lean_object* v_res_3326_; 
v_res_3326_ = l_Std_Async_EAsync_instMonadExcept___redArg___lam__1(v_00_u03b1_3322_, v_x_3323_, v_f_3324_);
return v_res_3326_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg(){
_start:
{
lean_object* v___x_3333_; 
v___x_3333_ = ((lean_object*)(l_Std_Async_EAsync_instMonadExcept___redArg___closed__2));
return v___x_3333_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___boxed(lean_object* v___dummy_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_Std_Async_EAsync_instMonadExcept___redArg();
return v_res_3335_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadExcept___closed__0(void){
_start:
{
lean_object* v___x_3336_; 
v___x_3336_ = l_Std_Async_EAsync_instMonadExcept___redArg();
return v___x_3336_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept(lean_object* v_00_u03b5_3337_){
_start:
{
lean_object* v___x_3338_; 
v___x_3338_ = lean_obj_once(&l_Std_Async_EAsync_instMonadExcept___closed__0, &l_Std_Async_EAsync_instMonadExcept___closed__0_once, _init_l_Std_Async_EAsync_instMonadExcept___closed__0);
return v___x_3338_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf___redArg(){
_start:
{
lean_object* v___x_3343_; 
v___x_3343_ = ((lean_object*)(l_Std_Async_EAsync_instMonadExceptOf___redArg___closed__0));
return v___x_3343_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf___redArg___boxed(lean_object* v___dummy_3344_){
_start:
{
lean_object* v_res_3345_; 
v_res_3345_ = l_Std_Async_EAsync_instMonadExceptOf___redArg();
return v_res_3345_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadExceptOf___closed__0(void){
_start:
{
lean_object* v___x_3346_; 
v___x_3346_ = l_Std_Async_EAsync_instMonadExceptOf___redArg();
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf(lean_object* v_00_u03b5_3347_){
_start:
{
lean_object* v___x_3348_; 
v___x_3348_ = lean_obj_once(&l_Std_Async_EAsync_instMonadExceptOf___closed__0, &l_Std_Async_EAsync_instMonadExceptOf___closed__0_once, _init_l_Std_Async_EAsync_instMonadExceptOf___closed__0);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0(lean_object* v_00_u03b1_3349_, lean_object* v_00_u03b2_3350_, lean_object* v_x_3351_, lean_object* v_f_3352_){
_start:
{
lean_object* v___x_3354_; uint8_t v___x_3355_; lean_object* v___x_3356_; 
v___x_3354_ = lean_unsigned_to_nat(0u);
v___x_3355_ = 0;
v___x_3356_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v_x_3351_, v_f_3352_, v___x_3354_, v___x_3355_);
return v___x_3356_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed(lean_object* v_00_u03b1_3357_, lean_object* v_00_u03b2_3358_, lean_object* v_x_3359_, lean_object* v_f_3360_, lean_object* v___y_3361_){
_start:
{
lean_object* v_res_3362_; 
v_res_3362_ = l_Std_Async_EAsync_instMonadFinally___redArg___lam__0(v_00_u03b1_3357_, v_00_u03b2_3358_, v_x_3359_, v_f_3360_);
return v_res_3362_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg(){
_start:
{
lean_object* v___f_3365_; 
v___f_3365_ = ((lean_object*)(l_Std_Async_EAsync_instMonadFinally___redArg___closed__0));
return v___f_3365_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___boxed(lean_object* v___dummy_3366_){
_start:
{
lean_object* v_res_3367_; 
v_res_3367_ = l_Std_Async_EAsync_instMonadFinally___redArg();
return v_res_3367_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally(lean_object* v_00_u03b5_3368_){
_start:
{
lean_object* v___f_3369_; 
v___f_3369_ = ((lean_object*)(l_Std_Async_EAsync_instMonadFinally___redArg___closed__0));
return v___f_3369_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instOrElse___redArg___closed__0(void){
_start:
{
lean_object* v___x_3370_; lean_object* v___x_3371_; 
v___x_3370_ = lean_obj_once(&l_Std_Async_EAsync_instMonadExcept___closed__0, &l_Std_Async_EAsync_instMonadExcept___closed__0_once, _init_l_Std_Async_EAsync_instMonadExcept___closed__0);
v___x_3371_ = lean_alloc_closure((void*)(l_MonadExcept_orElse), 6, 4);
lean_closure_set(v___x_3371_, 0, lean_box(0));
lean_closure_set(v___x_3371_, 1, lean_box(0));
lean_closure_set(v___x_3371_, 2, v___x_3370_);
lean_closure_set(v___x_3371_, 3, lean_box(0));
return v___x_3371_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse___redArg(){
_start:
{
lean_object* v___x_3373_; 
v___x_3373_ = lean_obj_once(&l_Std_Async_EAsync_instOrElse___redArg___closed__0, &l_Std_Async_EAsync_instOrElse___redArg___closed__0_once, _init_l_Std_Async_EAsync_instOrElse___redArg___closed__0);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse___redArg___boxed(lean_object* v___dummy_3374_){
_start:
{
lean_object* v_res_3375_; 
v_res_3375_ = l_Std_Async_EAsync_instOrElse___redArg();
return v_res_3375_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instOrElse___closed__0(void){
_start:
{
lean_object* v___x_3376_; 
v___x_3376_ = l_Std_Async_EAsync_instOrElse___redArg();
return v___x_3376_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse(lean_object* v_00_u03b5_3377_, lean_object* v_00_u03b1_3378_){
_start:
{
lean_object* v___x_3379_; 
v___x_3379_ = lean_obj_once(&l_Std_Async_EAsync_instOrElse___closed__0, &l_Std_Async_EAsync_instOrElse___closed__0_once, _init_l_Std_Async_EAsync_instOrElse___closed__0);
return v___x_3379_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instInhabited___redArg(lean_object* v_inst_3380_){
_start:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; 
v___x_3381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3381_, 0, v_inst_3380_);
v___x_3382_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_pure___boxed), 3, 2);
lean_closure_set(v___x_3382_, 0, lean_box(0));
lean_closure_set(v___x_3382_, 1, v___x_3381_);
v___x_3383_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_mk___boxed), 3, 2);
lean_closure_set(v___x_3383_, 0, lean_box(0));
lean_closure_set(v___x_3383_, 1, v___x_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instInhabited(lean_object* v_00_u03b5_3384_, lean_object* v_00_u03b1_3385_, lean_object* v_inst_3386_){
_start:
{
lean_object* v___x_3387_; 
v___x_3387_ = l_Std_Async_EAsync_instInhabited___redArg(v_inst_3386_);
return v___x_3387_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0(lean_object* v_00_u03b1_3388_, lean_object* v_t_3389_){
_start:
{
lean_object* v___x_3391_; 
v___x_3391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3391_, 0, v_t_3389_);
return v___x_3391_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0___boxed(lean_object* v_00_u03b1_3392_, lean_object* v_t_3393_, lean_object* v___y_3394_){
_start:
{
lean_object* v_res_3395_; 
v_res_3395_ = l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0(v_00_u03b1_3392_, v_t_3393_);
return v_res_3395_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg(){
_start:
{
lean_object* v___f_3398_; 
v___f_3398_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitETask___redArg___closed__0));
return v___f_3398_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___boxed(lean_object* v___dummy_3399_){
_start:
{
lean_object* v_res_3400_; 
v_res_3400_ = l_Std_Async_EAsync_instMonadAwaitETask___redArg();
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask(lean_object* v_00_u03b5_3401_){
_start:
{
lean_object* v___f_3402_; 
v___f_3402_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitETask___redArg___closed__0));
return v___f_3402_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1(lean_object* v___f_3403_, lean_object* v_00_u03b1_3404_, lean_object* v_t_3405_){
_start:
{
lean_object* v___x_3407_; uint8_t v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; 
v___x_3407_ = lean_unsigned_to_nat(0u);
v___x_3408_ = 1;
v___x_3409_ = lean_task_map(v___f_3403_, v_t_3405_, v___x_3407_, v___x_3408_);
v___x_3410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3409_);
return v___x_3410_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1___boxed(lean_object* v___f_3411_, lean_object* v_00_u03b1_3412_, lean_object* v_t_3413_, lean_object* v___y_3414_){
_start:
{
lean_object* v_res_3415_; 
v_res_3415_ = l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1(v___f_3411_, v_00_u03b1_3412_, v_t_3413_);
return v_res_3415_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg(){
_start:
{
lean_object* v___f_3419_; 
v___f_3419_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitTask___redArg___closed__0));
return v___f_3419_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___boxed(lean_object* v___dummy_3420_){
_start:
{
lean_object* v_res_3421_; 
v_res_3421_ = l_Std_Async_EAsync_instMonadAwaitTask___redArg();
return v_res_3421_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadAwaitTask___closed__0(void){
_start:
{
lean_object* v___x_3422_; 
v___x_3422_ = l_Std_Async_EAsync_instMonadAwaitTask___redArg();
return v___x_3422_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask(lean_object* v_00_u03b5_3423_){
_start:
{
lean_object* v___x_3424_; 
v___x_3424_ = lean_obj_once(&l_Std_Async_EAsync_instMonadAwaitTask___closed__0, &l_Std_Async_EAsync_instMonadAwaitTask___closed__0_once, _init_l_Std_Async_EAsync_instMonadAwaitTask___closed__0);
return v___x_3424_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0(lean_object* v_00_u03b1_3425_, lean_object* v_t_3426_){
_start:
{
lean_object* v___x_3428_; 
v___x_3428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3428_, 0, v_t_3426_);
return v___x_3428_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0___boxed(lean_object* v_00_u03b1_3429_, lean_object* v_t_3430_, lean_object* v___y_3431_){
_start:
{
lean_object* v_res_3432_; 
v_res_3432_ = l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0(v_00_u03b1_3429_, v_t_3430_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1(lean_object* v___f_3435_, lean_object* v_00_u03b1_3436_, lean_object* v_t_3437_){
_start:
{
lean_object* v___x_3439_; lean_object* v___x_3440_; uint8_t v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; 
v___x_3439_ = l_IO_Promise_result_x21___redArg(v_t_3437_);
v___x_3440_ = lean_unsigned_to_nat(0u);
v___x_3441_ = 1;
v___x_3442_ = lean_task_map(v___f_3435_, v___x_3439_, v___x_3440_, v___x_3441_);
v___x_3443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3443_, 0, v___x_3442_);
return v___x_3443_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1___boxed(lean_object* v___f_3444_, lean_object* v_00_u03b1_3445_, lean_object* v_t_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v_res_3448_; 
v_res_3448_ = l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1(v___f_3444_, v_00_u03b1_3445_, v_t_3446_);
lean_dec(v_t_3446_);
return v_res_3448_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg(){
_start:
{
lean_object* v___f_3452_; 
v___f_3452_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitPromise___redArg___closed__0));
return v___f_3452_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___boxed(lean_object* v___dummy_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Std_Async_EAsync_instMonadAwaitPromise___redArg();
return v_res_3454_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadAwaitPromise___closed__0(void){
_start:
{
lean_object* v___x_3455_; 
v___x_3455_ = l_Std_Async_EAsync_instMonadAwaitPromise___redArg();
return v___x_3455_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise(lean_object* v_00_u03b5_3456_){
_start:
{
lean_object* v___x_3457_; 
v___x_3457_ = lean_obj_once(&l_Std_Async_EAsync_instMonadAwaitPromise___closed__0, &l_Std_Async_EAsync_instMonadAwaitPromise___closed__0_once, _init_l_Std_Async_EAsync_instMonadAwaitPromise___closed__0);
return v___x_3457_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1(lean_object* v___f_3458_, lean_object* v_00_u03b1_3459_, lean_object* v_t_3460_, lean_object* v_prio_3461_){
_start:
{
lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; uint8_t v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; 
v___x_3463_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3463_, 0, lean_box(0));
lean_closure_set(v___x_3463_, 1, v_t_3460_);
v___x_3464_ = lean_io_as_task(v___x_3463_, v_prio_3461_);
v___x_3465_ = lean_unsigned_to_nat(0u);
v___x_3466_ = 1;
v___x_3467_ = lean_task_bind(v___x_3464_, v___f_3458_, v___x_3465_, v___x_3466_);
v___x_3468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3467_);
v___x_3469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3469_, 0, v___x_3468_);
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1___boxed(lean_object* v___f_3470_, lean_object* v_00_u03b1_3471_, lean_object* v_t_3472_, lean_object* v_prio_3473_, lean_object* v___y_3474_){
_start:
{
lean_object* v_res_3475_; 
v_res_3475_ = l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1(v___f_3470_, v_00_u03b1_3471_, v_t_3472_, v_prio_3473_);
return v_res_3475_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg(){
_start:
{
lean_object* v___f_3479_; 
v___f_3479_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncETask___redArg___closed__0));
return v___f_3479_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___boxed(lean_object* v___dummy_3480_){
_start:
{
lean_object* v_res_3481_; 
v_res_3481_ = l_Std_Async_EAsync_instMonadAsyncETask___redArg();
return v_res_3481_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadAsyncETask___closed__0(void){
_start:
{
lean_object* v___x_3482_; 
v___x_3482_ = l_Std_Async_EAsync_instMonadAsyncETask___redArg();
return v___x_3482_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask(lean_object* v_00_u03b5_3483_){
_start:
{
lean_object* v___x_3484_; 
v___x_3484_ = lean_obj_once(&l_Std_Async_EAsync_instMonadAsyncETask___closed__0, &l_Std_Async_EAsync_instMonadAsyncETask___closed__0_once, _init_l_Std_Async_EAsync_instMonadAsyncETask___closed__0);
return v___x_3484_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__0(lean_object* v_x_3485_){
_start:
{
if (lean_ptr_tag(v_x_3485_) == 0)
{
lean_object* v_a_3486_; lean_object* v___x_3487_; 
v_a_3486_ = lean_ctor_get(v_x_3485_, 0);
lean_inc(v_a_3486_);
lean_dec_ref_known(v_x_3485_, 1);
v___x_3487_ = lean_task_pure(v_a_3486_);
return v___x_3487_;
}
else
{
lean_object* v_a_3488_; 
v_a_3488_ = lean_ctor_get(v_x_3485_, 0);
lean_inc_ref(v_a_3488_);
lean_dec_ref_known(v_x_3485_, 1);
return v_a_3488_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1(lean_object* v___f_3489_, lean_object* v_00_u03b1_3490_, lean_object* v_t_3491_, lean_object* v_prio_3492_){
_start:
{
lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; uint8_t v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
v___x_3494_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3494_, 0, lean_box(0));
lean_closure_set(v___x_3494_, 1, v_t_3491_);
v___x_3495_ = lean_io_as_task(v___x_3494_, v_prio_3492_);
v___x_3496_ = lean_unsigned_to_nat(0u);
v___x_3497_ = 1;
v___x_3498_ = lean_task_bind(v___x_3495_, v___f_3489_, v___x_3496_, v___x_3497_);
v___x_3499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3499_, 0, v___x_3498_);
v___x_3500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3500_, 0, v___x_3499_);
return v___x_3500_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1___boxed(lean_object* v___f_3501_, lean_object* v_00_u03b1_3502_, lean_object* v_t_3503_, lean_object* v_prio_3504_, lean_object* v___y_3505_){
_start:
{
lean_object* v_res_3506_; 
v_res_3506_ = l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1(v___f_3501_, v_00_u03b1_3502_, v_t_3503_, v_prio_3504_);
return v_res_3506_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0(lean_object* v_00_u03b1_3511_, lean_object* v_x_3512_){
_start:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; 
v___x_3514_ = lean_apply_1(v_x_3512_, lean_box(0));
v___x_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3515_, 0, v___x_3514_);
v___x_3516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3516_, 0, v___x_3515_);
return v___x_3516_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0___boxed(lean_object* v_00_u03b1_3517_, lean_object* v_x_3518_, lean_object* v___y_3519_){
_start:
{
lean_object* v_res_3520_; 
v_res_3520_ = l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0(v_00_u03b1_3517_, v_x_3518_);
return v_res_3520_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg(){
_start:
{
lean_object* v___f_3523_; 
v___f_3523_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___closed__0));
return v___f_3523_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___boxed(lean_object* v___dummy_3524_){
_start:
{
lean_object* v_res_3525_; 
v_res_3525_ = l_Std_Async_EAsync_instMonadLiftBaseIO___redArg();
return v_res_3525_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO(lean_object* v_00_u03b5_3526_){
_start:
{
lean_object* v___f_3527_; 
v___f_3527_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___closed__0));
return v___f_3527_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0(lean_object* v_00_u03b1_3528_, lean_object* v_x_3529_){
_start:
{
lean_object* v_val_3532_; lean_object* v___x_3534_; 
v___x_3534_ = lean_apply_1(v_x_3529_, lean_box(0));
if (lean_ptr_tag(v___x_3534_) == 0)
{
lean_object* v_a_3535_; lean_object* v___x_3537_; uint8_t v_isShared_3538_; uint8_t v_isSharedCheck_3542_; 
v_a_3535_ = lean_ctor_get(v___x_3534_, 0);
v_isSharedCheck_3542_ = !lean_is_exclusive(v___x_3534_);
if (v_isSharedCheck_3542_ == 0)
{
v___x_3537_ = v___x_3534_;
v_isShared_3538_ = v_isSharedCheck_3542_;
goto v_resetjp_3536_;
}
else
{
lean_inc(v_a_3535_);
lean_dec(v___x_3534_);
v___x_3537_ = lean_box(0);
v_isShared_3538_ = v_isSharedCheck_3542_;
goto v_resetjp_3536_;
}
v_resetjp_3536_:
{
lean_object* v___x_3540_; 
if (v_isShared_3538_ == 0)
{
lean_ctor_set_tag(v___x_3537_, 1);
v___x_3540_ = v___x_3537_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3541_; 
v_reuseFailAlloc_3541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3541_, 0, v_a_3535_);
v___x_3540_ = v_reuseFailAlloc_3541_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
v_val_3532_ = v___x_3540_;
goto v___jp_3531_;
}
}
}
else
{
lean_object* v_a_3543_; lean_object* v___x_3545_; uint8_t v_isShared_3546_; uint8_t v_isSharedCheck_3550_; 
v_a_3543_ = lean_ctor_get(v___x_3534_, 0);
v_isSharedCheck_3550_ = !lean_is_exclusive(v___x_3534_);
if (v_isSharedCheck_3550_ == 0)
{
v___x_3545_ = v___x_3534_;
v_isShared_3546_ = v_isSharedCheck_3550_;
goto v_resetjp_3544_;
}
else
{
lean_inc(v_a_3543_);
lean_dec(v___x_3534_);
v___x_3545_ = lean_box(0);
v_isShared_3546_ = v_isSharedCheck_3550_;
goto v_resetjp_3544_;
}
v_resetjp_3544_:
{
lean_object* v___x_3548_; 
if (v_isShared_3546_ == 0)
{
lean_ctor_set_tag(v___x_3545_, 0);
v___x_3548_ = v___x_3545_;
goto v_reusejp_3547_;
}
else
{
lean_object* v_reuseFailAlloc_3549_; 
v_reuseFailAlloc_3549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3549_, 0, v_a_3543_);
v___x_3548_ = v_reuseFailAlloc_3549_;
goto v_reusejp_3547_;
}
v_reusejp_3547_:
{
v_val_3532_ = v___x_3548_;
goto v___jp_3531_;
}
}
}
v___jp_3531_:
{
lean_object* v___x_3533_; 
v___x_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3533_, 0, v_val_3532_);
return v___x_3533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0___boxed(lean_object* v_00_u03b1_3551_, lean_object* v_x_3552_, lean_object* v___y_3553_){
_start:
{
lean_object* v_res_3554_; 
v_res_3554_ = l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0(v_00_u03b1_3551_, v_x_3552_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg(){
_start:
{
lean_object* v___f_3557_; 
v___f_3557_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___closed__0));
return v___f_3557_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___boxed(lean_object* v___dummy_3558_){
_start:
{
lean_object* v_res_3559_; 
v_res_3559_ = l_Std_Async_EAsync_instMonadLiftEIO__1___redArg();
return v_res_3559_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1(lean_object* v_00_u03b5_3560_){
_start:
{
lean_object* v___f_3561_; 
v___f_3561_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___closed__0));
return v___f_3561_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1(lean_object* v___f_3562_, lean_object* v_00_u03b1_3563_, lean_object* v_x_3564_){
_start:
{
lean_object* v___x_3566_; uint8_t v___x_3567_; lean_object* v___x_3568_; 
v___x_3566_ = lean_unsigned_to_nat(0u);
v___x_3567_ = 1;
v___x_3568_ = lean_apply_1(v_x_3564_, lean_box(0));
if (lean_ptr_tag(v___x_3568_) == 0)
{
lean_object* v_a_3569_; lean_object* v___x_3571_; uint8_t v_isShared_3572_; uint8_t v_isSharedCheck_3577_; 
lean_dec_ref(v___f_3562_);
v_a_3569_ = lean_ctor_get(v___x_3568_, 0);
v_isSharedCheck_3577_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3577_ == 0)
{
v___x_3571_ = v___x_3568_;
v_isShared_3572_ = v_isSharedCheck_3577_;
goto v_resetjp_3570_;
}
else
{
lean_inc(v_a_3569_);
lean_dec(v___x_3568_);
v___x_3571_ = lean_box(0);
v_isShared_3572_ = v_isSharedCheck_3577_;
goto v_resetjp_3570_;
}
v_resetjp_3570_:
{
lean_object* v___x_3573_; lean_object* v___x_3575_; 
v___x_3573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3573_, 0, v_a_3569_);
if (v_isShared_3572_ == 0)
{
lean_ctor_set(v___x_3571_, 0, v___x_3573_);
v___x_3575_ = v___x_3571_;
goto v_reusejp_3574_;
}
else
{
lean_object* v_reuseFailAlloc_3576_; 
v_reuseFailAlloc_3576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3576_, 0, v___x_3573_);
v___x_3575_ = v_reuseFailAlloc_3576_;
goto v_reusejp_3574_;
}
v_reusejp_3574_:
{
return v___x_3575_;
}
}
}
else
{
lean_object* v_a_3578_; lean_object* v___x_3580_; uint8_t v_isShared_3581_; uint8_t v_isSharedCheck_3586_; 
v_a_3578_ = lean_ctor_get(v___x_3568_, 0);
v_isSharedCheck_3586_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3586_ == 0)
{
v___x_3580_ = v___x_3568_;
v_isShared_3581_ = v_isSharedCheck_3586_;
goto v_resetjp_3579_;
}
else
{
lean_inc(v_a_3578_);
lean_dec(v___x_3568_);
v___x_3580_ = lean_box(0);
v_isShared_3581_ = v_isSharedCheck_3586_;
goto v_resetjp_3579_;
}
v_resetjp_3579_:
{
lean_object* v___x_3582_; lean_object* v___x_3584_; 
v___x_3582_ = lean_task_map(v___f_3562_, v_a_3578_, v___x_3566_, v___x_3567_);
if (v_isShared_3581_ == 0)
{
lean_ctor_set(v___x_3580_, 0, v___x_3582_);
v___x_3584_ = v___x_3580_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v___x_3582_);
v___x_3584_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
return v___x_3584_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1___boxed(lean_object* v___f_3587_, lean_object* v_00_u03b1_3588_, lean_object* v_x_3589_, lean_object* v___y_3590_){
_start:
{
lean_object* v_res_3591_; 
v_res_3591_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1(v___f_3587_, v_00_u03b1_3588_, v_x_3589_);
return v_res_3591_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg(){
_start:
{
lean_object* v___f_3595_; 
v___f_3595_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___closed__0));
return v___f_3595_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___boxed(lean_object* v___dummy_3596_){
_start:
{
lean_object* v_res_3597_; 
v_res_3597_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v_res_3597_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0(void){
_start:
{
lean_object* v___x_3598_; 
v___x_3598_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_3598_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync(lean_object* v_00_u03b5_3599_){
_start:
{
lean_object* v___x_3600_; 
v___x_3600_ = lean_obj_once(&l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0, &l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0_once, _init_l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0);
return v___x_3600_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___redArg___boxed(lean_object* v_next_3601_, lean_object* v_f_3602_, lean_object* v_prio_3603_, lean_object* v_promise_3604_, lean_object* v_c_3605_, lean_object* v_r_3606_, lean_object* v_a_3607_){
_start:
{
lean_object* v_res_3608_; 
v_res_3608_ = l_Std_Async_EAsync_forInCursorAsync___redArg(v_next_3601_, v_f_3602_, v_prio_3603_, v_promise_3604_, v_c_3605_, v_r_3606_);
return v_res_3608_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___redArg(lean_object* v_next_3609_, lean_object* v_f_3610_, lean_object* v_prio_3611_, lean_object* v_promise_3612_, lean_object* v_c_3613_, lean_object* v_r_3614_){
_start:
{
if (lean_ptr_tag(v_r_3614_) == 0)
{
lean_object* v_a_3616_; lean_object* v___x_3618_; uint8_t v_isShared_3619_; uint8_t v_isSharedCheck_3624_; 
lean_dec(v_c_3613_);
lean_dec(v_prio_3611_);
lean_dec_ref(v_f_3610_);
lean_dec_ref(v_next_3609_);
v_a_3616_ = lean_ctor_get(v_r_3614_, 0);
v_isSharedCheck_3624_ = !lean_is_exclusive(v_r_3614_);
if (v_isSharedCheck_3624_ == 0)
{
v___x_3618_ = v_r_3614_;
v_isShared_3619_ = v_isSharedCheck_3624_;
goto v_resetjp_3617_;
}
else
{
lean_inc(v_a_3616_);
lean_dec(v_r_3614_);
v___x_3618_ = lean_box(0);
v_isShared_3619_ = v_isSharedCheck_3624_;
goto v_resetjp_3617_;
}
v_resetjp_3617_:
{
lean_object* v___x_3621_; 
if (v_isShared_3619_ == 0)
{
v___x_3621_ = v___x_3618_;
goto v_reusejp_3620_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_a_3616_);
v___x_3621_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3620_;
}
v_reusejp_3620_:
{
lean_object* v___x_3622_; 
v___x_3622_ = lean_io_promise_resolve(v___x_3621_, v_promise_3612_);
lean_dec(v_promise_3612_);
return v___x_3622_;
}
}
}
else
{
lean_object* v_a_3625_; lean_object* v___x_3627_; uint8_t v_isShared_3628_; uint8_t v_isSharedCheck_3653_; 
v_a_3625_ = lean_ctor_get(v_r_3614_, 0);
v_isSharedCheck_3653_ = !lean_is_exclusive(v_r_3614_);
if (v_isSharedCheck_3653_ == 0)
{
v___x_3627_ = v_r_3614_;
v_isShared_3628_ = v_isSharedCheck_3653_;
goto v_resetjp_3626_;
}
else
{
lean_inc(v_a_3625_);
lean_dec(v_r_3614_);
v___x_3627_ = lean_box(0);
v_isShared_3628_ = v_isSharedCheck_3653_;
goto v_resetjp_3626_;
}
v_resetjp_3626_:
{
if (lean_obj_tag(v_a_3625_) == 0)
{
lean_object* v_a_3629_; lean_object* v___x_3631_; 
lean_dec(v_c_3613_);
lean_dec(v_prio_3611_);
lean_dec_ref(v_f_3610_);
lean_dec_ref(v_next_3609_);
v_a_3629_ = lean_ctor_get(v_a_3625_, 0);
lean_inc(v_a_3629_);
lean_dec_ref_known(v_a_3625_, 1);
if (v_isShared_3628_ == 0)
{
lean_ctor_set(v___x_3627_, 0, v_a_3629_);
v___x_3631_ = v___x_3627_;
goto v_reusejp_3630_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v_a_3629_);
v___x_3631_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3630_;
}
v_reusejp_3630_:
{
lean_object* v___x_3632_; 
v___x_3632_ = lean_io_promise_resolve(v___x_3631_, v_promise_3612_);
lean_dec(v_promise_3612_);
return v___x_3632_;
}
}
else
{
lean_object* v_a_3634_; lean_object* v___x_3635_; 
v_a_3634_ = lean_ctor_get(v_a_3625_, 0);
lean_inc(v_a_3634_);
lean_dec_ref_known(v_a_3625_, 1);
lean_inc_ref(v_next_3609_);
v___x_3635_ = lean_apply_1(v_next_3609_, v_c_3613_);
if (!lean_is_scalar(v___x_3635_))
{
lean_object* v_val_3640_; lean_object* v_fst_3641_; lean_object* v_snd_3642_; lean_object* v___x_3643_; 
lean_del_object(v___x_3627_);
v_val_3640_ = lean_ctor_get(v___x_3635_, 0);
lean_inc(v_val_3640_);
lean_dec_ref_known(v___x_3635_, 1);
v_fst_3641_ = lean_ctor_get(v_val_3640_, 0);
lean_inc(v_fst_3641_);
v_snd_3642_ = lean_ctor_get(v_val_3640_, 1);
lean_inc(v_snd_3642_);
lean_dec(v_val_3640_);
lean_inc_ref(v_f_3610_);
v___x_3643_ = lean_apply_3(v_f_3610_, v_fst_3641_, v_a_3634_, lean_box(0));
if (lean_ptr_tag(v___x_3643_) == 0)
{
lean_object* v_a_3644_; 
v_a_3644_ = lean_ctor_get(v___x_3643_, 0);
lean_inc(v_a_3644_);
lean_dec_ref_known(v___x_3643_, 1);
v_c_3613_ = v_snd_3642_;
v_r_3614_ = v_a_3644_;
goto _start;
}
else
{
lean_object* v_a_3646_; uint8_t v___x_3647_; 
v_a_3646_ = lean_ctor_get(v___x_3643_, 0);
lean_inc_ref(v_a_3646_);
lean_dec_ref_known(v___x_3643_, 1);
v___x_3647_ = lean_io_get_task_state(v_a_3646_);
if (v___x_3647_ == 2)
{
lean_object* v___x_3648_; 
v___x_3648_ = lean_task_get_own(v_a_3646_);
v_c_3613_ = v_snd_3642_;
v_r_3614_ = v___x_3648_;
goto _start;
}
else
{
uint8_t v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; 
v___x_3650_ = 0;
lean_inc(v_prio_3611_);
v___x_3651_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___redArg___boxed), 7, 5);
lean_closure_set(v___x_3651_, 0, v_next_3609_);
lean_closure_set(v___x_3651_, 1, v_f_3610_);
lean_closure_set(v___x_3651_, 2, v_prio_3611_);
lean_closure_set(v___x_3651_, 3, v_promise_3612_);
lean_closure_set(v___x_3651_, 4, v_snd_3642_);
v___x_3652_ = l_BaseIO_chainTask___redArg(v_a_3646_, v___x_3651_, v_prio_3611_, v___x_3650_);
return v___x_3652_;
}
}
}
else
{
lean_object* v___x_3637_; 
lean_dec(v_prio_3611_);
lean_dec_ref(v_f_3610_);
lean_dec_ref(v_next_3609_);
if (v_isShared_3628_ == 0)
{
lean_ctor_set(v___x_3627_, 0, v_a_3634_);
v___x_3637_ = v___x_3627_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v_a_3634_);
v___x_3637_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
lean_object* v___x_3638_; 
v___x_3638_ = lean_io_promise_resolve(v___x_3637_, v_promise_3612_);
lean_dec(v_promise_3612_);
return v___x_3638_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync(lean_object* v_00_u03b5_3654_, lean_object* v_00_u03c3_3655_, lean_object* v_00_u03b1_3656_, lean_object* v_00_u03b2_3657_, lean_object* v_next_3658_, lean_object* v_f_3659_, lean_object* v_prio_3660_, lean_object* v_promise_3661_, lean_object* v_c_3662_, lean_object* v_r_3663_){
_start:
{
lean_object* v___x_3665_; 
v___x_3665_ = l_Std_Async_EAsync_forInCursorAsync___redArg(v_next_3658_, v_f_3659_, v_prio_3660_, v_promise_3661_, v_c_3662_, v_r_3663_);
return v___x_3665_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___boxed(lean_object* v_00_u03b5_3666_, lean_object* v_00_u03c3_3667_, lean_object* v_00_u03b1_3668_, lean_object* v_00_u03b2_3669_, lean_object* v_next_3670_, lean_object* v_f_3671_, lean_object* v_prio_3672_, lean_object* v_promise_3673_, lean_object* v_c_3674_, lean_object* v_r_3675_, lean_object* v_a_3676_){
_start:
{
lean_object* v_res_3677_; 
v_res_3677_ = l_Std_Async_EAsync_forInCursorAsync(v_00_u03b5_3666_, v_00_u03c3_3667_, v_00_u03b1_3668_, v_00_u03b2_3669_, v_next_3670_, v_f_3671_, v_prio_3672_, v_promise_3673_, v_c_3674_, v_r_3675_);
return v_res_3677_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object* v_next_3678_, lean_object* v_f_3679_, lean_object* v_prio_3680_, lean_object* v_c_3681_, lean_object* v_b_3682_){
_start:
{
lean_object* v_e_3685_; lean_object* v_b_3689_; lean_object* v___x_3692_; 
lean_inc_ref(v_next_3678_);
v___x_3692_ = lean_apply_1(v_next_3678_, v_c_3681_);
if (!lean_is_scalar(v___x_3692_))
{
lean_object* v_val_3695_; lean_object* v_fst_3696_; lean_object* v_snd_3697_; lean_object* v___x_3698_; 
v_val_3695_ = lean_ctor_get(v___x_3692_, 0);
lean_inc(v_val_3695_);
lean_dec_ref_known(v___x_3692_, 1);
v_fst_3696_ = lean_ctor_get(v_val_3695_, 0);
lean_inc(v_fst_3696_);
v_snd_3697_ = lean_ctor_get(v_val_3695_, 1);
lean_inc(v_snd_3697_);
lean_dec(v_val_3695_);
lean_inc_ref(v_f_3679_);
v___x_3698_ = lean_apply_3(v_f_3679_, v_fst_3696_, v_b_3682_, lean_box(0));
if (lean_ptr_tag(v___x_3698_) == 0)
{
lean_object* v_a_3699_; 
v_a_3699_ = lean_ctor_get(v___x_3698_, 0);
lean_inc(v_a_3699_);
lean_dec_ref_known(v___x_3698_, 1);
if (lean_obj_tag(v_a_3699_) == 0)
{
lean_object* v_a_3700_; 
lean_dec(v_snd_3697_);
lean_dec(v_prio_3680_);
lean_dec_ref(v_f_3679_);
lean_dec_ref(v_next_3678_);
v_a_3700_ = lean_ctor_get(v_a_3699_, 0);
lean_inc(v_a_3700_);
lean_dec_ref_known(v_a_3699_, 1);
v_e_3685_ = v_a_3700_;
goto v___jp_3684_;
}
else
{
lean_object* v_a_3701_; 
v_a_3701_ = lean_ctor_get(v_a_3699_, 0);
lean_inc(v_a_3701_);
lean_dec_ref_known(v_a_3699_, 1);
if (lean_obj_tag(v_a_3701_) == 0)
{
lean_object* v_a_3702_; 
lean_dec(v_snd_3697_);
lean_dec(v_prio_3680_);
lean_dec_ref(v_f_3679_);
lean_dec_ref(v_next_3678_);
v_a_3702_ = lean_ctor_get(v_a_3701_, 0);
lean_inc(v_a_3702_);
lean_dec_ref_known(v_a_3701_, 1);
v_b_3689_ = v_a_3702_;
goto v___jp_3688_;
}
else
{
lean_object* v_a_3703_; 
v_a_3703_ = lean_ctor_get(v_a_3701_, 0);
lean_inc(v_a_3703_);
lean_dec_ref_known(v_a_3701_, 1);
v_c_3681_ = v_snd_3697_;
v_b_3682_ = v_a_3703_;
goto _start;
}
}
}
else
{
lean_object* v_a_3705_; lean_object* v___x_3707_; uint8_t v_isShared_3708_; uint8_t v_isSharedCheck_3724_; 
v_a_3705_ = lean_ctor_get(v___x_3698_, 0);
v_isSharedCheck_3724_ = !lean_is_exclusive(v___x_3698_);
if (v_isSharedCheck_3724_ == 0)
{
v___x_3707_ = v___x_3698_;
v_isShared_3708_ = v_isSharedCheck_3724_;
goto v_resetjp_3706_;
}
else
{
lean_inc(v_a_3705_);
lean_dec(v___x_3698_);
v___x_3707_ = lean_box(0);
v_isShared_3708_ = v_isSharedCheck_3724_;
goto v_resetjp_3706_;
}
v_resetjp_3706_:
{
uint8_t v___x_3709_; 
v___x_3709_ = lean_io_get_task_state(v_a_3705_);
if (v___x_3709_ == 2)
{
lean_object* v___x_3710_; 
lean_del_object(v___x_3707_);
v___x_3710_ = lean_task_get_own(v_a_3705_);
if (lean_obj_tag(v___x_3710_) == 0)
{
lean_object* v_a_3711_; 
lean_dec(v_snd_3697_);
lean_dec(v_prio_3680_);
lean_dec_ref(v_f_3679_);
lean_dec_ref(v_next_3678_);
v_a_3711_ = lean_ctor_get(v___x_3710_, 0);
lean_inc(v_a_3711_);
lean_dec_ref_known(v___x_3710_, 1);
v_e_3685_ = v_a_3711_;
goto v___jp_3684_;
}
else
{
lean_object* v_a_3712_; 
v_a_3712_ = lean_ctor_get(v___x_3710_, 0);
lean_inc(v_a_3712_);
lean_dec_ref_known(v___x_3710_, 1);
if (lean_obj_tag(v_a_3712_) == 0)
{
lean_object* v_a_3713_; 
lean_dec(v_snd_3697_);
lean_dec(v_prio_3680_);
lean_dec_ref(v_f_3679_);
lean_dec_ref(v_next_3678_);
v_a_3713_ = lean_ctor_get(v_a_3712_, 0);
lean_inc(v_a_3713_);
lean_dec_ref_known(v_a_3712_, 1);
v_b_3689_ = v_a_3713_;
goto v___jp_3688_;
}
else
{
lean_object* v_a_3714_; 
v_a_3714_ = lean_ctor_get(v_a_3712_, 0);
lean_inc(v_a_3714_);
lean_dec_ref_known(v_a_3712_, 1);
v_c_3681_ = v_snd_3697_;
v_b_3682_ = v_a_3714_;
goto _start;
}
}
}
else
{
uint8_t v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3722_; 
v___x_3716_ = 0;
v___x_3717_ = lean_io_promise_new();
lean_inc(v___x_3717_);
lean_inc(v_prio_3680_);
v___x_3718_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___boxed), 11, 9);
lean_closure_set(v___x_3718_, 0, lean_box(0));
lean_closure_set(v___x_3718_, 1, lean_box(0));
lean_closure_set(v___x_3718_, 2, lean_box(0));
lean_closure_set(v___x_3718_, 3, lean_box(0));
lean_closure_set(v___x_3718_, 4, v_next_3678_);
lean_closure_set(v___x_3718_, 5, v_f_3679_);
lean_closure_set(v___x_3718_, 6, v_prio_3680_);
lean_closure_set(v___x_3718_, 7, v___x_3717_);
lean_closure_set(v___x_3718_, 8, v_snd_3697_);
v___x_3719_ = l_BaseIO_chainTask___redArg(v_a_3705_, v___x_3718_, v_prio_3680_, v___x_3716_);
v___x_3720_ = l_IO_Promise_result_x21___redArg(v___x_3717_);
lean_dec(v___x_3717_);
if (v_isShared_3708_ == 0)
{
lean_ctor_set(v___x_3707_, 0, v___x_3720_);
v___x_3722_ = v___x_3707_;
goto v_reusejp_3721_;
}
else
{
lean_object* v_reuseFailAlloc_3723_; 
v_reuseFailAlloc_3723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3723_, 0, v___x_3720_);
v___x_3722_ = v_reuseFailAlloc_3723_;
goto v_reusejp_3721_;
}
v_reusejp_3721_:
{
return v___x_3722_;
}
}
}
}
}
else
{
lean_object* v___x_3693_; lean_object* v___x_3694_; 
lean_dec(v_prio_3680_);
lean_dec_ref(v_f_3679_);
lean_dec_ref(v_next_3678_);
v___x_3693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3693_, 0, v_b_3682_);
v___x_3694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3694_, 0, v___x_3693_);
return v___x_3694_;
}
v___jp_3684_:
{
lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3686_, 0, v_e_3685_);
v___x_3687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3687_, 0, v___x_3686_);
return v___x_3687_;
}
v___jp_3688_:
{
lean_object* v___x_3690_; lean_object* v___x_3691_; 
v___x_3690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3690_, 0, v_b_3689_);
v___x_3691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3691_, 0, v___x_3690_);
return v___x_3691_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___redArg___boxed(lean_object* v_next_3725_, lean_object* v_f_3726_, lean_object* v_prio_3727_, lean_object* v_c_3728_, lean_object* v_b_3729_, lean_object* v_a_3730_){
_start:
{
lean_object* v_res_3731_; 
v_res_3731_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3725_, v_f_3726_, v_prio_3727_, v_c_3728_, v_b_3729_);
return v_res_3731_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync(lean_object* v_00_u03b5_3732_, lean_object* v_00_u03c3_3733_, lean_object* v_00_u03b1_3734_, lean_object* v_00_u03b2_3735_, lean_object* v_next_3736_, lean_object* v_f_3737_, lean_object* v_prio_3738_, lean_object* v_c_3739_, lean_object* v_b_3740_){
_start:
{
lean_object* v___x_3742_; 
v___x_3742_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3736_, v_f_3737_, v_prio_3738_, v_c_3739_, v_b_3740_);
return v___x_3742_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___boxed(lean_object* v_00_u03b5_3743_, lean_object* v_00_u03c3_3744_, lean_object* v_00_u03b1_3745_, lean_object* v_00_u03b2_3746_, lean_object* v_next_3747_, lean_object* v_f_3748_, lean_object* v_prio_3749_, lean_object* v_c_3750_, lean_object* v_b_3751_, lean_object* v_a_3752_){
_start:
{
lean_object* v_res_3753_; 
v_res_3753_ = l_Std_Async_EAsync_forInCursorSync(v_00_u03b5_3743_, v_00_u03c3_3744_, v_00_u03b1_3745_, v_00_u03b2_3746_, v_next_3747_, v_f_3748_, v_prio_3749_, v_c_3750_, v_b_3751_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___redArg(lean_object* v_c_3754_, lean_object* v_next_3755_, lean_object* v_init_3756_, lean_object* v_f_3757_, lean_object* v_prio_3758_){
_start:
{
lean_object* v___x_3760_; 
v___x_3760_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3755_, v_f_3757_, v_prio_3758_, v_c_3754_, v_init_3756_);
return v___x_3760_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___redArg___boxed(lean_object* v_c_3761_, lean_object* v_next_3762_, lean_object* v_init_3763_, lean_object* v_f_3764_, lean_object* v_prio_3765_, lean_object* v_a_3766_){
_start:
{
lean_object* v_res_3767_; 
v_res_3767_ = l_Std_Async_EAsync_forInCursor___redArg(v_c_3761_, v_next_3762_, v_init_3763_, v_f_3764_, v_prio_3765_);
return v_res_3767_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor(lean_object* v_00_u03b5_3768_, lean_object* v_00_u03c3_3769_, lean_object* v_00_u03b1_3770_, lean_object* v_00_u03b2_3771_, lean_object* v_c_3772_, lean_object* v_next_3773_, lean_object* v_init_3774_, lean_object* v_f_3775_, lean_object* v_prio_3776_){
_start:
{
lean_object* v___x_3778_; 
v___x_3778_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3773_, v_f_3775_, v_prio_3776_, v_c_3772_, v_init_3774_);
return v___x_3778_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___boxed(lean_object* v_00_u03b5_3779_, lean_object* v_00_u03c3_3780_, lean_object* v_00_u03b1_3781_, lean_object* v_00_u03b2_3782_, lean_object* v_c_3783_, lean_object* v_next_3784_, lean_object* v_init_3785_, lean_object* v_f_3786_, lean_object* v_prio_3787_, lean_object* v_a_3788_){
_start:
{
lean_object* v_res_3789_; 
v_res_3789_ = l_Std_Async_EAsync_forInCursor(v_00_u03b5_3779_, v_00_u03c3_3780_, v_00_u03b1_3781_, v_00_u03b2_3782_, v_c_3783_, v_next_3784_, v_init_3785_, v_f_3786_, v_prio_3787_);
return v_res_3789_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg___lam__0(lean_object* v___x_3790_, lean_object* v_x_3791_){
_start:
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
v___x_3792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3792_, 0, v___x_3790_);
lean_ctor_set(v___x_3792_, 1, v___x_3790_);
v___x_3793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3792_);
return v___x_3793_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg(lean_object* v_init_3796_, lean_object* v_f_3797_, lean_object* v_prio_3798_){
_start:
{
lean_object* v___x_3800_; lean_object* v___f_3801_; lean_object* v___x_3802_; 
v___x_3800_ = lean_box(0);
v___f_3801_ = ((lean_object*)(l_Std_Async_EAsync_forIn___redArg___closed__0));
v___x_3802_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3801_, v_f_3797_, v_prio_3798_, v___x_3800_, v_init_3796_);
return v___x_3802_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg___boxed(lean_object* v_init_3803_, lean_object* v_f_3804_, lean_object* v_prio_3805_, lean_object* v_a_3806_){
_start:
{
lean_object* v_res_3807_; 
v_res_3807_ = l_Std_Async_EAsync_forIn___redArg(v_init_3803_, v_f_3804_, v_prio_3805_);
return v_res_3807_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn(lean_object* v_00_u03b5_3808_, lean_object* v_00_u03b2_3809_, lean_object* v_init_3810_, lean_object* v_f_3811_, lean_object* v_prio_3812_){
_start:
{
lean_object* v___x_3814_; lean_object* v___f_3815_; lean_object* v___x_3816_; 
v___x_3814_ = lean_box(0);
v___f_3815_ = ((lean_object*)(l_Std_Async_EAsync_forIn___redArg___closed__0));
v___x_3816_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3815_, v_f_3811_, v_prio_3812_, v___x_3814_, v_init_3810_);
return v___x_3816_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___boxed(lean_object* v_00_u03b5_3817_, lean_object* v_00_u03b2_3818_, lean_object* v_init_3819_, lean_object* v_f_3820_, lean_object* v_prio_3821_, lean_object* v_a_3822_){
_start:
{
lean_object* v_res_3823_; 
v_res_3823_ = l_Std_Async_EAsync_forIn(v_00_u03b5_3817_, v_00_u03b2_3818_, v_init_3819_, v_f_3820_, v_prio_3821_);
return v_res_3823_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1(lean_object* v_00_u03b2_3824_, lean_object* v_x_3825_, lean_object* v_init_3826_, lean_object* v_f_3827_){
_start:
{
lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___f_3831_; lean_object* v___x_3832_; 
v___x_3829_ = lean_unsigned_to_nat(0u);
v___x_3830_ = lean_box(0);
v___f_3831_ = ((lean_object*)(l_Std_Async_EAsync_forIn___redArg___closed__0));
v___x_3832_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3831_, v_f_3827_, v___x_3829_, v___x_3830_, v_init_3826_);
return v___x_3832_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1___boxed(lean_object* v_00_u03b2_3833_, lean_object* v_x_3834_, lean_object* v_init_3835_, lean_object* v_f_3836_, lean_object* v___y_3837_){
_start:
{
lean_object* v_res_3838_; 
v_res_3838_ = l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1(v_00_u03b2_3833_, v_x_3834_, v_init_3835_, v_f_3836_);
return v_res_3838_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg(){
_start:
{
lean_object* v___f_3841_; 
v___f_3841_ = ((lean_object*)(l_Std_Async_EAsync_instForInLoopUnit___redArg___closed__0));
return v___f_3841_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___boxed(lean_object* v___dummy_3842_){
_start:
{
lean_object* v_res_3843_; 
v_res_3843_ = l_Std_Async_EAsync_instForInLoopUnit___redArg();
return v_res_3843_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit(lean_object* v_00_u03b5_3844_){
_start:
{
lean_object* v___f_3845_; 
v___f_3845_ = ((lean_object*)(l_Std_Async_EAsync_instForInLoopUnit___redArg___closed__0));
return v___f_3845_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__0(lean_object* v_x_3846_){
_start:
{
if (!lean_is_scalar(v_x_3846_))
{
lean_object* v_head_3848_; lean_object* v_tail_3849_; lean_object* v___x_3851_; uint8_t v_isShared_3852_; uint8_t v_isSharedCheck_3857_; 
v_head_3848_ = lean_ctor_get(v_x_3846_, 0);
v_tail_3849_ = lean_ctor_get(v_x_3846_, 1);
v_isSharedCheck_3857_ = !lean_is_exclusive(v_x_3846_);
if (v_isSharedCheck_3857_ == 0)
{
v___x_3851_ = v_x_3846_;
v_isShared_3852_ = v_isSharedCheck_3857_;
goto v_resetjp_3850_;
}
else
{
lean_inc(v_tail_3849_);
lean_inc(v_head_3848_);
lean_dec(v_x_3846_);
v___x_3851_ = lean_box(0);
v_isShared_3852_ = v_isSharedCheck_3857_;
goto v_resetjp_3850_;
}
v_resetjp_3850_:
{
lean_object* v___x_3854_; 
if (v_isShared_3852_ == 0)
{
lean_ctor_set_tag(v___x_3851_, 0);
v___x_3854_ = v___x_3851_;
goto v_reusejp_3853_;
}
else
{
lean_object* v_reuseFailAlloc_3856_; 
v_reuseFailAlloc_3856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3856_, 0, v_head_3848_);
lean_ctor_set(v_reuseFailAlloc_3856_, 1, v_tail_3849_);
v___x_3854_ = v_reuseFailAlloc_3856_;
goto v_reusejp_3853_;
}
v_reusejp_3853_:
{
lean_object* v___x_3855_; 
v___x_3855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3855_, 0, v___x_3854_);
return v___x_3855_;
}
}
}
else
{
lean_object* v___x_3847_; 
v___x_3847_ = lean_box(0);
return v___x_3847_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__1(lean_object* v___f_3858_, lean_object* v_00_u03b2_3859_, lean_object* v_xs_3860_, lean_object* v_init_3861_, lean_object* v_f_3862_){
_start:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; 
v___x_3864_ = lean_unsigned_to_nat(0u);
v___x_3865_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3858_, v_f_3862_, v___x_3864_, v_xs_3860_, v_init_3861_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__1___boxed(lean_object* v___f_3866_, lean_object* v_00_u03b2_3867_, lean_object* v_xs_3868_, lean_object* v_init_3869_, lean_object* v_f_3870_, lean_object* v___y_3871_){
_start:
{
lean_object* v_res_3872_; 
v_res_3872_ = l_Std_Async_EAsync_instForInList___redArg___lam__1(v___f_3866_, v_00_u03b2_3867_, v_xs_3868_, v_init_3869_, v_f_3870_);
return v_res_3872_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg(){
_start:
{
lean_object* v___f_3877_; 
v___f_3877_ = ((lean_object*)(l_Std_Async_EAsync_instForInList___redArg___closed__1));
return v___f_3877_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___boxed(lean_object* v___dummy_3878_){
_start:
{
lean_object* v_res_3879_; 
v_res_3879_ = l_Std_Async_EAsync_instForInList___redArg();
return v_res_3879_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instForInList___closed__0(void){
_start:
{
lean_object* v___x_3880_; 
v___x_3880_ = l_Std_Async_EAsync_instForInList___redArg();
return v___x_3880_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList(lean_object* v_00_u03b5_3881_, lean_object* v_00_u03b1_3882_){
_start:
{
lean_object* v___x_3883_; 
v___x_3883_ = lean_obj_once(&l_Std_Async_EAsync_instForInList___closed__0, &l_Std_Async_EAsync_instForInList___closed__0_once, _init_l_Std_Async_EAsync_instForInList___closed__0);
return v___x_3883_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__0(lean_object* v_xs_3884_, lean_object* v_i_3885_){
_start:
{
lean_object* v___x_3886_; uint8_t v___x_3887_; 
v___x_3886_ = lean_array_get_size(v_xs_3884_);
v___x_3887_ = lean_nat_dec_lt(v_i_3885_, v___x_3886_);
if (v___x_3887_ == 0)
{
lean_object* v___x_3888_; 
v___x_3888_ = lean_box(0);
return v___x_3888_;
}
else
{
lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; 
v___x_3889_ = lean_array_fget_borrowed(v_xs_3884_, v_i_3885_);
v___x_3890_ = lean_unsigned_to_nat(1u);
v___x_3891_ = lean_nat_add(v_i_3885_, v___x_3890_);
lean_inc(v___x_3889_);
v___x_3892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3892_, 0, v___x_3889_);
lean_ctor_set(v___x_3892_, 1, v___x_3891_);
v___x_3893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3893_, 0, v___x_3892_);
return v___x_3893_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__0___boxed(lean_object* v_xs_3894_, lean_object* v_i_3895_){
_start:
{
lean_object* v_res_3896_; 
v_res_3896_ = l_Std_Async_EAsync_instForInArray___redArg___lam__0(v_xs_3894_, v_i_3895_);
lean_dec(v_i_3895_);
lean_dec_ref(v_xs_3894_);
return v_res_3896_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__1(lean_object* v_00_u03b2_3897_, lean_object* v_xs_3898_, lean_object* v_init_3899_, lean_object* v_f_3900_){
_start:
{
lean_object* v___f_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___f_3902_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3902_, 0, v_xs_3898_);
v___x_3903_ = lean_unsigned_to_nat(0u);
v___x_3904_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3902_, v_f_3900_, v___x_3903_, v___x_3903_, v_init_3899_);
return v___x_3904_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__1___boxed(lean_object* v_00_u03b2_3905_, lean_object* v_xs_3906_, lean_object* v_init_3907_, lean_object* v_f_3908_, lean_object* v___y_3909_){
_start:
{
lean_object* v_res_3910_; 
v_res_3910_ = l_Std_Async_EAsync_instForInArray___redArg___lam__1(v_00_u03b2_3905_, v_xs_3906_, v_init_3907_, v_f_3908_);
return v_res_3910_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg(){
_start:
{
lean_object* v___f_3913_; 
v___f_3913_ = ((lean_object*)(l_Std_Async_EAsync_instForInArray___redArg___closed__0));
return v___f_3913_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___boxed(lean_object* v___dummy_3914_){
_start:
{
lean_object* v_res_3915_; 
v_res_3915_ = l_Std_Async_EAsync_instForInArray___redArg();
return v_res_3915_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray(lean_object* v_00_u03b5_3916_, lean_object* v_00_u03b1_3917_){
_start:
{
lean_object* v___f_3918_; 
v___f_3918_ = ((lean_object*)(l_Std_Async_EAsync_instForInArray___redArg___closed__0));
return v___f_3918_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0(lean_object* v_stop_3919_, lean_object* v_step_3920_, lean_object* v_i_3921_){
_start:
{
uint8_t v___x_3922_; 
v___x_3922_ = lean_nat_dec_lt(v_i_3921_, v_stop_3919_);
if (v___x_3922_ == 0)
{
lean_object* v___x_3923_; 
lean_dec(v_i_3921_);
v___x_3923_ = lean_box(0);
return v___x_3923_;
}
else
{
lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; 
v___x_3924_ = lean_nat_add(v_i_3921_, v_step_3920_);
v___x_3925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3925_, 0, v_i_3921_);
lean_ctor_set(v___x_3925_, 1, v___x_3924_);
v___x_3926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3926_, 0, v___x_3925_);
return v___x_3926_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0___boxed(lean_object* v_stop_3927_, lean_object* v_step_3928_, lean_object* v_i_3929_){
_start:
{
lean_object* v_res_3930_; 
v_res_3930_ = l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0(v_stop_3927_, v_step_3928_, v_i_3929_);
lean_dec(v_step_3928_);
lean_dec(v_stop_3927_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1(lean_object* v_00_u03b2_3931_, lean_object* v_r_3932_, lean_object* v_init_3933_, lean_object* v_f_3934_){
_start:
{
lean_object* v_start_3936_; lean_object* v_stop_3937_; lean_object* v_step_3938_; lean_object* v___f_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; 
v_start_3936_ = lean_ctor_get(v_r_3932_, 0);
lean_inc(v_start_3936_);
v_stop_3937_ = lean_ctor_get(v_r_3932_, 1);
lean_inc(v_stop_3937_);
v_step_3938_ = lean_ctor_get(v_r_3932_, 2);
lean_inc(v_step_3938_);
lean_dec_ref(v_r_3932_);
v___f_3939_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3939_, 0, v_stop_3937_);
lean_closure_set(v___f_3939_, 1, v_step_3938_);
v___x_3940_ = lean_unsigned_to_nat(0u);
v___x_3941_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3939_, v_f_3934_, v___x_3940_, v_start_3936_, v_init_3933_);
return v___x_3941_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1___boxed(lean_object* v_00_u03b2_3942_, lean_object* v_r_3943_, lean_object* v_init_3944_, lean_object* v_f_3945_, lean_object* v___y_3946_){
_start:
{
lean_object* v_res_3947_; 
v_res_3947_ = l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1(v_00_u03b2_3942_, v_r_3943_, v_init_3944_, v_f_3945_);
return v_res_3947_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg(){
_start:
{
lean_object* v___f_3950_; 
v___f_3950_ = ((lean_object*)(l_Std_Async_EAsync_instForInRangeNat___redArg___closed__0));
return v___f_3950_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___boxed(lean_object* v___dummy_3951_){
_start:
{
lean_object* v_res_3952_; 
v_res_3952_ = l_Std_Async_EAsync_instForInRangeNat___redArg();
return v_res_3952_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat(lean_object* v_00_u03b5_3953_){
_start:
{
lean_object* v___f_3954_; 
v___f_3954_ = ((lean_object*)(l_Std_Async_EAsync_instForInRangeNat___redArg___closed__0));
return v___f_3954_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0(lean_object* v_upper_3955_, lean_object* v_i_3956_){
_start:
{
uint8_t v___x_3957_; 
v___x_3957_ = lean_nat_dec_lt(v_i_3956_, v_upper_3955_);
if (v___x_3957_ == 0)
{
lean_object* v___x_3958_; 
lean_dec(v_i_3956_);
v___x_3958_ = lean_box(0);
return v___x_3958_;
}
else
{
lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; 
v___x_3959_ = lean_unsigned_to_nat(1u);
v___x_3960_ = lean_nat_add(v_i_3956_, v___x_3959_);
v___x_3961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3961_, 0, v_i_3956_);
lean_ctor_set(v___x_3961_, 1, v___x_3960_);
v___x_3962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3962_, 0, v___x_3961_);
return v___x_3962_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0___boxed(lean_object* v_upper_3963_, lean_object* v_i_3964_){
_start:
{
lean_object* v_res_3965_; 
v_res_3965_ = l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0(v_upper_3963_, v_i_3964_);
lean_dec(v_upper_3963_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1(lean_object* v_00_u03b2_3966_, lean_object* v_r_3967_, lean_object* v_init_3968_, lean_object* v_f_3969_){
_start:
{
lean_object* v_lower_3971_; lean_object* v_upper_3972_; lean_object* v___f_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; 
v_lower_3971_ = lean_ctor_get(v_r_3967_, 0);
lean_inc(v_lower_3971_);
v_upper_3972_ = lean_ctor_get(v_r_3967_, 1);
lean_inc(v_upper_3972_);
lean_dec_ref(v_r_3967_);
v___f_3973_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3973_, 0, v_upper_3972_);
v___x_3974_ = lean_unsigned_to_nat(0u);
v___x_3975_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3973_, v_f_3969_, v___x_3974_, v_lower_3971_, v_init_3968_);
return v___x_3975_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1___boxed(lean_object* v_00_u03b2_3976_, lean_object* v_r_3977_, lean_object* v_init_3978_, lean_object* v_f_3979_, lean_object* v___y_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1(v_00_u03b2_3976_, v_r_3977_, v_init_3978_, v_f_3979_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg(){
_start:
{
lean_object* v___f_3984_; 
v___f_3984_ = ((lean_object*)(l_Std_Async_EAsync_instForInRcoNat___redArg___closed__0));
return v___f_3984_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___boxed(lean_object* v___dummy_3985_){
_start:
{
lean_object* v_res_3986_; 
v_res_3986_ = l_Std_Async_EAsync_instForInRcoNat___redArg();
return v_res_3986_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat(lean_object* v_00_u03b5_3987_){
_start:
{
lean_object* v___f_3988_; 
v___f_3988_ = ((lean_object*)(l_Std_Async_EAsync_instForInRcoNat___redArg___closed__0));
return v___f_3988_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__0(lean_object* v_r_3989_, lean_object* v_i_3990_){
_start:
{
uint8_t v___x_3991_; 
v___x_3991_ = lean_nat_dec_lt(v_i_3990_, v_r_3989_);
if (v___x_3991_ == 0)
{
lean_object* v___x_3992_; 
lean_dec(v_i_3990_);
v___x_3992_ = lean_box(0);
return v___x_3992_;
}
else
{
lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; 
v___x_3993_ = lean_unsigned_to_nat(1u);
v___x_3994_ = lean_nat_add(v_i_3990_, v___x_3993_);
v___x_3995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3995_, 0, v_i_3990_);
lean_ctor_set(v___x_3995_, 1, v___x_3994_);
v___x_3996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3996_, 0, v___x_3995_);
return v___x_3996_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__0___boxed(lean_object* v_r_3997_, lean_object* v_i_3998_){
_start:
{
lean_object* v_res_3999_; 
v_res_3999_ = l_Std_Async_EAsync_instForInRioNat___redArg___lam__0(v_r_3997_, v_i_3998_);
lean_dec(v_r_3997_);
return v_res_3999_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__1(lean_object* v_00_u03b2_4000_, lean_object* v_r_4001_, lean_object* v_init_4002_, lean_object* v_f_4003_){
_start:
{
lean_object* v___f_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; 
v___f_4005_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInRioNat___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4005_, 0, v_r_4001_);
v___x_4006_ = lean_unsigned_to_nat(0u);
v___x_4007_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4005_, v_f_4003_, v___x_4006_, v___x_4006_, v_init_4002_);
return v___x_4007_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__1___boxed(lean_object* v_00_u03b2_4008_, lean_object* v_r_4009_, lean_object* v_init_4010_, lean_object* v_f_4011_, lean_object* v___y_4012_){
_start:
{
lean_object* v_res_4013_; 
v_res_4013_ = l_Std_Async_EAsync_instForInRioNat___redArg___lam__1(v_00_u03b2_4008_, v_r_4009_, v_init_4010_, v_f_4011_);
return v_res_4013_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg(){
_start:
{
lean_object* v___f_4016_; 
v___f_4016_ = ((lean_object*)(l_Std_Async_EAsync_instForInRioNat___redArg___closed__0));
return v___f_4016_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___boxed(lean_object* v___dummy_4017_){
_start:
{
lean_object* v_res_4018_; 
v_res_4018_ = l_Std_Async_EAsync_instForInRioNat___redArg();
return v_res_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat(lean_object* v_00_u03b5_4019_){
_start:
{
lean_object* v___f_4020_; 
v___f_4020_ = ((lean_object*)(l_Std_Async_EAsync_instForInRioNat___redArg___closed__0));
return v___f_4020_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___redArg(lean_object* v_except_4021_){
_start:
{
lean_object* v___x_4023_; 
v___x_4023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4023_, 0, v_except_4021_);
return v___x_4023_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___redArg___boxed(lean_object* v_except_4024_, lean_object* v_a_4025_){
_start:
{
lean_object* v_res_4026_; 
v_res_4026_ = l_Std_Async_EAsync_ofExcept___redArg(v_except_4024_);
return v_res_4026_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept(lean_object* v_00_u03b5_4027_, lean_object* v_00_u03b1_4028_, lean_object* v_except_4029_){
_start:
{
lean_object* v___x_4031_; 
v___x_4031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4031_, 0, v_except_4029_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___boxed(lean_object* v_00_u03b5_4032_, lean_object* v_00_u03b1_4033_, lean_object* v_except_4034_, lean_object* v_a_4035_){
_start:
{
lean_object* v_res_4036_; 
v_res_4036_ = l_Std_Async_EAsync_ofExcept(v_00_u03b5_4032_, v_00_u03b1_4033_, v_except_4034_);
return v_res_4036_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__1(lean_object* v_a_4037_, lean_object* v_x_4038_){
_start:
{
if (lean_ptr_tag(v_x_4038_) == 0)
{
lean_object* v_a_4040_; lean_object* v___x_4042_; uint8_t v_isShared_4043_; uint8_t v_isSharedCheck_4048_; 
lean_dec(v_a_4037_);
v_a_4040_ = lean_ctor_get(v_x_4038_, 0);
v_isSharedCheck_4048_ = !lean_is_exclusive(v_x_4038_);
if (v_isSharedCheck_4048_ == 0)
{
v___x_4042_ = v_x_4038_;
v_isShared_4043_ = v_isSharedCheck_4048_;
goto v_resetjp_4041_;
}
else
{
lean_inc(v_a_4040_);
lean_dec(v_x_4038_);
v___x_4042_ = lean_box(0);
v_isShared_4043_ = v_isSharedCheck_4048_;
goto v_resetjp_4041_;
}
v_resetjp_4041_:
{
lean_object* v___x_4045_; 
if (v_isShared_4043_ == 0)
{
v___x_4045_ = v___x_4042_;
goto v_reusejp_4044_;
}
else
{
lean_object* v_reuseFailAlloc_4047_; 
v_reuseFailAlloc_4047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4047_, 0, v_a_4040_);
v___x_4045_ = v_reuseFailAlloc_4047_;
goto v_reusejp_4044_;
}
v_reusejp_4044_:
{
lean_object* v___x_4046_; 
v___x_4046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4046_, 0, v___x_4045_);
return v___x_4046_;
}
}
}
else
{
lean_object* v_a_4049_; lean_object* v___x_4051_; uint8_t v_isShared_4052_; uint8_t v_isSharedCheck_4058_; 
v_a_4049_ = lean_ctor_get(v_x_4038_, 0);
v_isSharedCheck_4058_ = !lean_is_exclusive(v_x_4038_);
if (v_isSharedCheck_4058_ == 0)
{
v___x_4051_ = v_x_4038_;
v_isShared_4052_ = v_isSharedCheck_4058_;
goto v_resetjp_4050_;
}
else
{
lean_inc(v_a_4049_);
lean_dec(v_x_4038_);
v___x_4051_ = lean_box(0);
v_isShared_4052_ = v_isSharedCheck_4058_;
goto v_resetjp_4050_;
}
v_resetjp_4050_:
{
lean_object* v___x_4053_; lean_object* v___x_4055_; 
v___x_4053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4053_, 0, v_a_4037_);
lean_ctor_set(v___x_4053_, 1, v_a_4049_);
if (v_isShared_4052_ == 0)
{
lean_ctor_set(v___x_4051_, 0, v___x_4053_);
v___x_4055_ = v___x_4051_;
goto v_reusejp_4054_;
}
else
{
lean_object* v_reuseFailAlloc_4057_; 
v_reuseFailAlloc_4057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4057_, 0, v___x_4053_);
v___x_4055_ = v_reuseFailAlloc_4057_;
goto v_reusejp_4054_;
}
v_reusejp_4054_:
{
lean_object* v___x_4056_; 
v___x_4056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4056_, 0, v___x_4055_);
return v___x_4056_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__1___boxed(lean_object* v_a_4059_, lean_object* v_x_4060_, lean_object* v___y_4061_){
_start:
{
lean_object* v_res_4062_; 
v_res_4062_ = l_Std_Async_EAsync_concurrently___redArg___lam__1(v_a_4059_, v_x_4060_);
return v_res_4062_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__0(lean_object* v_a_4063_, lean_object* v_x_4064_){
_start:
{
if (lean_ptr_tag(v_x_4064_) == 0)
{
lean_object* v_a_4066_; lean_object* v___x_4068_; uint8_t v_isShared_4069_; uint8_t v_isSharedCheck_4074_; 
lean_dec_ref(v_a_4063_);
v_a_4066_ = lean_ctor_get(v_x_4064_, 0);
v_isSharedCheck_4074_ = !lean_is_exclusive(v_x_4064_);
if (v_isSharedCheck_4074_ == 0)
{
v___x_4068_ = v_x_4064_;
v_isShared_4069_ = v_isSharedCheck_4074_;
goto v_resetjp_4067_;
}
else
{
lean_inc(v_a_4066_);
lean_dec(v_x_4064_);
v___x_4068_ = lean_box(0);
v_isShared_4069_ = v_isSharedCheck_4074_;
goto v_resetjp_4067_;
}
v_resetjp_4067_:
{
lean_object* v___x_4071_; 
if (v_isShared_4069_ == 0)
{
v___x_4071_ = v___x_4068_;
goto v_reusejp_4070_;
}
else
{
lean_object* v_reuseFailAlloc_4073_; 
v_reuseFailAlloc_4073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4073_, 0, v_a_4066_);
v___x_4071_ = v_reuseFailAlloc_4073_;
goto v_reusejp_4070_;
}
v_reusejp_4070_:
{
lean_object* v___x_4072_; 
v___x_4072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4072_, 0, v___x_4071_);
return v___x_4072_;
}
}
}
else
{
lean_object* v_a_4075_; lean_object* v___f_4076_; lean_object* v___x_4077_; uint8_t v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; 
v_a_4075_ = lean_ctor_get(v_x_4064_, 0);
lean_inc(v_a_4075_);
lean_dec_ref_known(v_x_4064_, 1);
v___f_4076_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4076_, 0, v_a_4075_);
v___x_4077_ = lean_unsigned_to_nat(0u);
v___x_4078_ = 0;
v___x_4079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4079_, 0, v_a_4063_);
v___x_4080_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4077_, v___x_4078_, v___x_4079_, v___f_4076_);
return v___x_4080_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__0___boxed(lean_object* v_a_4081_, lean_object* v_x_4082_, lean_object* v___y_4083_){
_start:
{
lean_object* v_res_4084_; 
v_res_4084_ = l_Std_Async_EAsync_concurrently___redArg___lam__0(v_a_4081_, v_x_4082_);
return v_res_4084_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__2(lean_object* v_a_4085_, lean_object* v_x_4086_){
_start:
{
if (lean_ptr_tag(v_x_4086_) == 0)
{
lean_object* v_a_4088_; lean_object* v___x_4090_; uint8_t v_isShared_4091_; uint8_t v_isSharedCheck_4096_; 
lean_dec_ref(v_a_4085_);
v_a_4088_ = lean_ctor_get(v_x_4086_, 0);
v_isSharedCheck_4096_ = !lean_is_exclusive(v_x_4086_);
if (v_isSharedCheck_4096_ == 0)
{
v___x_4090_ = v_x_4086_;
v_isShared_4091_ = v_isSharedCheck_4096_;
goto v_resetjp_4089_;
}
else
{
lean_inc(v_a_4088_);
lean_dec(v_x_4086_);
v___x_4090_ = lean_box(0);
v_isShared_4091_ = v_isSharedCheck_4096_;
goto v_resetjp_4089_;
}
v_resetjp_4089_:
{
lean_object* v___x_4093_; 
if (v_isShared_4091_ == 0)
{
v___x_4093_ = v___x_4090_;
goto v_reusejp_4092_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v_a_4088_);
v___x_4093_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4092_;
}
v_reusejp_4092_:
{
lean_object* v___x_4094_; 
v___x_4094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4094_, 0, v___x_4093_);
return v___x_4094_;
}
}
}
else
{
lean_object* v_a_4097_; lean_object* v___f_4098_; lean_object* v___x_4099_; uint8_t v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; 
v_a_4097_ = lean_ctor_get(v_x_4086_, 0);
lean_inc(v_a_4097_);
lean_dec_ref_known(v_x_4086_, 1);
v___f_4098_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4098_, 0, v_a_4097_);
v___x_4099_ = lean_unsigned_to_nat(0u);
v___x_4100_ = 0;
v___x_4101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4101_, 0, v_a_4085_);
v___x_4102_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4099_, v___x_4100_, v___x_4101_, v___f_4098_);
return v___x_4102_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__2___boxed(lean_object* v_a_4103_, lean_object* v_x_4104_, lean_object* v___y_4105_){
_start:
{
lean_object* v_res_4106_; 
v_res_4106_ = l_Std_Async_EAsync_concurrently___redArg___lam__2(v_a_4103_, v_x_4104_);
return v_res_4106_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__3(lean_object* v_y_4107_, lean_object* v_prio_4108_, lean_object* v___f_4109_, lean_object* v_x_4110_){
_start:
{
if (lean_ptr_tag(v_x_4110_) == 0)
{
lean_object* v_a_4112_; lean_object* v___x_4114_; uint8_t v_isShared_4115_; uint8_t v_isSharedCheck_4120_; 
lean_dec_ref(v___f_4109_);
lean_dec(v_prio_4108_);
lean_dec_ref(v_y_4107_);
v_a_4112_ = lean_ctor_get(v_x_4110_, 0);
v_isSharedCheck_4120_ = !lean_is_exclusive(v_x_4110_);
if (v_isSharedCheck_4120_ == 0)
{
v___x_4114_ = v_x_4110_;
v_isShared_4115_ = v_isSharedCheck_4120_;
goto v_resetjp_4113_;
}
else
{
lean_inc(v_a_4112_);
lean_dec(v_x_4110_);
v___x_4114_ = lean_box(0);
v_isShared_4115_ = v_isSharedCheck_4120_;
goto v_resetjp_4113_;
}
v_resetjp_4113_:
{
lean_object* v___x_4117_; 
if (v_isShared_4115_ == 0)
{
v___x_4117_ = v___x_4114_;
goto v_reusejp_4116_;
}
else
{
lean_object* v_reuseFailAlloc_4119_; 
v_reuseFailAlloc_4119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4119_, 0, v_a_4112_);
v___x_4117_ = v_reuseFailAlloc_4119_;
goto v_reusejp_4116_;
}
v_reusejp_4116_:
{
lean_object* v___x_4118_; 
v___x_4118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4118_, 0, v___x_4117_);
return v___x_4118_;
}
}
}
else
{
lean_object* v_a_4121_; lean_object* v___x_4123_; uint8_t v_isShared_4124_; uint8_t v_isSharedCheck_4137_; 
v_a_4121_ = lean_ctor_get(v_x_4110_, 0);
v_isSharedCheck_4137_ = !lean_is_exclusive(v_x_4110_);
if (v_isSharedCheck_4137_ == 0)
{
v___x_4123_ = v_x_4110_;
v_isShared_4124_ = v_isSharedCheck_4137_;
goto v_resetjp_4122_;
}
else
{
lean_inc(v_a_4121_);
lean_dec(v_x_4110_);
v___x_4123_ = lean_box(0);
v_isShared_4124_ = v_isSharedCheck_4137_;
goto v_resetjp_4122_;
}
v_resetjp_4122_:
{
lean_object* v___f_4125_; lean_object* v___x_4126_; uint8_t v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; uint8_t v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4133_; 
v___f_4125_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_4125_, 0, v_a_4121_);
v___x_4126_ = lean_unsigned_to_nat(0u);
v___x_4127_ = 0;
v___x_4128_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4128_, 0, lean_box(0));
lean_closure_set(v___x_4128_, 1, v_y_4107_);
v___x_4129_ = lean_io_as_task(v___x_4128_, v_prio_4108_);
v___x_4130_ = 1;
v___x_4131_ = lean_task_bind(v___x_4129_, v___f_4109_, v___x_4126_, v___x_4130_);
if (v_isShared_4124_ == 0)
{
lean_ctor_set(v___x_4123_, 0, v___x_4131_);
v___x_4133_ = v___x_4123_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4136_; 
v_reuseFailAlloc_4136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4136_, 0, v___x_4131_);
v___x_4133_ = v_reuseFailAlloc_4136_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
lean_object* v___x_4134_; lean_object* v___x_4135_; 
v___x_4134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4134_, 0, v___x_4133_);
v___x_4135_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4126_, v___x_4127_, v___x_4134_, v___f_4125_);
return v___x_4135_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__3___boxed(lean_object* v_y_4138_, lean_object* v_prio_4139_, lean_object* v___f_4140_, lean_object* v_x_4141_, lean_object* v___y_4142_){
_start:
{
lean_object* v_res_4143_; 
v_res_4143_ = l_Std_Async_EAsync_concurrently___redArg___lam__3(v_y_4138_, v_prio_4139_, v___f_4140_, v_x_4141_);
return v_res_4143_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg(lean_object* v_x_4144_, lean_object* v_y_4145_, lean_object* v_prio_4146_){
_start:
{
lean_object* v___f_4148_; lean_object* v___f_4149_; lean_object* v___x_4150_; uint8_t v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4153_; uint8_t v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; 
v___f_4148_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
lean_inc(v_prio_4146_);
v___f_4149_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_4149_, 0, v_y_4145_);
lean_closure_set(v___f_4149_, 1, v_prio_4146_);
lean_closure_set(v___f_4149_, 2, v___f_4148_);
v___x_4150_ = lean_unsigned_to_nat(0u);
v___x_4151_ = 0;
v___x_4152_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4152_, 0, lean_box(0));
lean_closure_set(v___x_4152_, 1, v_x_4144_);
v___x_4153_ = lean_io_as_task(v___x_4152_, v_prio_4146_);
v___x_4154_ = 1;
v___x_4155_ = lean_task_bind(v___x_4153_, v___f_4148_, v___x_4150_, v___x_4154_);
v___x_4156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4156_, 0, v___x_4155_);
v___x_4157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4157_, 0, v___x_4156_);
v___x_4158_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4150_, v___x_4151_, v___x_4157_, v___f_4149_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___boxed(lean_object* v_x_4159_, lean_object* v_y_4160_, lean_object* v_prio_4161_, lean_object* v_a_4162_){
_start:
{
lean_object* v_res_4163_; 
v_res_4163_ = l_Std_Async_EAsync_concurrently___redArg(v_x_4159_, v_y_4160_, v_prio_4161_);
return v_res_4163_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently(lean_object* v_00_u03b5_4164_, lean_object* v_00_u03b1_4165_, lean_object* v_00_u03b2_4166_, lean_object* v_x_4167_, lean_object* v_y_4168_, lean_object* v_prio_4169_){
_start:
{
lean_object* v___f_4171_; lean_object* v___f_4172_; lean_object* v___x_4173_; uint8_t v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; uint8_t v___x_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v___x_4181_; 
v___f_4171_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
lean_inc(v_prio_4169_);
v___f_4172_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_4172_, 0, v_y_4168_);
lean_closure_set(v___f_4172_, 1, v_prio_4169_);
lean_closure_set(v___f_4172_, 2, v___f_4171_);
v___x_4173_ = lean_unsigned_to_nat(0u);
v___x_4174_ = 0;
v___x_4175_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4175_, 0, lean_box(0));
lean_closure_set(v___x_4175_, 1, v_x_4167_);
v___x_4176_ = lean_io_as_task(v___x_4175_, v_prio_4169_);
v___x_4177_ = 1;
v___x_4178_ = lean_task_bind(v___x_4176_, v___f_4171_, v___x_4173_, v___x_4177_);
v___x_4179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4179_, 0, v___x_4178_);
v___x_4180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4180_, 0, v___x_4179_);
v___x_4181_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4173_, v___x_4174_, v___x_4180_, v___f_4172_);
return v___x_4181_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___boxed(lean_object* v_00_u03b5_4182_, lean_object* v_00_u03b1_4183_, lean_object* v_00_u03b2_4184_, lean_object* v_x_4185_, lean_object* v_y_4186_, lean_object* v_prio_4187_, lean_object* v_a_4188_){
_start:
{
lean_object* v_res_4189_; 
v_res_4189_ = l_Std_Async_EAsync_concurrently(v_00_u03b5_4182_, v_00_u03b1_4183_, v_00_u03b2_4184_, v_x_4185_, v_y_4186_, v_prio_4187_);
return v_res_4189_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__1(lean_object* v_x_4190_){
_start:
{
if (lean_ptr_tag(v_x_4190_) == 0)
{
lean_object* v_a_4192_; lean_object* v___x_4194_; uint8_t v_isShared_4195_; uint8_t v_isSharedCheck_4200_; 
v_a_4192_ = lean_ctor_get(v_x_4190_, 0);
v_isSharedCheck_4200_ = !lean_is_exclusive(v_x_4190_);
if (v_isSharedCheck_4200_ == 0)
{
v___x_4194_ = v_x_4190_;
v_isShared_4195_ = v_isSharedCheck_4200_;
goto v_resetjp_4193_;
}
else
{
lean_inc(v_a_4192_);
lean_dec(v_x_4190_);
v___x_4194_ = lean_box(0);
v_isShared_4195_ = v_isSharedCheck_4200_;
goto v_resetjp_4193_;
}
v_resetjp_4193_:
{
lean_object* v___x_4197_; 
if (v_isShared_4195_ == 0)
{
v___x_4197_ = v___x_4194_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4199_; 
v_reuseFailAlloc_4199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4199_, 0, v_a_4192_);
v___x_4197_ = v_reuseFailAlloc_4199_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
lean_object* v___x_4198_; 
v___x_4198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4198_, 0, v___x_4197_);
return v___x_4198_;
}
}
}
else
{
lean_object* v_a_4201_; lean_object* v___x_4202_; 
v_a_4201_ = lean_ctor_get(v_x_4190_, 0);
lean_inc(v_a_4201_);
lean_dec_ref_known(v_x_4190_, 1);
v___x_4202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4202_, 0, v_a_4201_);
return v___x_4202_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__1___boxed(lean_object* v_x_4203_, lean_object* v___y_4204_){
_start:
{
lean_object* v_res_4205_; 
v_res_4205_ = l_Std_Async_EAsync_race___redArg___lam__1(v_x_4203_);
return v_res_4205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_EAsync_race___redArg___lam__0(lean_object* v_a_4206_){
_start:
{
uint8_t v_tag_4207_; 
v_tag_4207_ = 1;
struct lean_results_1 _res = {v_a_4206_, v_tag_4207_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__0___boxed(lean_object* v_a_4208_){
_start:
{
lean_object* v_res_4209_; 
{
struct lean_results_1 _res = l_Std_Async_EAsync_race___redArg___lam__0(v_a_4208_);
v_res_4209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4209_, 0, _res.v0);
}
return v_res_4209_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__3(lean_object* v_a_4210_, lean_object* v_value_4211_){
_start:
{
lean_object* v___x_4213_; 
v___x_4213_ = lean_io_promise_resolve(v_value_4211_, v_a_4210_);
return v___x_4213_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__3___boxed(lean_object* v_a_4214_, lean_object* v_value_4215_, lean_object* v___y_4216_){
_start:
{
lean_object* v_res_4217_; 
v_res_4217_ = l_Std_Async_EAsync_race___redArg___lam__3(v_a_4214_, v_value_4215_);
lean_dec(v_a_4214_);
return v_res_4217_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__2(lean_object* v_a_4218_, lean_object* v___f_4219_, lean_object* v___f_4220_, lean_object* v_x_4221_){
_start:
{
if (lean_ptr_tag(v_x_4221_) == 0)
{
lean_object* v_a_4223_; lean_object* v___x_4225_; uint8_t v_isShared_4226_; uint8_t v_isSharedCheck_4231_; 
lean_dec_ref(v___f_4220_);
lean_dec_ref(v___f_4219_);
v_a_4223_ = lean_ctor_get(v_x_4221_, 0);
v_isSharedCheck_4231_ = !lean_is_exclusive(v_x_4221_);
if (v_isSharedCheck_4231_ == 0)
{
v___x_4225_ = v_x_4221_;
v_isShared_4226_ = v_isSharedCheck_4231_;
goto v_resetjp_4224_;
}
else
{
lean_inc(v_a_4223_);
lean_dec(v_x_4221_);
v___x_4225_ = lean_box(0);
v_isShared_4226_ = v_isSharedCheck_4231_;
goto v_resetjp_4224_;
}
v_resetjp_4224_:
{
lean_object* v___x_4228_; 
if (v_isShared_4226_ == 0)
{
v___x_4228_ = v___x_4225_;
goto v_reusejp_4227_;
}
else
{
lean_object* v_reuseFailAlloc_4230_; 
v_reuseFailAlloc_4230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4230_, 0, v_a_4223_);
v___x_4228_ = v_reuseFailAlloc_4230_;
goto v_reusejp_4227_;
}
v_reusejp_4227_:
{
lean_object* v___x_4229_; 
v___x_4229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4229_, 0, v___x_4228_);
return v___x_4229_;
}
}
}
else
{
lean_object* v___x_4232_; lean_object* v___x_4233_; uint8_t v___x_4234_; uint8_t v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; 
lean_dec_ref_known(v_x_4221_, 1);
v___x_4232_ = l_IO_Promise_result_x21___redArg(v_a_4218_);
v___x_4233_ = lean_unsigned_to_nat(0u);
v___x_4234_ = 0;
v___x_4235_ = 1;
v___x_4236_ = lean_task_map(v___f_4219_, v___x_4232_, v___x_4233_, v___x_4235_);
v___x_4237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4237_, 0, v___x_4236_);
v___x_4238_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4233_, v___x_4234_, v___x_4237_, v___f_4220_);
return v___x_4238_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__2___boxed(lean_object* v_a_4239_, lean_object* v___f_4240_, lean_object* v___f_4241_, lean_object* v_x_4242_, lean_object* v___y_4243_){
_start:
{
lean_object* v_res_4244_; 
v_res_4244_ = l_Std_Async_EAsync_race___redArg___lam__2(v_a_4239_, v___f_4240_, v___f_4241_, v_x_4242_);
lean_dec(v_a_4239_);
return v_res_4244_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__4(lean_object* v_a_4245_, lean_object* v___x_4246_, lean_object* v___x_4247_, uint8_t v___x_4248_, lean_object* v___f_4249_, lean_object* v_x_4250_){
_start:
{
if (lean_ptr_tag(v_x_4250_) == 0)
{
lean_object* v_a_4252_; lean_object* v___x_4254_; uint8_t v_isShared_4255_; uint8_t v_isSharedCheck_4260_; 
lean_dec_ref(v___f_4249_);
lean_dec(v___x_4247_);
lean_dec_ref(v___x_4246_);
lean_dec_ref(v_a_4245_);
v_a_4252_ = lean_ctor_get(v_x_4250_, 0);
v_isSharedCheck_4260_ = !lean_is_exclusive(v_x_4250_);
if (v_isSharedCheck_4260_ == 0)
{
v___x_4254_ = v_x_4250_;
v_isShared_4255_ = v_isSharedCheck_4260_;
goto v_resetjp_4253_;
}
else
{
lean_inc(v_a_4252_);
lean_dec(v_x_4250_);
v___x_4254_ = lean_box(0);
v_isShared_4255_ = v_isSharedCheck_4260_;
goto v_resetjp_4253_;
}
v_resetjp_4253_:
{
lean_object* v___x_4257_; 
if (v_isShared_4255_ == 0)
{
v___x_4257_ = v___x_4254_;
goto v_reusejp_4256_;
}
else
{
lean_object* v_reuseFailAlloc_4259_; 
v_reuseFailAlloc_4259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4259_, 0, v_a_4252_);
v___x_4257_ = v_reuseFailAlloc_4259_;
goto v_reusejp_4256_;
}
v_reusejp_4256_:
{
lean_object* v___x_4258_; 
v___x_4258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4258_, 0, v___x_4257_);
return v___x_4258_;
}
}
}
else
{
lean_object* v___x_4262_; uint8_t v_isShared_4263_; uint8_t v_isSharedCheck_4270_; 
v_isSharedCheck_4270_ = !lean_is_exclusive(v_x_4250_);
if (v_isSharedCheck_4270_ == 0)
{
lean_object* v_unused_4271_; 
v_unused_4271_ = lean_ctor_get(v_x_4250_, 0);
lean_dec(v_unused_4271_);
v___x_4262_ = v_x_4250_;
v_isShared_4263_ = v_isSharedCheck_4270_;
goto v_resetjp_4261_;
}
else
{
lean_dec(v_x_4250_);
v___x_4262_ = lean_box(0);
v_isShared_4263_ = v_isSharedCheck_4270_;
goto v_resetjp_4261_;
}
v_resetjp_4261_:
{
lean_object* v___x_4264_; lean_object* v___x_4266_; 
lean_inc(v___x_4247_);
v___x_4264_ = l_BaseIO_chainTask___redArg(v_a_4245_, v___x_4246_, v___x_4247_, v___x_4248_);
if (v_isShared_4263_ == 0)
{
lean_ctor_set(v___x_4262_, 0, v___x_4264_);
v___x_4266_ = v___x_4262_;
goto v_reusejp_4265_;
}
else
{
lean_object* v_reuseFailAlloc_4269_; 
v_reuseFailAlloc_4269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4269_, 0, v___x_4264_);
v___x_4266_ = v_reuseFailAlloc_4269_;
goto v_reusejp_4265_;
}
v_reusejp_4265_:
{
lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4267_, 0, v___x_4266_);
v___x_4268_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4247_, v___x_4248_, v___x_4267_, v___f_4249_);
return v___x_4268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__4___boxed(lean_object* v_a_4272_, lean_object* v___x_4273_, lean_object* v___x_4274_, lean_object* v___x_4275_, lean_object* v___f_4276_, lean_object* v_x_4277_, lean_object* v___y_4278_){
_start:
{
uint8_t v___x_1336__boxed_4279_; lean_object* v_res_4280_; 
v___x_1336__boxed_4279_ = lean_unbox(v___x_4275_);
v_res_4280_ = l_Std_Async_EAsync_race___redArg___lam__4(v_a_4272_, v___x_4273_, v___x_4274_, v___x_1336__boxed_4279_, v___f_4276_, v_x_4277_);
return v_res_4280_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__5(lean_object* v___f_4281_, lean_object* v___f_4282_, lean_object* v___f_4283_, lean_object* v_a_4284_, lean_object* v_x_4285_){
_start:
{
if (lean_ptr_tag(v_x_4285_) == 0)
{
lean_object* v_a_4287_; lean_object* v___x_4289_; uint8_t v_isShared_4290_; uint8_t v_isSharedCheck_4295_; 
lean_dec_ref(v_a_4284_);
lean_dec_ref(v___f_4283_);
lean_dec_ref(v___f_4282_);
lean_dec(v___f_4281_);
v_a_4287_ = lean_ctor_get(v_x_4285_, 0);
v_isSharedCheck_4295_ = !lean_is_exclusive(v_x_4285_);
if (v_isSharedCheck_4295_ == 0)
{
v___x_4289_ = v_x_4285_;
v_isShared_4290_ = v_isSharedCheck_4295_;
goto v_resetjp_4288_;
}
else
{
lean_inc(v_a_4287_);
lean_dec(v_x_4285_);
v___x_4289_ = lean_box(0);
v_isShared_4290_ = v_isSharedCheck_4295_;
goto v_resetjp_4288_;
}
v_resetjp_4288_:
{
lean_object* v___x_4292_; 
if (v_isShared_4290_ == 0)
{
v___x_4292_ = v___x_4289_;
goto v_reusejp_4291_;
}
else
{
lean_object* v_reuseFailAlloc_4294_; 
v_reuseFailAlloc_4294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4294_, 0, v_a_4287_);
v___x_4292_ = v_reuseFailAlloc_4294_;
goto v_reusejp_4291_;
}
v_reusejp_4291_:
{
lean_object* v___x_4293_; 
v___x_4293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4293_, 0, v___x_4292_);
return v___x_4293_;
}
}
}
else
{
lean_object* v_a_4296_; lean_object* v___x_4298_; uint8_t v_isShared_4299_; uint8_t v_isSharedCheck_4312_; 
v_a_4296_ = lean_ctor_get(v_x_4285_, 0);
v_isSharedCheck_4312_ = !lean_is_exclusive(v_x_4285_);
if (v_isSharedCheck_4312_ == 0)
{
v___x_4298_ = v_x_4285_;
v_isShared_4299_ = v_isSharedCheck_4312_;
goto v_resetjp_4297_;
}
else
{
lean_inc(v_a_4296_);
lean_dec(v_x_4285_);
v___x_4298_ = lean_box(0);
v_isShared_4299_ = v_isSharedCheck_4312_;
goto v_resetjp_4297_;
}
v_resetjp_4297_:
{
lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; uint8_t v___x_4303_; lean_object* v___x_4304_; lean_object* v___f_4305_; lean_object* v___x_4306_; lean_object* v___x_4308_; 
v___x_4300_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_4300_, 0, lean_box(0));
lean_closure_set(v___x_4300_, 1, lean_box(0));
lean_closure_set(v___x_4300_, 2, v___f_4281_);
lean_closure_set(v___x_4300_, 3, lean_box(0));
v___x_4301_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4301_, 0, lean_box(0));
lean_closure_set(v___x_4301_, 1, lean_box(0));
lean_closure_set(v___x_4301_, 2, lean_box(0));
lean_closure_set(v___x_4301_, 3, v___x_4300_);
lean_closure_set(v___x_4301_, 4, v___f_4282_);
v___x_4302_ = lean_unsigned_to_nat(0u);
v___x_4303_ = 0;
v___x_4304_ = lean_box(v___x_4303_);
lean_inc_ref(v___x_4301_);
v___f_4305_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_4305_, 0, v_a_4296_);
lean_closure_set(v___f_4305_, 1, v___x_4301_);
lean_closure_set(v___f_4305_, 2, v___x_4302_);
lean_closure_set(v___f_4305_, 3, v___x_4304_);
lean_closure_set(v___f_4305_, 4, v___f_4283_);
v___x_4306_ = l_BaseIO_chainTask___redArg(v_a_4284_, v___x_4301_, v___x_4302_, v___x_4303_);
if (v_isShared_4299_ == 0)
{
lean_ctor_set(v___x_4298_, 0, v___x_4306_);
v___x_4308_ = v___x_4298_;
goto v_reusejp_4307_;
}
else
{
lean_object* v_reuseFailAlloc_4311_; 
v_reuseFailAlloc_4311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4311_, 0, v___x_4306_);
v___x_4308_ = v_reuseFailAlloc_4311_;
goto v_reusejp_4307_;
}
v_reusejp_4307_:
{
lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4309_, 0, v___x_4308_);
v___x_4310_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4302_, v___x_4303_, v___x_4309_, v___f_4305_);
return v___x_4310_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__5___boxed(lean_object* v___f_4313_, lean_object* v___f_4314_, lean_object* v___f_4315_, lean_object* v_a_4316_, lean_object* v_x_4317_, lean_object* v___y_4318_){
_start:
{
lean_object* v_res_4319_; 
v_res_4319_ = l_Std_Async_EAsync_race___redArg___lam__5(v___f_4313_, v___f_4314_, v___f_4315_, v_a_4316_, v_x_4317_);
return v_res_4319_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__6(lean_object* v___f_4320_, lean_object* v___f_4321_, lean_object* v___f_4322_, lean_object* v_y_4323_, lean_object* v_prio_4324_, lean_object* v___f_4325_, lean_object* v_x_4326_){
_start:
{
if (lean_ptr_tag(v_x_4326_) == 0)
{
lean_object* v_a_4328_; lean_object* v___x_4330_; uint8_t v_isShared_4331_; uint8_t v_isSharedCheck_4336_; 
lean_dec_ref(v___f_4325_);
lean_dec(v_prio_4324_);
lean_dec_ref(v_y_4323_);
lean_dec_ref(v___f_4322_);
lean_dec_ref(v___f_4321_);
lean_dec(v___f_4320_);
v_a_4328_ = lean_ctor_get(v_x_4326_, 0);
v_isSharedCheck_4336_ = !lean_is_exclusive(v_x_4326_);
if (v_isSharedCheck_4336_ == 0)
{
v___x_4330_ = v_x_4326_;
v_isShared_4331_ = v_isSharedCheck_4336_;
goto v_resetjp_4329_;
}
else
{
lean_inc(v_a_4328_);
lean_dec(v_x_4326_);
v___x_4330_ = lean_box(0);
v_isShared_4331_ = v_isSharedCheck_4336_;
goto v_resetjp_4329_;
}
v_resetjp_4329_:
{
lean_object* v___x_4333_; 
if (v_isShared_4331_ == 0)
{
v___x_4333_ = v___x_4330_;
goto v_reusejp_4332_;
}
else
{
lean_object* v_reuseFailAlloc_4335_; 
v_reuseFailAlloc_4335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4335_, 0, v_a_4328_);
v___x_4333_ = v_reuseFailAlloc_4335_;
goto v_reusejp_4332_;
}
v_reusejp_4332_:
{
lean_object* v___x_4334_; 
v___x_4334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4334_, 0, v___x_4333_);
return v___x_4334_;
}
}
}
else
{
lean_object* v_a_4337_; lean_object* v___x_4339_; uint8_t v_isShared_4340_; uint8_t v_isSharedCheck_4353_; 
v_a_4337_ = lean_ctor_get(v_x_4326_, 0);
v_isSharedCheck_4353_ = !lean_is_exclusive(v_x_4326_);
if (v_isSharedCheck_4353_ == 0)
{
v___x_4339_ = v_x_4326_;
v_isShared_4340_ = v_isSharedCheck_4353_;
goto v_resetjp_4338_;
}
else
{
lean_inc(v_a_4337_);
lean_dec(v_x_4326_);
v___x_4339_ = lean_box(0);
v_isShared_4340_ = v_isSharedCheck_4353_;
goto v_resetjp_4338_;
}
v_resetjp_4338_:
{
lean_object* v___f_4341_; lean_object* v___x_4342_; uint8_t v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; uint8_t v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4349_; 
v___f_4341_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__5___boxed), 6, 4);
lean_closure_set(v___f_4341_, 0, v___f_4320_);
lean_closure_set(v___f_4341_, 1, v___f_4321_);
lean_closure_set(v___f_4341_, 2, v___f_4322_);
lean_closure_set(v___f_4341_, 3, v_a_4337_);
v___x_4342_ = lean_unsigned_to_nat(0u);
v___x_4343_ = 0;
v___x_4344_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4344_, 0, lean_box(0));
lean_closure_set(v___x_4344_, 1, v_y_4323_);
v___x_4345_ = lean_io_as_task(v___x_4344_, v_prio_4324_);
v___x_4346_ = 1;
v___x_4347_ = lean_task_bind(v___x_4345_, v___f_4325_, v___x_4342_, v___x_4346_);
if (v_isShared_4340_ == 0)
{
lean_ctor_set(v___x_4339_, 0, v___x_4347_);
v___x_4349_ = v___x_4339_;
goto v_reusejp_4348_;
}
else
{
lean_object* v_reuseFailAlloc_4352_; 
v_reuseFailAlloc_4352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4352_, 0, v___x_4347_);
v___x_4349_ = v_reuseFailAlloc_4352_;
goto v_reusejp_4348_;
}
v_reusejp_4348_:
{
lean_object* v___x_4350_; lean_object* v___x_4351_; 
v___x_4350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4350_, 0, v___x_4349_);
v___x_4351_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4342_, v___x_4343_, v___x_4350_, v___f_4341_);
return v___x_4351_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__6___boxed(lean_object* v___f_4354_, lean_object* v___f_4355_, lean_object* v___f_4356_, lean_object* v_y_4357_, lean_object* v_prio_4358_, lean_object* v___f_4359_, lean_object* v_x_4360_, lean_object* v___y_4361_){
_start:
{
lean_object* v_res_4362_; 
v_res_4362_ = l_Std_Async_EAsync_race___redArg___lam__6(v___f_4354_, v___f_4355_, v___f_4356_, v_y_4357_, v_prio_4358_, v___f_4359_, v_x_4360_);
return v_res_4362_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__7(lean_object* v___f_4363_, lean_object* v___f_4364_, lean_object* v___f_4365_, lean_object* v_y_4366_, lean_object* v_prio_4367_, lean_object* v___f_4368_, lean_object* v_x_4369_, lean_object* v___f_4370_, lean_object* v_x_4371_){
_start:
{
if (lean_ptr_tag(v_x_4371_) == 0)
{
lean_object* v_a_4373_; lean_object* v___x_4375_; uint8_t v_isShared_4376_; uint8_t v_isSharedCheck_4381_; 
lean_dec_ref(v___f_4370_);
lean_dec_ref(v_x_4369_);
lean_dec_ref(v___f_4368_);
lean_dec(v_prio_4367_);
lean_dec_ref(v_y_4366_);
lean_dec(v___f_4365_);
lean_dec_ref(v___f_4364_);
lean_dec_ref(v___f_4363_);
v_a_4373_ = lean_ctor_get(v_x_4371_, 0);
v_isSharedCheck_4381_ = !lean_is_exclusive(v_x_4371_);
if (v_isSharedCheck_4381_ == 0)
{
v___x_4375_ = v_x_4371_;
v_isShared_4376_ = v_isSharedCheck_4381_;
goto v_resetjp_4374_;
}
else
{
lean_inc(v_a_4373_);
lean_dec(v_x_4371_);
v___x_4375_ = lean_box(0);
v_isShared_4376_ = v_isSharedCheck_4381_;
goto v_resetjp_4374_;
}
v_resetjp_4374_:
{
lean_object* v___x_4378_; 
if (v_isShared_4376_ == 0)
{
v___x_4378_ = v___x_4375_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v_a_4373_);
v___x_4378_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
lean_object* v___x_4379_; 
v___x_4379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4379_, 0, v___x_4378_);
return v___x_4379_;
}
}
}
else
{
lean_object* v_a_4382_; lean_object* v___x_4384_; uint8_t v_isShared_4385_; uint8_t v_isSharedCheck_4400_; 
v_a_4382_ = lean_ctor_get(v_x_4371_, 0);
v_isSharedCheck_4400_ = !lean_is_exclusive(v_x_4371_);
if (v_isSharedCheck_4400_ == 0)
{
v___x_4384_ = v_x_4371_;
v_isShared_4385_ = v_isSharedCheck_4400_;
goto v_resetjp_4383_;
}
else
{
lean_inc(v_a_4382_);
lean_dec(v_x_4371_);
v___x_4384_ = lean_box(0);
v_isShared_4385_ = v_isSharedCheck_4400_;
goto v_resetjp_4383_;
}
v_resetjp_4383_:
{
lean_object* v___f_4386_; lean_object* v___f_4387_; lean_object* v___f_4388_; lean_object* v___x_4389_; uint8_t v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; uint8_t v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4396_; 
lean_inc(v_a_4382_);
v___f_4386_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_4386_, 0, v_a_4382_);
v___f_4387_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_4387_, 0, v_a_4382_);
lean_closure_set(v___f_4387_, 1, v___f_4363_);
lean_closure_set(v___f_4387_, 2, v___f_4364_);
lean_inc(v_prio_4367_);
v___f_4388_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_4388_, 0, v___f_4365_);
lean_closure_set(v___f_4388_, 1, v___f_4386_);
lean_closure_set(v___f_4388_, 2, v___f_4387_);
lean_closure_set(v___f_4388_, 3, v_y_4366_);
lean_closure_set(v___f_4388_, 4, v_prio_4367_);
lean_closure_set(v___f_4388_, 5, v___f_4368_);
v___x_4389_ = lean_unsigned_to_nat(0u);
v___x_4390_ = 0;
v___x_4391_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4391_, 0, lean_box(0));
lean_closure_set(v___x_4391_, 1, v_x_4369_);
v___x_4392_ = lean_io_as_task(v___x_4391_, v_prio_4367_);
v___x_4393_ = 1;
v___x_4394_ = lean_task_bind(v___x_4392_, v___f_4370_, v___x_4389_, v___x_4393_);
if (v_isShared_4385_ == 0)
{
lean_ctor_set(v___x_4384_, 0, v___x_4394_);
v___x_4396_ = v___x_4384_;
goto v_reusejp_4395_;
}
else
{
lean_object* v_reuseFailAlloc_4399_; 
v_reuseFailAlloc_4399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4399_, 0, v___x_4394_);
v___x_4396_ = v_reuseFailAlloc_4399_;
goto v_reusejp_4395_;
}
v_reusejp_4395_:
{
lean_object* v___x_4397_; lean_object* v___x_4398_; 
v___x_4397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4397_, 0, v___x_4396_);
v___x_4398_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4389_, v___x_4390_, v___x_4397_, v___f_4388_);
return v___x_4398_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__7___boxed(lean_object* v___f_4401_, lean_object* v___f_4402_, lean_object* v___f_4403_, lean_object* v_y_4404_, lean_object* v_prio_4405_, lean_object* v___f_4406_, lean_object* v_x_4407_, lean_object* v___f_4408_, lean_object* v_x_4409_, lean_object* v___y_4410_){
_start:
{
lean_object* v_res_4411_; 
v_res_4411_ = l_Std_Async_EAsync_race___redArg___lam__7(v___f_4401_, v___f_4402_, v___f_4403_, v_y_4404_, v_prio_4405_, v___f_4406_, v_x_4407_, v___f_4408_, v_x_4409_);
return v_res_4411_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg(lean_object* v_x_4414_, lean_object* v_y_4415_, lean_object* v_prio_4416_){
_start:
{
lean_object* v___f_4418_; lean_object* v___f_4419_; lean_object* v___f_4420_; lean_object* v___f_4421_; lean_object* v___f_4422_; lean_object* v___x_4423_; uint8_t v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; 
v___f_4418_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4419_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4420_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4421_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4422_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_4422_, 0, v___f_4420_);
lean_closure_set(v___f_4422_, 1, v___f_4419_);
lean_closure_set(v___f_4422_, 2, v___f_4421_);
lean_closure_set(v___f_4422_, 3, v_y_4415_);
lean_closure_set(v___f_4422_, 4, v_prio_4416_);
lean_closure_set(v___f_4422_, 5, v___f_4418_);
lean_closure_set(v___f_4422_, 6, v_x_4414_);
lean_closure_set(v___f_4422_, 7, v___f_4418_);
v___x_4423_ = lean_unsigned_to_nat(0u);
v___x_4424_ = 0;
v___x_4425_ = lean_io_promise_new();
v___x_4426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4426_, 0, v___x_4425_);
v___x_4427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4427_, 0, v___x_4426_);
v___x_4428_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4423_, v___x_4424_, v___x_4427_, v___f_4422_);
return v___x_4428_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___boxed(lean_object* v_x_4429_, lean_object* v_y_4430_, lean_object* v_prio_4431_, lean_object* v_a_4432_){
_start:
{
lean_object* v_res_4433_; 
v_res_4433_ = l_Std_Async_EAsync_race___redArg(v_x_4429_, v_y_4430_, v_prio_4431_);
return v_res_4433_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race(lean_object* v_00_u03b1_4434_, lean_object* v_00_u03b5_4435_, lean_object* v_inst_4436_, lean_object* v_x_4437_, lean_object* v_y_4438_, lean_object* v_prio_4439_){
_start:
{
lean_object* v___f_4441_; lean_object* v___f_4442_; lean_object* v___f_4443_; lean_object* v___f_4444_; lean_object* v___f_4445_; lean_object* v___x_4446_; uint8_t v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; 
v___f_4441_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4442_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4443_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4444_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4445_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_4445_, 0, v___f_4443_);
lean_closure_set(v___f_4445_, 1, v___f_4442_);
lean_closure_set(v___f_4445_, 2, v___f_4444_);
lean_closure_set(v___f_4445_, 3, v_y_4438_);
lean_closure_set(v___f_4445_, 4, v_prio_4439_);
lean_closure_set(v___f_4445_, 5, v___f_4441_);
lean_closure_set(v___f_4445_, 6, v_x_4437_);
lean_closure_set(v___f_4445_, 7, v___f_4441_);
v___x_4446_ = lean_unsigned_to_nat(0u);
v___x_4447_ = 0;
v___x_4448_ = lean_io_promise_new();
v___x_4449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4449_, 0, v___x_4448_);
v___x_4450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4450_, 0, v___x_4449_);
v___x_4451_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4446_, v___x_4447_, v___x_4450_, v___f_4445_);
return v___x_4451_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___boxed(lean_object* v_00_u03b1_4452_, lean_object* v_00_u03b5_4453_, lean_object* v_inst_4454_, lean_object* v_x_4455_, lean_object* v_y_4456_, lean_object* v_prio_4457_, lean_object* v_a_4458_){
_start:
{
lean_object* v_res_4459_; 
v_res_4459_ = l_Std_Async_EAsync_race(v_00_u03b1_4452_, v_00_u03b5_4453_, v_inst_4454_, v_x_4455_, v_y_4456_, v_prio_4457_);
lean_dec(v_inst_4454_);
return v_res_4459_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1(lean_object* v_prio_4460_, lean_object* v___f_4461_, lean_object* v_x_4462_){
_start:
{
lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; uint8_t v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; 
v___x_4464_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4464_, 0, lean_box(0));
lean_closure_set(v___x_4464_, 1, v_x_4462_);
v___x_4465_ = lean_io_as_task(v___x_4464_, v_prio_4460_);
v___x_4466_ = lean_unsigned_to_nat(0u);
v___x_4467_ = 1;
v___x_4468_ = lean_task_bind(v___x_4465_, v___f_4461_, v___x_4466_, v___x_4467_);
v___x_4469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4469_, 0, v___x_4468_);
v___x_4470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4470_, 0, v___x_4469_);
return v___x_4470_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object* v_prio_4471_, lean_object* v___f_4472_, lean_object* v_x_4473_, lean_object* v___y_4474_){
_start:
{
lean_object* v_res_4475_; 
v_res_4475_ = l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1(v_prio_4471_, v___f_4472_, v_x_4473_);
return v_res_4475_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0(lean_object* v___y_4476_){
_start:
{
lean_object* v___x_4478_; 
v___x_4478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4478_, 0, v___y_4476_);
return v___x_4478_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object* v___y_4479_, lean_object* v___y_4480_){
_start:
{
lean_object* v_res_4481_; 
v_res_4481_ = l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0(v___y_4479_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2(lean_object* v___x_4482_, lean_object* v___f_4483_, lean_object* v_x_4484_){
_start:
{
if (lean_ptr_tag(v_x_4484_) == 0)
{
lean_object* v_a_4486_; lean_object* v___x_4488_; uint8_t v_isShared_4489_; uint8_t v_isSharedCheck_4494_; 
lean_dec_ref(v___f_4483_);
lean_dec_ref(v___x_4482_);
v_a_4486_ = lean_ctor_get(v_x_4484_, 0);
v_isSharedCheck_4494_ = !lean_is_exclusive(v_x_4484_);
if (v_isSharedCheck_4494_ == 0)
{
v___x_4488_ = v_x_4484_;
v_isShared_4489_ = v_isSharedCheck_4494_;
goto v_resetjp_4487_;
}
else
{
lean_inc(v_a_4486_);
lean_dec(v_x_4484_);
v___x_4488_ = lean_box(0);
v_isShared_4489_ = v_isSharedCheck_4494_;
goto v_resetjp_4487_;
}
v_resetjp_4487_:
{
lean_object* v___x_4491_; 
if (v_isShared_4489_ == 0)
{
v___x_4491_ = v___x_4488_;
goto v_reusejp_4490_;
}
else
{
lean_object* v_reuseFailAlloc_4493_; 
v_reuseFailAlloc_4493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4493_, 0, v_a_4486_);
v___x_4491_ = v_reuseFailAlloc_4493_;
goto v_reusejp_4490_;
}
v_reusejp_4490_:
{
lean_object* v___x_4492_; 
v___x_4492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4492_, 0, v___x_4491_);
return v___x_4492_;
}
}
}
else
{
lean_object* v_a_4495_; size_t v_sz_4496_; size_t v___x_4497_; lean_object* v___x_187__overap_4498_; lean_object* v___x_4499_; 
v_a_4495_ = lean_ctor_get(v_x_4484_, 0);
lean_inc(v_a_4495_);
lean_dec_ref_known(v_x_4484_, 1);
v_sz_4496_ = lean_array_size(v_a_4495_);
v___x_4497_ = ((size_t)0ULL);
v___x_187__overap_4498_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_4482_, v___f_4483_, v_sz_4496_, v___x_4497_, v_a_4495_);
v___x_4499_ = lean_apply_1(v___x_187__overap_4498_, lean_box(0));
return v___x_4499_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2___boxed(lean_object* v___x_4500_, lean_object* v___f_4501_, lean_object* v_x_4502_, lean_object* v___y_4503_){
_start:
{
lean_object* v_res_4504_; 
v_res_4504_ = l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2(v___x_4500_, v___f_4501_, v_x_4502_);
return v_res_4504_;
}
}
static lean_object* _init_l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1(void){
_start:
{
lean_object* v___f_4506_; lean_object* v___x_4507_; lean_object* v___f_4508_; 
v___f_4506_ = ((lean_object*)(l_Std_Async_EAsync_concurrentlyAll___redArg___closed__0));
v___x_4507_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_4508_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4508_, 0, v___x_4507_);
lean_closure_set(v___f_4508_, 1, v___f_4506_);
return v___f_4508_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg(lean_object* v_xs_4509_, lean_object* v_prio_4510_){
_start:
{
lean_object* v___f_4512_; lean_object* v___f_4513_; lean_object* v___x_4514_; lean_object* v___f_4515_; lean_object* v___x_4516_; uint8_t v___x_4517_; size_t v_sz_4518_; size_t v___x_4519_; lean_object* v___x_112__overap_4520_; lean_object* v___x_4521_; lean_object* v___x_4522_; 
v___f_4512_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4513_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4513_, 0, v_prio_4510_);
lean_closure_set(v___f_4513_, 1, v___f_4512_);
v___x_4514_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_4515_ = lean_obj_once(&l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1, &l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1_once, _init_l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1);
v___x_4516_ = lean_unsigned_to_nat(0u);
v___x_4517_ = 0;
v_sz_4518_ = lean_array_size(v_xs_4509_);
v___x_4519_ = ((size_t)0ULL);
v___x_112__overap_4520_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_4514_, v___f_4513_, v_sz_4518_, v___x_4519_, v_xs_4509_);
v___x_4521_ = lean_apply_1(v___x_112__overap_4520_, lean_box(0));
v___x_4522_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4516_, v___x_4517_, v___x_4521_, v___f_4515_);
return v___x_4522_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___boxed(lean_object* v_xs_4523_, lean_object* v_prio_4524_, lean_object* v_a_4525_){
_start:
{
lean_object* v_res_4526_; 
v_res_4526_ = l_Std_Async_EAsync_concurrentlyAll___redArg(v_xs_4523_, v_prio_4524_);
return v_res_4526_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll(lean_object* v_00_u03b5_4527_, lean_object* v_00_u03b1_4528_, lean_object* v_xs_4529_, lean_object* v_prio_4530_){
_start:
{
lean_object* v___f_4532_; lean_object* v___f_4533_; lean_object* v___x_4534_; lean_object* v___f_4535_; lean_object* v___x_4536_; uint8_t v___x_4537_; size_t v_sz_4538_; size_t v___x_4539_; lean_object* v___x_153__overap_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; 
v___f_4532_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4533_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4533_, 0, v_prio_4530_);
lean_closure_set(v___f_4533_, 1, v___f_4532_);
v___x_4534_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_4535_ = lean_obj_once(&l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1, &l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1_once, _init_l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1);
v___x_4536_ = lean_unsigned_to_nat(0u);
v___x_4537_ = 0;
v_sz_4538_ = lean_array_size(v_xs_4529_);
v___x_4539_ = ((size_t)0ULL);
v___x_153__overap_4540_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_4534_, v___f_4533_, v_sz_4538_, v___x_4539_, v_xs_4529_);
v___x_4541_ = lean_apply_1(v___x_153__overap_4540_, lean_box(0));
v___x_4542_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4536_, v___x_4537_, v___x_4541_, v___f_4535_);
return v___x_4542_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___boxed(lean_object* v_00_u03b5_4543_, lean_object* v_00_u03b1_4544_, lean_object* v_xs_4545_, lean_object* v_prio_4546_, lean_object* v_a_4547_){
_start:
{
lean_object* v_res_4548_; 
v_res_4548_ = l_Std_Async_EAsync_concurrentlyAll(v_00_u03b5_4543_, v_00_u03b1_4544_, v_xs_4545_, v_prio_4546_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__3(lean_object* v_a_4549_, lean_object* v___f_4550_, lean_object* v___f_4551_, lean_object* v_____r_4552_){
_start:
{
lean_object* v___x_4554_; lean_object* v___x_4555_; uint8_t v___x_4556_; uint8_t v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; 
v___x_4554_ = l_IO_Promise_result_x21___redArg(v_a_4549_);
v___x_4555_ = lean_unsigned_to_nat(0u);
v___x_4556_ = 0;
v___x_4557_ = 1;
v___x_4558_ = lean_task_map(v___f_4550_, v___x_4554_, v___x_4555_, v___x_4557_);
v___x_4559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
v___x_4560_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4555_, v___x_4556_, v___x_4559_, v___f_4551_);
return v___x_4560_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__3___boxed(lean_object* v_a_4561_, lean_object* v___f_4562_, lean_object* v___f_4563_, lean_object* v_____r_4564_, lean_object* v___y_4565_){
_start:
{
lean_object* v_res_4566_; 
v_res_4566_ = l_Std_Async_EAsync_raceAll___redArg___lam__3(v_a_4561_, v___f_4562_, v___f_4563_, v_____r_4564_);
lean_dec(v_a_4561_);
return v_res_4566_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__0(lean_object* v___f_4567_, lean_object* v_x_4568_){
_start:
{
if (lean_ptr_tag(v_x_4568_) == 0)
{
lean_object* v_a_4570_; lean_object* v___x_4572_; uint8_t v_isShared_4573_; uint8_t v_isSharedCheck_4578_; 
lean_dec_ref(v___f_4567_);
v_a_4570_ = lean_ctor_get(v_x_4568_, 0);
v_isSharedCheck_4578_ = !lean_is_exclusive(v_x_4568_);
if (v_isSharedCheck_4578_ == 0)
{
v___x_4572_ = v_x_4568_;
v_isShared_4573_ = v_isSharedCheck_4578_;
goto v_resetjp_4571_;
}
else
{
lean_inc(v_a_4570_);
lean_dec(v_x_4568_);
v___x_4572_ = lean_box(0);
v_isShared_4573_ = v_isSharedCheck_4578_;
goto v_resetjp_4571_;
}
v_resetjp_4571_:
{
lean_object* v___x_4575_; 
if (v_isShared_4573_ == 0)
{
v___x_4575_ = v___x_4572_;
goto v_reusejp_4574_;
}
else
{
lean_object* v_reuseFailAlloc_4577_; 
v_reuseFailAlloc_4577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4577_, 0, v_a_4570_);
v___x_4575_ = v_reuseFailAlloc_4577_;
goto v_reusejp_4574_;
}
v_reusejp_4574_:
{
lean_object* v___x_4576_; 
v___x_4576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4576_, 0, v___x_4575_);
return v___x_4576_;
}
}
}
else
{
lean_object* v_a_4579_; lean_object* v___x_4580_; 
v_a_4579_ = lean_ctor_get(v_x_4568_, 0);
lean_inc(v_a_4579_);
lean_dec_ref_known(v_x_4568_, 1);
v___x_4580_ = lean_apply_2(v___f_4567_, v_a_4579_, lean_box(0));
return v___x_4580_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__0___boxed(lean_object* v___f_4581_, lean_object* v_x_4582_, lean_object* v___y_4583_){
_start:
{
lean_object* v_res_4584_; 
v_res_4584_ = l_Std_Async_EAsync_raceAll___redArg___lam__0(v___f_4581_, v_x_4582_);
return v_res_4584_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__1(lean_object* v___f_4585_, lean_object* v_onEmpty_4586_, lean_object* v___f_4587_, lean_object* v_x_4588_){
_start:
{
if (lean_ptr_tag(v_x_4588_) == 0)
{
lean_object* v_a_4590_; lean_object* v___x_4592_; uint8_t v_isShared_4593_; uint8_t v_isSharedCheck_4598_; 
lean_dec_ref(v___f_4587_);
lean_dec(v_onEmpty_4586_);
lean_dec_ref(v___f_4585_);
v_a_4590_ = lean_ctor_get(v_x_4588_, 0);
v_isSharedCheck_4598_ = !lean_is_exclusive(v_x_4588_);
if (v_isSharedCheck_4598_ == 0)
{
v___x_4592_ = v_x_4588_;
v_isShared_4593_ = v_isSharedCheck_4598_;
goto v_resetjp_4591_;
}
else
{
lean_inc(v_a_4590_);
lean_dec(v_x_4588_);
v___x_4592_ = lean_box(0);
v_isShared_4593_ = v_isSharedCheck_4598_;
goto v_resetjp_4591_;
}
v_resetjp_4591_:
{
lean_object* v___x_4595_; 
if (v_isShared_4593_ == 0)
{
v___x_4595_ = v___x_4592_;
goto v_reusejp_4594_;
}
else
{
lean_object* v_reuseFailAlloc_4597_; 
v_reuseFailAlloc_4597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4597_, 0, v_a_4590_);
v___x_4595_ = v_reuseFailAlloc_4597_;
goto v_reusejp_4594_;
}
v_reusejp_4594_:
{
lean_object* v___x_4596_; 
v___x_4596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4596_, 0, v___x_4595_);
return v___x_4596_;
}
}
}
else
{
lean_object* v_a_4599_; lean_object* v___x_4601_; uint8_t v_isShared_4602_; uint8_t v_isSharedCheck_4613_; 
v_a_4599_ = lean_ctor_get(v_x_4588_, 0);
v_isSharedCheck_4613_ = !lean_is_exclusive(v_x_4588_);
if (v_isSharedCheck_4613_ == 0)
{
v___x_4601_ = v_x_4588_;
v_isShared_4602_ = v_isSharedCheck_4613_;
goto v_resetjp_4600_;
}
else
{
lean_inc(v_a_4599_);
lean_dec(v_x_4588_);
v___x_4601_ = lean_box(0);
v_isShared_4602_ = v_isSharedCheck_4613_;
goto v_resetjp_4600_;
}
v_resetjp_4600_:
{
uint8_t v___x_4603_; 
v___x_4603_ = lean_unbox(v_a_4599_);
lean_dec(v_a_4599_);
if (v___x_4603_ == 0)
{
lean_object* v___x_4604_; lean_object* v___x_4605_; 
lean_del_object(v___x_4601_);
lean_dec_ref(v___f_4587_);
lean_dec(v_onEmpty_4586_);
v___x_4604_ = lean_box(0);
v___x_4605_ = lean_apply_2(v___f_4585_, v___x_4604_, lean_box(0));
return v___x_4605_;
}
else
{
lean_object* v___x_4606_; uint8_t v___x_4607_; lean_object* v___x_4609_; 
lean_dec_ref(v___f_4585_);
v___x_4606_ = lean_unsigned_to_nat(0u);
v___x_4607_ = 0;
if (v_isShared_4602_ == 0)
{
lean_ctor_set_tag(v___x_4601_, 0);
lean_ctor_set(v___x_4601_, 0, v_onEmpty_4586_);
v___x_4609_ = v___x_4601_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4612_; 
v_reuseFailAlloc_4612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4612_, 0, v_onEmpty_4586_);
v___x_4609_ = v_reuseFailAlloc_4612_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
lean_object* v___x_4610_; lean_object* v___x_4611_; 
v___x_4610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4610_, 0, v___x_4609_);
v___x_4611_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4606_, v___x_4607_, v___x_4610_, v___f_4587_);
return v___x_4611_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__1___boxed(lean_object* v___f_4614_, lean_object* v_onEmpty_4615_, lean_object* v___f_4616_, lean_object* v_x_4617_, lean_object* v___y_4618_){
_start:
{
lean_object* v_res_4619_; 
v_res_4619_ = l_Std_Async_EAsync_raceAll___redArg___lam__1(v___f_4614_, v_onEmpty_4615_, v___f_4616_, v_x_4617_);
return v_res_4619_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__4(lean_object* v___f_4620_, lean_object* v___f_4621_, uint8_t v___x_4622_, lean_object* v_x_4623_){
_start:
{
if (lean_ptr_tag(v_x_4623_) == 0)
{
lean_object* v_a_4625_; lean_object* v___x_4627_; uint8_t v_isShared_4628_; uint8_t v_isSharedCheck_4633_; 
lean_dec_ref(v___f_4621_);
lean_dec(v___f_4620_);
v_a_4625_ = lean_ctor_get(v_x_4623_, 0);
v_isSharedCheck_4633_ = !lean_is_exclusive(v_x_4623_);
if (v_isSharedCheck_4633_ == 0)
{
v___x_4627_ = v_x_4623_;
v_isShared_4628_ = v_isSharedCheck_4633_;
goto v_resetjp_4626_;
}
else
{
lean_inc(v_a_4625_);
lean_dec(v_x_4623_);
v___x_4627_ = lean_box(0);
v_isShared_4628_ = v_isSharedCheck_4633_;
goto v_resetjp_4626_;
}
v_resetjp_4626_:
{
lean_object* v___x_4630_; 
if (v_isShared_4628_ == 0)
{
v___x_4630_ = v___x_4627_;
goto v_reusejp_4629_;
}
else
{
lean_object* v_reuseFailAlloc_4632_; 
v_reuseFailAlloc_4632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4632_, 0, v_a_4625_);
v___x_4630_ = v_reuseFailAlloc_4632_;
goto v_reusejp_4629_;
}
v_reusejp_4629_:
{
lean_object* v___x_4631_; 
v___x_4631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4631_, 0, v___x_4630_);
return v___x_4631_;
}
}
}
else
{
lean_object* v_a_4634_; lean_object* v___x_4636_; uint8_t v_isShared_4637_; uint8_t v_isSharedCheck_4646_; 
v_a_4634_ = lean_ctor_get(v_x_4623_, 0);
v_isSharedCheck_4646_ = !lean_is_exclusive(v_x_4623_);
if (v_isSharedCheck_4646_ == 0)
{
v___x_4636_ = v_x_4623_;
v_isShared_4637_ = v_isSharedCheck_4646_;
goto v_resetjp_4635_;
}
else
{
lean_inc(v_a_4634_);
lean_dec(v_x_4623_);
v___x_4636_ = lean_box(0);
v_isShared_4637_ = v_isSharedCheck_4646_;
goto v_resetjp_4635_;
}
v_resetjp_4635_:
{
lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4643_; 
v___x_4638_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_4638_, 0, lean_box(0));
lean_closure_set(v___x_4638_, 1, lean_box(0));
lean_closure_set(v___x_4638_, 2, v___f_4620_);
lean_closure_set(v___x_4638_, 3, lean_box(0));
v___x_4639_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4639_, 0, lean_box(0));
lean_closure_set(v___x_4639_, 1, lean_box(0));
lean_closure_set(v___x_4639_, 2, lean_box(0));
lean_closure_set(v___x_4639_, 3, v___x_4638_);
lean_closure_set(v___x_4639_, 4, v___f_4621_);
v___x_4640_ = lean_unsigned_to_nat(0u);
v___x_4641_ = l_BaseIO_chainTask___redArg(v_a_4634_, v___x_4639_, v___x_4640_, v___x_4622_);
if (v_isShared_4637_ == 0)
{
lean_ctor_set(v___x_4636_, 0, v___x_4641_);
v___x_4643_ = v___x_4636_;
goto v_reusejp_4642_;
}
else
{
lean_object* v_reuseFailAlloc_4645_; 
v_reuseFailAlloc_4645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4645_, 0, v___x_4641_);
v___x_4643_ = v_reuseFailAlloc_4645_;
goto v_reusejp_4642_;
}
v_reusejp_4642_:
{
lean_object* v___x_4644_; 
v___x_4644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4644_, 0, v___x_4643_);
return v___x_4644_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__4___boxed(lean_object* v___f_4647_, lean_object* v___f_4648_, lean_object* v___x_4649_, lean_object* v_x_4650_, lean_object* v___y_4651_){
_start:
{
uint8_t v___x_1891__boxed_4652_; lean_object* v_res_4653_; 
v___x_1891__boxed_4652_ = lean_unbox(v___x_4649_);
v_res_4653_ = l_Std_Async_EAsync_raceAll___redArg___lam__4(v___f_4647_, v___f_4648_, v___x_1891__boxed_4652_, v_x_4650_);
return v_res_4653_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__2(lean_object* v_x_4654_, lean_object* v_prio_4655_, lean_object* v___f_4656_, uint8_t v___x_4657_, lean_object* v___f_4658_, lean_object* v_x_4659_){
_start:
{
if (lean_ptr_tag(v_x_4659_) == 0)
{
lean_object* v___x_4661_; 
lean_dec_ref(v___f_4658_);
lean_dec_ref(v___f_4656_);
lean_dec(v_prio_4655_);
lean_dec_ref(v_x_4654_);
v___x_4661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4661_, 0, v_x_4659_);
return v___x_4661_;
}
else
{
lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4675_; 
v_isSharedCheck_4675_ = !lean_is_exclusive(v_x_4659_);
if (v_isSharedCheck_4675_ == 0)
{
lean_object* v_unused_4676_; 
v_unused_4676_ = lean_ctor_get(v_x_4659_, 0);
lean_dec(v_unused_4676_);
v___x_4663_ = v_x_4659_;
v_isShared_4664_ = v_isSharedCheck_4675_;
goto v_resetjp_4662_;
}
else
{
lean_dec(v_x_4659_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4675_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; uint8_t v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4671_; 
v___x_4665_ = lean_unsigned_to_nat(0u);
v___x_4666_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4666_, 0, lean_box(0));
lean_closure_set(v___x_4666_, 1, v_x_4654_);
v___x_4667_ = lean_io_as_task(v___x_4666_, v_prio_4655_);
v___x_4668_ = 1;
v___x_4669_ = lean_task_bind(v___x_4667_, v___f_4656_, v___x_4665_, v___x_4668_);
if (v_isShared_4664_ == 0)
{
lean_ctor_set(v___x_4663_, 0, v___x_4669_);
v___x_4671_ = v___x_4663_;
goto v_reusejp_4670_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v___x_4669_);
v___x_4671_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4670_;
}
v_reusejp_4670_:
{
lean_object* v___x_4672_; lean_object* v___x_4673_; 
v___x_4672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4672_, 0, v___x_4671_);
v___x_4673_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4665_, v___x_4657_, v___x_4672_, v___f_4658_);
return v___x_4673_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__2___boxed(lean_object* v_x_4677_, lean_object* v_prio_4678_, lean_object* v___f_4679_, lean_object* v___x_4680_, lean_object* v___f_4681_, lean_object* v_x_4682_, lean_object* v___y_4683_){
_start:
{
uint8_t v___x_1949__boxed_4684_; lean_object* v_res_4685_; 
v___x_1949__boxed_4684_ = lean_unbox(v___x_4680_);
v_res_4685_ = l_Std_Async_EAsync_raceAll___redArg___lam__2(v_x_4677_, v_prio_4678_, v___f_4679_, v___x_1949__boxed_4684_, v___f_4681_, v_x_4682_);
return v_res_4685_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5(lean_object* v___f_4690_, lean_object* v___f_4691_, lean_object* v_prio_4692_, lean_object* v___f_4693_, lean_object* v_a_4694_, lean_object* v_x_4695_){
_start:
{
uint8_t v___x_4697_; lean_object* v___x_4698_; lean_object* v___f_4699_; lean_object* v___x_4700_; lean_object* v___f_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; 
v___x_4697_ = 0;
v___x_4698_ = lean_box(v___x_4697_);
v___f_4699_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_4699_, 0, v___f_4690_);
lean_closure_set(v___f_4699_, 1, v___f_4691_);
lean_closure_set(v___f_4699_, 2, v___x_4698_);
v___x_4700_ = lean_box(v___x_4697_);
v___f_4701_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_4701_, 0, v_x_4695_);
lean_closure_set(v___f_4701_, 1, v_prio_4692_);
lean_closure_set(v___f_4701_, 2, v___f_4693_);
lean_closure_set(v___f_4701_, 3, v___x_4700_);
lean_closure_set(v___f_4701_, 4, v___f_4699_);
v___x_4702_ = lean_unsigned_to_nat(0u);
v___x_4703_ = lean_box(v___x_4697_);
v___x_4704_ = lean_st_ref_swap(v_a_4694_, v___x_4703_);
lean_dec(v___x_4704_);
v___x_4705_ = ((lean_object*)(l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__1));
v___x_4706_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4702_, v___x_4697_, v___x_4705_, v___f_4701_);
return v___x_4706_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5___boxed(lean_object* v___f_4707_, lean_object* v___f_4708_, lean_object* v_prio_4709_, lean_object* v___f_4710_, lean_object* v_a_4711_, lean_object* v_x_4712_, lean_object* v___y_4713_){
_start:
{
lean_object* v_res_4714_; 
v_res_4714_ = l_Std_Async_EAsync_raceAll___redArg___lam__5(v___f_4707_, v___f_4708_, v_prio_4709_, v___f_4710_, v_a_4711_, v_x_4712_);
lean_dec(v_a_4711_);
return v_res_4714_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__6(lean_object* v_a_4715_, lean_object* v___f_4716_, lean_object* v_x_4717_){
_start:
{
if (lean_ptr_tag(v_x_4717_) == 0)
{
lean_object* v_a_4719_; lean_object* v___x_4721_; uint8_t v_isShared_4722_; uint8_t v_isSharedCheck_4727_; 
lean_dec_ref(v___f_4716_);
v_a_4719_ = lean_ctor_get(v_x_4717_, 0);
v_isSharedCheck_4727_ = !lean_is_exclusive(v_x_4717_);
if (v_isSharedCheck_4727_ == 0)
{
v___x_4721_ = v_x_4717_;
v_isShared_4722_ = v_isSharedCheck_4727_;
goto v_resetjp_4720_;
}
else
{
lean_inc(v_a_4719_);
lean_dec(v_x_4717_);
v___x_4721_ = lean_box(0);
v_isShared_4722_ = v_isSharedCheck_4727_;
goto v_resetjp_4720_;
}
v_resetjp_4720_:
{
lean_object* v___x_4724_; 
if (v_isShared_4722_ == 0)
{
v___x_4724_ = v___x_4721_;
goto v_reusejp_4723_;
}
else
{
lean_object* v_reuseFailAlloc_4726_; 
v_reuseFailAlloc_4726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4726_, 0, v_a_4719_);
v___x_4724_ = v_reuseFailAlloc_4726_;
goto v_reusejp_4723_;
}
v_reusejp_4723_:
{
lean_object* v___x_4725_; 
v___x_4725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4725_, 0, v___x_4724_);
return v___x_4725_;
}
}
}
else
{
lean_object* v___x_4729_; uint8_t v_isShared_4730_; uint8_t v_isSharedCheck_4739_; 
v_isSharedCheck_4739_ = !lean_is_exclusive(v_x_4717_);
if (v_isSharedCheck_4739_ == 0)
{
lean_object* v_unused_4740_; 
v_unused_4740_ = lean_ctor_get(v_x_4717_, 0);
lean_dec(v_unused_4740_);
v___x_4729_ = v_x_4717_;
v_isShared_4730_ = v_isSharedCheck_4739_;
goto v_resetjp_4728_;
}
else
{
lean_dec(v_x_4717_);
v___x_4729_ = lean_box(0);
v_isShared_4730_ = v_isSharedCheck_4739_;
goto v_resetjp_4728_;
}
v_resetjp_4728_:
{
lean_object* v___x_4731_; uint8_t v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4735_; 
v___x_4731_ = lean_unsigned_to_nat(0u);
v___x_4732_ = 0;
v___x_4733_ = lean_st_ref_get(v_a_4715_);
if (v_isShared_4730_ == 0)
{
lean_ctor_set(v___x_4729_, 0, v___x_4733_);
v___x_4735_ = v___x_4729_;
goto v_reusejp_4734_;
}
else
{
lean_object* v_reuseFailAlloc_4738_; 
v_reuseFailAlloc_4738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4738_, 0, v___x_4733_);
v___x_4735_ = v_reuseFailAlloc_4738_;
goto v_reusejp_4734_;
}
v_reusejp_4734_:
{
lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4736_, 0, v___x_4735_);
v___x_4737_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4731_, v___x_4732_, v___x_4736_, v___f_4716_);
return v___x_4737_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__6___boxed(lean_object* v_a_4741_, lean_object* v___f_4742_, lean_object* v_x_4743_, lean_object* v___y_4744_){
_start:
{
lean_object* v_res_4745_; 
v_res_4745_ = l_Std_Async_EAsync_raceAll___redArg___lam__6(v_a_4741_, v___f_4742_, v_x_4743_);
lean_dec(v_a_4741_);
return v_res_4745_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__7(lean_object* v___f_4746_, lean_object* v___f_4747_, lean_object* v_prio_4748_, lean_object* v___f_4749_, lean_object* v___f_4750_, lean_object* v_inst_4751_, lean_object* v_xs_4752_, lean_object* v_x_4753_){
_start:
{
if (lean_ptr_tag(v_x_4753_) == 0)
{
lean_object* v_a_4755_; lean_object* v___x_4757_; uint8_t v_isShared_4758_; uint8_t v_isSharedCheck_4763_; 
lean_dec(v_xs_4752_);
lean_dec_ref(v_inst_4751_);
lean_dec_ref(v___f_4750_);
lean_dec_ref(v___f_4749_);
lean_dec(v_prio_4748_);
lean_dec_ref(v___f_4747_);
lean_dec(v___f_4746_);
v_a_4755_ = lean_ctor_get(v_x_4753_, 0);
v_isSharedCheck_4763_ = !lean_is_exclusive(v_x_4753_);
if (v_isSharedCheck_4763_ == 0)
{
v___x_4757_ = v_x_4753_;
v_isShared_4758_ = v_isSharedCheck_4763_;
goto v_resetjp_4756_;
}
else
{
lean_inc(v_a_4755_);
lean_dec(v_x_4753_);
v___x_4757_ = lean_box(0);
v_isShared_4758_ = v_isSharedCheck_4763_;
goto v_resetjp_4756_;
}
v_resetjp_4756_:
{
lean_object* v___x_4760_; 
if (v_isShared_4758_ == 0)
{
v___x_4760_ = v___x_4757_;
goto v_reusejp_4759_;
}
else
{
lean_object* v_reuseFailAlloc_4762_; 
v_reuseFailAlloc_4762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4762_, 0, v_a_4755_);
v___x_4760_ = v_reuseFailAlloc_4762_;
goto v_reusejp_4759_;
}
v_reusejp_4759_:
{
lean_object* v___x_4761_; 
v___x_4761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4761_, 0, v___x_4760_);
return v___x_4761_;
}
}
}
else
{
lean_object* v_a_4764_; lean_object* v___f_4765_; lean_object* v___f_4766_; lean_object* v___x_4767_; uint8_t v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; 
v_a_4764_ = lean_ctor_get(v_x_4753_, 0);
lean_inc_n(v_a_4764_, 2);
lean_dec_ref_known(v_x_4753_, 1);
v___f_4765_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__5___boxed), 7, 5);
lean_closure_set(v___f_4765_, 0, v___f_4746_);
lean_closure_set(v___f_4765_, 1, v___f_4747_);
lean_closure_set(v___f_4765_, 2, v_prio_4748_);
lean_closure_set(v___f_4765_, 3, v___f_4749_);
lean_closure_set(v___f_4765_, 4, v_a_4764_);
v___f_4766_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_4766_, 0, v_a_4764_);
lean_closure_set(v___f_4766_, 1, v___f_4750_);
v___x_4767_ = lean_unsigned_to_nat(0u);
v___x_4768_ = 0;
v___x_4769_ = lean_apply_3(v_inst_4751_, v_xs_4752_, v___f_4765_, lean_box(0));
v___x_4770_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4767_, v___x_4768_, v___x_4769_, v___f_4766_);
return v___x_4770_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__7___boxed(lean_object* v___f_4771_, lean_object* v___f_4772_, lean_object* v_prio_4773_, lean_object* v___f_4774_, lean_object* v___f_4775_, lean_object* v_inst_4776_, lean_object* v_xs_4777_, lean_object* v_x_4778_, lean_object* v___y_4779_){
_start:
{
lean_object* v_res_4780_; 
v_res_4780_ = l_Std_Async_EAsync_raceAll___redArg___lam__7(v___f_4771_, v___f_4772_, v_prio_4773_, v___f_4774_, v___f_4775_, v_inst_4776_, v_xs_4777_, v_x_4778_);
return v_res_4780_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__8(lean_object* v___f_4781_, lean_object* v___f_4782_, lean_object* v_onEmpty_4783_, lean_object* v___f_4784_, lean_object* v_prio_4785_, lean_object* v___f_4786_, lean_object* v_inst_4787_, lean_object* v_xs_4788_, lean_object* v_x_4789_){
_start:
{
if (lean_ptr_tag(v_x_4789_) == 0)
{
lean_object* v_a_4791_; lean_object* v___x_4793_; uint8_t v_isShared_4794_; uint8_t v_isSharedCheck_4799_; 
lean_dec(v_xs_4788_);
lean_dec_ref(v_inst_4787_);
lean_dec_ref(v___f_4786_);
lean_dec(v_prio_4785_);
lean_dec(v___f_4784_);
lean_dec(v_onEmpty_4783_);
lean_dec_ref(v___f_4782_);
lean_dec_ref(v___f_4781_);
v_a_4791_ = lean_ctor_get(v_x_4789_, 0);
v_isSharedCheck_4799_ = !lean_is_exclusive(v_x_4789_);
if (v_isSharedCheck_4799_ == 0)
{
v___x_4793_ = v_x_4789_;
v_isShared_4794_ = v_isSharedCheck_4799_;
goto v_resetjp_4792_;
}
else
{
lean_inc(v_a_4791_);
lean_dec(v_x_4789_);
v___x_4793_ = lean_box(0);
v_isShared_4794_ = v_isSharedCheck_4799_;
goto v_resetjp_4792_;
}
v_resetjp_4792_:
{
lean_object* v___x_4796_; 
if (v_isShared_4794_ == 0)
{
v___x_4796_ = v___x_4793_;
goto v_reusejp_4795_;
}
else
{
lean_object* v_reuseFailAlloc_4798_; 
v_reuseFailAlloc_4798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4798_, 0, v_a_4791_);
v___x_4796_ = v_reuseFailAlloc_4798_;
goto v_reusejp_4795_;
}
v_reusejp_4795_:
{
lean_object* v___x_4797_; 
v___x_4797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4797_, 0, v___x_4796_);
return v___x_4797_;
}
}
}
else
{
lean_object* v_a_4800_; lean_object* v___x_4802_; uint8_t v_isShared_4803_; uint8_t v_isSharedCheck_4819_; 
v_a_4800_ = lean_ctor_get(v_x_4789_, 0);
v_isSharedCheck_4819_ = !lean_is_exclusive(v_x_4789_);
if (v_isSharedCheck_4819_ == 0)
{
v___x_4802_ = v_x_4789_;
v_isShared_4803_ = v_isSharedCheck_4819_;
goto v_resetjp_4801_;
}
else
{
lean_inc(v_a_4800_);
lean_dec(v_x_4789_);
v___x_4802_ = lean_box(0);
v_isShared_4803_ = v_isSharedCheck_4819_;
goto v_resetjp_4801_;
}
v_resetjp_4801_:
{
lean_object* v___f_4804_; lean_object* v___f_4805_; lean_object* v___f_4806_; lean_object* v___f_4807_; lean_object* v___f_4808_; uint8_t v___x_4809_; lean_object* v___x_4810_; uint8_t v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4815_; 
lean_inc(v_a_4800_);
v___f_4804_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_4804_, 0, v_a_4800_);
lean_closure_set(v___f_4804_, 1, v___f_4781_);
lean_closure_set(v___f_4804_, 2, v___f_4782_);
lean_inc_ref(v___f_4804_);
v___f_4805_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4805_, 0, v___f_4804_);
v___f_4806_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4806_, 0, v___f_4804_);
lean_closure_set(v___f_4806_, 1, v_onEmpty_4783_);
lean_closure_set(v___f_4806_, 2, v___f_4805_);
v___f_4807_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_4807_, 0, v_a_4800_);
v___f_4808_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_4808_, 0, v___f_4784_);
lean_closure_set(v___f_4808_, 1, v___f_4807_);
lean_closure_set(v___f_4808_, 2, v_prio_4785_);
lean_closure_set(v___f_4808_, 3, v___f_4786_);
lean_closure_set(v___f_4808_, 4, v___f_4806_);
lean_closure_set(v___f_4808_, 5, v_inst_4787_);
lean_closure_set(v___f_4808_, 6, v_xs_4788_);
v___x_4809_ = 1;
v___x_4810_ = lean_unsigned_to_nat(0u);
v___x_4811_ = 0;
v___x_4812_ = lean_box(v___x_4809_);
v___x_4813_ = lean_st_mk_ref(v___x_4812_);
if (v_isShared_4803_ == 0)
{
lean_ctor_set(v___x_4802_, 0, v___x_4813_);
v___x_4815_ = v___x_4802_;
goto v_reusejp_4814_;
}
else
{
lean_object* v_reuseFailAlloc_4818_; 
v_reuseFailAlloc_4818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4818_, 0, v___x_4813_);
v___x_4815_ = v_reuseFailAlloc_4818_;
goto v_reusejp_4814_;
}
v_reusejp_4814_:
{
lean_object* v___x_4816_; lean_object* v___x_4817_; 
v___x_4816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4816_, 0, v___x_4815_);
v___x_4817_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4810_, v___x_4811_, v___x_4816_, v___f_4808_);
return v___x_4817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__8___boxed(lean_object* v___f_4820_, lean_object* v___f_4821_, lean_object* v_onEmpty_4822_, lean_object* v___f_4823_, lean_object* v_prio_4824_, lean_object* v___f_4825_, lean_object* v_inst_4826_, lean_object* v_xs_4827_, lean_object* v_x_4828_, lean_object* v___y_4829_){
_start:
{
lean_object* v_res_4830_; 
v_res_4830_ = l_Std_Async_EAsync_raceAll___redArg___lam__8(v___f_4820_, v___f_4821_, v_onEmpty_4822_, v___f_4823_, v_prio_4824_, v___f_4825_, v_inst_4826_, v_xs_4827_, v_x_4828_);
return v_res_4830_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg(lean_object* v_inst_4831_, lean_object* v_xs_4832_, lean_object* v_onEmpty_4833_, lean_object* v_prio_4834_){
_start:
{
lean_object* v___f_4836_; lean_object* v___f_4837_; lean_object* v___f_4838_; lean_object* v___f_4839_; lean_object* v___f_4840_; lean_object* v___x_4841_; uint8_t v___x_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; 
v___f_4836_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4837_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4838_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4839_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4840_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_4840_, 0, v___f_4838_);
lean_closure_set(v___f_4840_, 1, v___f_4837_);
lean_closure_set(v___f_4840_, 2, v_onEmpty_4833_);
lean_closure_set(v___f_4840_, 3, v___f_4839_);
lean_closure_set(v___f_4840_, 4, v_prio_4834_);
lean_closure_set(v___f_4840_, 5, v___f_4836_);
lean_closure_set(v___f_4840_, 6, v_inst_4831_);
lean_closure_set(v___f_4840_, 7, v_xs_4832_);
v___x_4841_ = lean_unsigned_to_nat(0u);
v___x_4842_ = 0;
v___x_4843_ = lean_io_promise_new();
v___x_4844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4844_, 0, v___x_4843_);
v___x_4845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4845_, 0, v___x_4844_);
v___x_4846_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4841_, v___x_4842_, v___x_4845_, v___f_4840_);
return v___x_4846_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___boxed(lean_object* v_inst_4847_, lean_object* v_xs_4848_, lean_object* v_onEmpty_4849_, lean_object* v_prio_4850_, lean_object* v_a_4851_){
_start:
{
lean_object* v_res_4852_; 
v_res_4852_ = l_Std_Async_EAsync_raceAll___redArg(v_inst_4847_, v_xs_4848_, v_onEmpty_4849_, v_prio_4850_);
return v_res_4852_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll(lean_object* v_00_u03b1_4853_, lean_object* v_00_u03b5_4854_, lean_object* v_c_4855_, lean_object* v_inst_4856_, lean_object* v_inst_4857_, lean_object* v_xs_4858_, lean_object* v_onEmpty_4859_, lean_object* v_prio_4860_){
_start:
{
lean_object* v___f_4862_; lean_object* v___f_4863_; lean_object* v___f_4864_; lean_object* v___f_4865_; lean_object* v___f_4866_; lean_object* v___x_4867_; uint8_t v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; 
v___f_4862_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4863_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4864_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4865_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4866_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_4866_, 0, v___f_4864_);
lean_closure_set(v___f_4866_, 1, v___f_4863_);
lean_closure_set(v___f_4866_, 2, v_onEmpty_4859_);
lean_closure_set(v___f_4866_, 3, v___f_4865_);
lean_closure_set(v___f_4866_, 4, v_prio_4860_);
lean_closure_set(v___f_4866_, 5, v___f_4862_);
lean_closure_set(v___f_4866_, 6, v_inst_4857_);
lean_closure_set(v___f_4866_, 7, v_xs_4858_);
v___x_4867_ = lean_unsigned_to_nat(0u);
v___x_4868_ = 0;
v___x_4869_ = lean_io_promise_new();
v___x_4870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4870_, 0, v___x_4869_);
v___x_4871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4871_, 0, v___x_4870_);
v___x_4872_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4867_, v___x_4868_, v___x_4871_, v___f_4866_);
return v___x_4872_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___boxed(lean_object* v_00_u03b1_4873_, lean_object* v_00_u03b5_4874_, lean_object* v_c_4875_, lean_object* v_inst_4876_, lean_object* v_inst_4877_, lean_object* v_xs_4878_, lean_object* v_onEmpty_4879_, lean_object* v_prio_4880_, lean_object* v_a_4881_){
_start:
{
lean_object* v_res_4882_; 
v_res_4882_ = l_Std_Async_EAsync_raceAll(v_00_u03b1_4873_, v_00_u03b5_4874_, v_c_4875_, v_inst_4876_, v_inst_4877_, v_xs_4878_, v_onEmpty_4879_, v_prio_4880_);
lean_dec(v_inst_4876_);
return v_res_4882_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_toIO___redArg(lean_object* v_x_4883_){
_start:
{
lean_object* v___x_4885_; 
v___x_4885_ = lean_apply_1(v_x_4883_, lean_box(0));
if (lean_ptr_tag(v___x_4885_) == 0)
{
lean_object* v_a_4886_; lean_object* v___x_4887_; uint8_t v_tag_4888_; 
v_a_4886_ = lean_ctor_get(v___x_4885_, 0);
lean_inc(v_a_4886_);
lean_dec_ref_known(v___x_4885_, 1);
v___x_4887_ = lean_task_pure(v_a_4886_);
v_tag_4888_ = 0;
struct lean_results_1 _res = {v___x_4887_, v_tag_4888_};
return _res;
}
else
{
lean_object* v_a_4889_; uint8_t v_tag_4890_; 
v_a_4889_ = lean_ctor_get(v___x_4885_, 0);
lean_inc_ref(v_a_4889_);
lean_dec_ref_known(v___x_4885_, 1);
v_tag_4890_ = 0;
struct lean_results_1 _res = {v_a_4889_, v_tag_4890_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___redArg___boxed(lean_object* v_x_4891_, lean_object* v_a_4892_){
_start:
{
lean_object* v_res_4893_; 
{
struct lean_results_1 _res = l_Std_Async_Async_toIO___redArg(v_x_4891_);
v_res_4893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4893_, 0, _res.v0);
}
return v_res_4893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_toIO(lean_object* v_00_u03b1_4894_, lean_object* v_x_4895_){
_start:
{
lean_object* v___x_4897_; 
v___x_4897_ = lean_apply_1(v_x_4895_, lean_box(0));
if (lean_ptr_tag(v___x_4897_) == 0)
{
lean_object* v_a_4898_; lean_object* v___x_4899_; uint8_t v_tag_4900_; 
v_a_4898_ = lean_ctor_get(v___x_4897_, 0);
lean_inc(v_a_4898_);
lean_dec_ref_known(v___x_4897_, 1);
v___x_4899_ = lean_task_pure(v_a_4898_);
v_tag_4900_ = 0;
struct lean_results_1 _res = {v___x_4899_, v_tag_4900_};
return _res;
}
else
{
lean_object* v_a_4901_; uint8_t v_tag_4902_; 
v_a_4901_ = lean_ctor_get(v___x_4897_, 0);
lean_inc_ref(v_a_4901_);
lean_dec_ref_known(v___x_4897_, 1);
v_tag_4902_ = 0;
struct lean_results_1 _res = {v_a_4901_, v_tag_4902_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___boxed(lean_object* v_00_u03b1_4903_, lean_object* v_x_4904_, lean_object* v_a_4905_){
_start:
{
lean_object* v_res_4906_; 
{
struct lean_results_1 _res = l_Std_Async_Async_toIO(v_00_u03b1_4903_, v_x_4904_);
v_res_4906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4906_, 0, _res.v0);
}
return v_res_4906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_block___redArg(lean_object* v_x_4907_, lean_object* v_prio_4908_){
_start:
{
lean_object* v___f_4910_; lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; uint8_t v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; 
v___f_4910_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___x_4911_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4911_, 0, lean_box(0));
lean_closure_set(v___x_4911_, 1, v_x_4907_);
v___x_4912_ = lean_io_as_task(v___x_4911_, v_prio_4908_);
v___x_4913_ = lean_unsigned_to_nat(0u);
v___x_4914_ = 1;
v___x_4915_ = lean_task_bind(v___x_4912_, v___f_4910_, v___x_4913_, v___x_4914_);
v___x_4916_ = lean_task_get_own(v___x_4915_);
if (lean_obj_tag(v___x_4916_) == 0)
{
lean_object* v_a_4917_; uint8_t v_tag_4918_; 
v_a_4917_ = lean_ctor_get(v___x_4916_, 0);
lean_inc(v_a_4917_);
lean_dec_ref_known(v___x_4916_, 1);
v_tag_4918_ = 1;
struct lean_results_1 _res = {v_a_4917_, v_tag_4918_};
return _res;
}
else
{
lean_object* v_a_4919_; uint8_t v_tag_4920_; 
v_a_4919_ = lean_ctor_get(v___x_4916_, 0);
lean_inc(v_a_4919_);
lean_dec_ref_known(v___x_4916_, 1);
v_tag_4920_ = 0;
struct lean_results_1 _res = {v_a_4919_, v_tag_4920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_block___redArg___boxed(lean_object* v_x_4921_, lean_object* v_prio_4922_, lean_object* v_a_4923_){
_start:
{
lean_object* v_res_4924_; 
{
struct lean_results_1 _res = l_Std_Async_Async_block___redArg(v_x_4921_, v_prio_4922_);
v_res_4924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4924_, 0, _res.v0);
}
return v_res_4924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_block(lean_object* v_00_u03b1_4925_, lean_object* v_x_4926_, lean_object* v_prio_4927_){
_start:
{
lean_object* v___f_4929_; lean_object* v___x_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; uint8_t v___x_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; 
v___f_4929_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___x_4930_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4930_, 0, lean_box(0));
lean_closure_set(v___x_4930_, 1, v_x_4926_);
v___x_4931_ = lean_io_as_task(v___x_4930_, v_prio_4927_);
v___x_4932_ = lean_unsigned_to_nat(0u);
v___x_4933_ = 1;
v___x_4934_ = lean_task_bind(v___x_4931_, v___f_4929_, v___x_4932_, v___x_4933_);
v___x_4935_ = lean_task_get_own(v___x_4934_);
if (lean_obj_tag(v___x_4935_) == 0)
{
lean_object* v_a_4936_; uint8_t v_tag_4937_; 
v_a_4936_ = lean_ctor_get(v___x_4935_, 0);
lean_inc(v_a_4936_);
lean_dec_ref_known(v___x_4935_, 1);
v_tag_4937_ = 1;
struct lean_results_1 _res = {v_a_4936_, v_tag_4937_};
return _res;
}
else
{
lean_object* v_a_4938_; uint8_t v_tag_4939_; 
v_a_4938_ = lean_ctor_get(v___x_4935_, 0);
lean_inc(v_a_4938_);
lean_dec_ref_known(v___x_4935_, 1);
v_tag_4939_ = 0;
struct lean_results_1 _res = {v_a_4938_, v_tag_4939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_block___boxed(lean_object* v_00_u03b1_4940_, lean_object* v_x_4941_, lean_object* v_prio_4942_, lean_object* v_a_4943_){
_start:
{
lean_object* v_res_4944_; 
{
struct lean_results_1 _res = l_Std_Async_Async_block(v_00_u03b1_4940_, v_x_4941_, v_prio_4942_);
v_res_4944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4944_, 0, _res.v0);
}
return v_res_4944_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___lam__1(lean_object* v___f_4945_, lean_object* v_x_4946_){
_start:
{
if (lean_ptr_tag(v_x_4946_) == 0)
{
lean_object* v_a_4948_; lean_object* v___x_4950_; uint8_t v_isShared_4951_; uint8_t v_isSharedCheck_4956_; 
lean_dec_ref(v___f_4945_);
v_a_4948_ = lean_ctor_get(v_x_4946_, 0);
v_isSharedCheck_4956_ = !lean_is_exclusive(v_x_4946_);
if (v_isSharedCheck_4956_ == 0)
{
v___x_4950_ = v_x_4946_;
v_isShared_4951_ = v_isSharedCheck_4956_;
goto v_resetjp_4949_;
}
else
{
lean_inc(v_a_4948_);
lean_dec(v_x_4946_);
v___x_4950_ = lean_box(0);
v_isShared_4951_ = v_isSharedCheck_4956_;
goto v_resetjp_4949_;
}
v_resetjp_4949_:
{
lean_object* v___x_4953_; 
if (v_isShared_4951_ == 0)
{
v___x_4953_ = v___x_4950_;
goto v_reusejp_4952_;
}
else
{
lean_object* v_reuseFailAlloc_4955_; 
v_reuseFailAlloc_4955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4955_, 0, v_a_4948_);
v___x_4953_ = v_reuseFailAlloc_4955_;
goto v_reusejp_4952_;
}
v_reusejp_4952_:
{
lean_object* v___x_4954_; 
v___x_4954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4954_, 0, v___x_4953_);
return v___x_4954_;
}
}
}
else
{
lean_object* v_a_4957_; 
v_a_4957_ = lean_ctor_get(v_x_4946_, 0);
lean_inc(v_a_4957_);
lean_dec_ref_known(v_x_4946_, 1);
if (lean_obj_tag(v_a_4957_) == 0)
{
lean_object* v_a_4958_; lean_object* v___x_4960_; uint8_t v_isShared_4961_; uint8_t v_isSharedCheck_4966_; 
lean_dec_ref(v___f_4945_);
v_a_4958_ = lean_ctor_get(v_a_4957_, 0);
v_isSharedCheck_4966_ = !lean_is_exclusive(v_a_4957_);
if (v_isSharedCheck_4966_ == 0)
{
v___x_4960_ = v_a_4957_;
v_isShared_4961_ = v_isSharedCheck_4966_;
goto v_resetjp_4959_;
}
else
{
lean_inc(v_a_4958_);
lean_dec(v_a_4957_);
v___x_4960_ = lean_box(0);
v_isShared_4961_ = v_isSharedCheck_4966_;
goto v_resetjp_4959_;
}
v_resetjp_4959_:
{
lean_object* v___x_4963_; 
if (v_isShared_4961_ == 0)
{
v___x_4963_ = v___x_4960_;
goto v_reusejp_4962_;
}
else
{
lean_object* v_reuseFailAlloc_4965_; 
v_reuseFailAlloc_4965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4965_, 0, v_a_4958_);
v___x_4963_ = v_reuseFailAlloc_4965_;
goto v_reusejp_4962_;
}
v_reusejp_4962_:
{
lean_object* v___x_4964_; 
v___x_4964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4964_, 0, v___x_4963_);
return v___x_4964_;
}
}
}
else
{
lean_object* v_a_4967_; lean_object* v___x_4968_; lean_object* v___x_4969_; uint8_t v___x_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; 
v_a_4967_ = lean_ctor_get(v_a_4957_, 0);
lean_inc(v_a_4967_);
lean_dec_ref_known(v_a_4957_, 1);
v___x_4968_ = lean_io_promise_result_opt(v_a_4967_);
lean_dec(v_a_4967_);
v___x_4969_ = lean_unsigned_to_nat(0u);
v___x_4970_ = 1;
v___x_4971_ = lean_task_map(v___f_4945_, v___x_4968_, v___x_4969_, v___x_4970_);
v___x_4972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4972_, 0, v___x_4971_);
return v___x_4972_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___lam__1___boxed(lean_object* v___f_4973_, lean_object* v_x_4974_, lean_object* v___y_4975_){
_start:
{
lean_object* v_res_4976_; 
v_res_4976_ = l_Std_Async_Async_ofPromise___redArg___lam__1(v___f_4973_, v_x_4974_);
return v_res_4976_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg(lean_object* v_task_4977_, lean_object* v_error_4978_){
_start:
{
lean_object* v___f_4980_; lean_object* v___f_4981_; lean_object* v___x_4982_; uint8_t v___x_4983_; lean_object* v_val_4985_; lean_object* v___x_4989_; 
v___f_4980_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4980_, 0, v_error_4978_);
v___f_4981_ = lean_alloc_closure((void*)(l_Std_Async_Async_ofPromise___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4981_, 0, v___f_4980_);
v___x_4982_ = lean_unsigned_to_nat(0u);
v___x_4983_ = 0;
v___x_4989_ = lean_apply_1(v_task_4977_, lean_box(0));
if (lean_ptr_tag(v___x_4989_) == 0)
{
lean_object* v_a_4990_; lean_object* v___x_4992_; uint8_t v_isShared_4993_; uint8_t v_isSharedCheck_4997_; 
v_a_4990_ = lean_ctor_get(v___x_4989_, 0);
v_isSharedCheck_4997_ = !lean_is_exclusive(v___x_4989_);
if (v_isSharedCheck_4997_ == 0)
{
v___x_4992_ = v___x_4989_;
v_isShared_4993_ = v_isSharedCheck_4997_;
goto v_resetjp_4991_;
}
else
{
lean_inc(v_a_4990_);
lean_dec(v___x_4989_);
v___x_4992_ = lean_box(0);
v_isShared_4993_ = v_isSharedCheck_4997_;
goto v_resetjp_4991_;
}
v_resetjp_4991_:
{
lean_object* v___x_4995_; 
if (v_isShared_4993_ == 0)
{
lean_ctor_set_tag(v___x_4992_, 1);
v___x_4995_ = v___x_4992_;
goto v_reusejp_4994_;
}
else
{
lean_object* v_reuseFailAlloc_4996_; 
v_reuseFailAlloc_4996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4996_, 0, v_a_4990_);
v___x_4995_ = v_reuseFailAlloc_4996_;
goto v_reusejp_4994_;
}
v_reusejp_4994_:
{
v_val_4985_ = v___x_4995_;
goto v___jp_4984_;
}
}
}
else
{
lean_object* v_a_4998_; lean_object* v___x_5000_; uint8_t v_isShared_5001_; uint8_t v_isSharedCheck_5005_; 
v_a_4998_ = lean_ctor_get(v___x_4989_, 0);
v_isSharedCheck_5005_ = !lean_is_exclusive(v___x_4989_);
if (v_isSharedCheck_5005_ == 0)
{
v___x_5000_ = v___x_4989_;
v_isShared_5001_ = v_isSharedCheck_5005_;
goto v_resetjp_4999_;
}
else
{
lean_inc(v_a_4998_);
lean_dec(v___x_4989_);
v___x_5000_ = lean_box(0);
v_isShared_5001_ = v_isSharedCheck_5005_;
goto v_resetjp_4999_;
}
v_resetjp_4999_:
{
lean_object* v___x_5003_; 
if (v_isShared_5001_ == 0)
{
lean_ctor_set_tag(v___x_5000_, 0);
v___x_5003_ = v___x_5000_;
goto v_reusejp_5002_;
}
else
{
lean_object* v_reuseFailAlloc_5004_; 
v_reuseFailAlloc_5004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5004_, 0, v_a_4998_);
v___x_5003_ = v_reuseFailAlloc_5004_;
goto v_reusejp_5002_;
}
v_reusejp_5002_:
{
v_val_4985_ = v___x_5003_;
goto v___jp_4984_;
}
}
}
v___jp_4984_:
{
lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; 
v___x_4986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4986_, 0, v_val_4985_);
v___x_4987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4987_, 0, v___x_4986_);
v___x_4988_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4982_, v___x_4983_, v___x_4987_, v___f_4981_);
return v___x_4988_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___boxed(lean_object* v_task_5006_, lean_object* v_error_5007_, lean_object* v_a_5008_){
_start:
{
lean_object* v_res_5009_; 
v_res_5009_ = l_Std_Async_Async_ofPromise___redArg(v_task_5006_, v_error_5007_);
return v_res_5009_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise(lean_object* v_00_u03b1_5010_, lean_object* v_task_5011_, lean_object* v_error_5012_){
_start:
{
lean_object* v___f_5014_; lean_object* v___f_5015_; lean_object* v___x_5016_; uint8_t v___x_5017_; lean_object* v_val_5019_; lean_object* v___x_5023_; 
v___f_5014_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5014_, 0, v_error_5012_);
v___f_5015_ = lean_alloc_closure((void*)(l_Std_Async_Async_ofPromise___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_5015_, 0, v___f_5014_);
v___x_5016_ = lean_unsigned_to_nat(0u);
v___x_5017_ = 0;
v___x_5023_ = lean_apply_1(v_task_5011_, lean_box(0));
if (lean_ptr_tag(v___x_5023_) == 0)
{
lean_object* v_a_5024_; lean_object* v___x_5026_; uint8_t v_isShared_5027_; uint8_t v_isSharedCheck_5031_; 
v_a_5024_ = lean_ctor_get(v___x_5023_, 0);
v_isSharedCheck_5031_ = !lean_is_exclusive(v___x_5023_);
if (v_isSharedCheck_5031_ == 0)
{
v___x_5026_ = v___x_5023_;
v_isShared_5027_ = v_isSharedCheck_5031_;
goto v_resetjp_5025_;
}
else
{
lean_inc(v_a_5024_);
lean_dec(v___x_5023_);
v___x_5026_ = lean_box(0);
v_isShared_5027_ = v_isSharedCheck_5031_;
goto v_resetjp_5025_;
}
v_resetjp_5025_:
{
lean_object* v___x_5029_; 
if (v_isShared_5027_ == 0)
{
lean_ctor_set_tag(v___x_5026_, 1);
v___x_5029_ = v___x_5026_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5030_; 
v_reuseFailAlloc_5030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5030_, 0, v_a_5024_);
v___x_5029_ = v_reuseFailAlloc_5030_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
v_val_5019_ = v___x_5029_;
goto v___jp_5018_;
}
}
}
else
{
lean_object* v_a_5032_; lean_object* v___x_5034_; uint8_t v_isShared_5035_; uint8_t v_isSharedCheck_5039_; 
v_a_5032_ = lean_ctor_get(v___x_5023_, 0);
v_isSharedCheck_5039_ = !lean_is_exclusive(v___x_5023_);
if (v_isSharedCheck_5039_ == 0)
{
v___x_5034_ = v___x_5023_;
v_isShared_5035_ = v_isSharedCheck_5039_;
goto v_resetjp_5033_;
}
else
{
lean_inc(v_a_5032_);
lean_dec(v___x_5023_);
v___x_5034_ = lean_box(0);
v_isShared_5035_ = v_isSharedCheck_5039_;
goto v_resetjp_5033_;
}
v_resetjp_5033_:
{
lean_object* v___x_5037_; 
if (v_isShared_5035_ == 0)
{
lean_ctor_set_tag(v___x_5034_, 0);
v___x_5037_ = v___x_5034_;
goto v_reusejp_5036_;
}
else
{
lean_object* v_reuseFailAlloc_5038_; 
v_reuseFailAlloc_5038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5038_, 0, v_a_5032_);
v___x_5037_ = v_reuseFailAlloc_5038_;
goto v_reusejp_5036_;
}
v_reusejp_5036_:
{
v_val_5019_ = v___x_5037_;
goto v___jp_5018_;
}
}
}
v___jp_5018_:
{
lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; 
v___x_5020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5020_, 0, v_val_5019_);
v___x_5021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5021_, 0, v___x_5020_);
v___x_5022_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5016_, v___x_5017_, v___x_5021_, v___f_5015_);
return v___x_5022_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___boxed(lean_object* v_00_u03b1_5040_, lean_object* v_task_5041_, lean_object* v_error_5042_, lean_object* v_a_5043_){
_start:
{
lean_object* v_res_5044_; 
v_res_5044_ = l_Std_Async_Async_ofPromise(v_00_u03b1_5040_, v_task_5041_, v_error_5042_);
return v_res_5044_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___redArg(lean_object* v_task_5045_){
_start:
{
lean_object* v___x_5047_; 
v___x_5047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5047_, 0, v_task_5045_);
return v___x_5047_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___redArg___boxed(lean_object* v_task_5048_, lean_object* v_a_5049_){
_start:
{
lean_object* v_res_5050_; 
v_res_5050_ = l_Std_Async_Async_ofAsyncTask___redArg(v_task_5048_);
return v_res_5050_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask(lean_object* v_00_u03b1_5051_, lean_object* v_task_5052_){
_start:
{
lean_object* v___x_5054_; 
v___x_5054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5054_, 0, v_task_5052_);
return v___x_5054_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___boxed(lean_object* v_00_u03b1_5055_, lean_object* v_task_5056_, lean_object* v_a_5057_){
_start:
{
lean_object* v_res_5058_; 
v_res_5058_ = l_Std_Async_Async_ofAsyncTask(v_00_u03b1_5055_, v_task_5056_);
return v_res_5058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_ofIOTask___redArg___lam__0(lean_object* v_a_5059_){
_start:
{
uint8_t v_tag_5060_; 
v_tag_5060_ = 1;
struct lean_results_1 _res = {v_a_5059_, v_tag_5060_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__0___boxed(lean_object* v_a_5061_){
_start:
{
lean_object* v_res_5062_; 
{
struct lean_results_1 _res = l_Std_Async_Async_ofIOTask___redArg___lam__0(v_a_5061_);
v_res_5062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5062_, 0, _res.v0);
}
return v_res_5062_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1(lean_object* v___f_5063_, lean_object* v_x_5064_){
_start:
{
if (lean_ptr_tag(v_x_5064_) == 0)
{
lean_object* v_a_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5074_; 
lean_dec_ref(v___f_5063_);
v_a_5066_ = lean_ctor_get(v_x_5064_, 0);
v_isSharedCheck_5074_ = !lean_is_exclusive(v_x_5064_);
if (v_isSharedCheck_5074_ == 0)
{
v___x_5068_ = v_x_5064_;
v_isShared_5069_ = v_isSharedCheck_5074_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_a_5066_);
lean_dec(v_x_5064_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5074_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
lean_object* v___x_5071_; 
if (v_isShared_5069_ == 0)
{
v___x_5071_ = v___x_5068_;
goto v_reusejp_5070_;
}
else
{
lean_object* v_reuseFailAlloc_5073_; 
v_reuseFailAlloc_5073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5073_, 0, v_a_5066_);
v___x_5071_ = v_reuseFailAlloc_5073_;
goto v_reusejp_5070_;
}
v_reusejp_5070_:
{
lean_object* v___x_5072_; 
v___x_5072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5072_, 0, v___x_5071_);
return v___x_5072_;
}
}
}
else
{
lean_object* v_a_5075_; 
v_a_5075_ = lean_ctor_get(v_x_5064_, 0);
lean_inc(v_a_5075_);
lean_dec_ref_known(v_x_5064_, 1);
if (lean_obj_tag(v_a_5075_) == 0)
{
lean_object* v_a_5076_; lean_object* v___x_5078_; uint8_t v_isShared_5079_; uint8_t v_isSharedCheck_5084_; 
lean_dec_ref(v___f_5063_);
v_a_5076_ = lean_ctor_get(v_a_5075_, 0);
v_isSharedCheck_5084_ = !lean_is_exclusive(v_a_5075_);
if (v_isSharedCheck_5084_ == 0)
{
v___x_5078_ = v_a_5075_;
v_isShared_5079_ = v_isSharedCheck_5084_;
goto v_resetjp_5077_;
}
else
{
lean_inc(v_a_5076_);
lean_dec(v_a_5075_);
v___x_5078_ = lean_box(0);
v_isShared_5079_ = v_isSharedCheck_5084_;
goto v_resetjp_5077_;
}
v_resetjp_5077_:
{
lean_object* v___x_5081_; 
if (v_isShared_5079_ == 0)
{
v___x_5081_ = v___x_5078_;
goto v_reusejp_5080_;
}
else
{
lean_object* v_reuseFailAlloc_5083_; 
v_reuseFailAlloc_5083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5083_, 0, v_a_5076_);
v___x_5081_ = v_reuseFailAlloc_5083_;
goto v_reusejp_5080_;
}
v_reusejp_5080_:
{
lean_object* v___x_5082_; 
v___x_5082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5082_, 0, v___x_5081_);
return v___x_5082_;
}
}
}
else
{
lean_object* v_a_5085_; lean_object* v___x_5086_; uint8_t v___x_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; 
v_a_5085_ = lean_ctor_get(v_a_5075_, 0);
lean_inc(v_a_5085_);
lean_dec_ref_known(v_a_5075_, 1);
v___x_5086_ = lean_unsigned_to_nat(0u);
v___x_5087_ = 1;
v___x_5088_ = lean_task_map(v___f_5063_, v_a_5085_, v___x_5086_, v___x_5087_);
v___x_5089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5089_, 0, v___x_5088_);
return v___x_5089_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1___boxed(lean_object* v___f_5090_, lean_object* v_x_5091_, lean_object* v___y_5092_){
_start:
{
lean_object* v_res_5093_; 
v_res_5093_ = l_Std_Async_Async_ofIOTask___redArg___lam__1(v___f_5090_, v_x_5091_);
return v_res_5093_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg(lean_object* v_task_5097_){
_start:
{
lean_object* v___f_5099_; lean_object* v___x_5100_; uint8_t v___x_5101_; lean_object* v_val_5103_; lean_object* v___x_5107_; 
v___f_5099_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__1));
v___x_5100_ = lean_unsigned_to_nat(0u);
v___x_5101_ = 0;
v___x_5107_ = lean_apply_1(v_task_5097_, lean_box(0));
if (lean_ptr_tag(v___x_5107_) == 0)
{
lean_object* v_a_5108_; lean_object* v___x_5110_; uint8_t v_isShared_5111_; uint8_t v_isSharedCheck_5115_; 
v_a_5108_ = lean_ctor_get(v___x_5107_, 0);
v_isSharedCheck_5115_ = !lean_is_exclusive(v___x_5107_);
if (v_isSharedCheck_5115_ == 0)
{
v___x_5110_ = v___x_5107_;
v_isShared_5111_ = v_isSharedCheck_5115_;
goto v_resetjp_5109_;
}
else
{
lean_inc(v_a_5108_);
lean_dec(v___x_5107_);
v___x_5110_ = lean_box(0);
v_isShared_5111_ = v_isSharedCheck_5115_;
goto v_resetjp_5109_;
}
v_resetjp_5109_:
{
lean_object* v___x_5113_; 
if (v_isShared_5111_ == 0)
{
lean_ctor_set_tag(v___x_5110_, 1);
v___x_5113_ = v___x_5110_;
goto v_reusejp_5112_;
}
else
{
lean_object* v_reuseFailAlloc_5114_; 
v_reuseFailAlloc_5114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5114_, 0, v_a_5108_);
v___x_5113_ = v_reuseFailAlloc_5114_;
goto v_reusejp_5112_;
}
v_reusejp_5112_:
{
v_val_5103_ = v___x_5113_;
goto v___jp_5102_;
}
}
}
else
{
lean_object* v_a_5116_; lean_object* v___x_5118_; uint8_t v_isShared_5119_; uint8_t v_isSharedCheck_5123_; 
v_a_5116_ = lean_ctor_get(v___x_5107_, 0);
v_isSharedCheck_5123_ = !lean_is_exclusive(v___x_5107_);
if (v_isSharedCheck_5123_ == 0)
{
v___x_5118_ = v___x_5107_;
v_isShared_5119_ = v_isSharedCheck_5123_;
goto v_resetjp_5117_;
}
else
{
lean_inc(v_a_5116_);
lean_dec(v___x_5107_);
v___x_5118_ = lean_box(0);
v_isShared_5119_ = v_isSharedCheck_5123_;
goto v_resetjp_5117_;
}
v_resetjp_5117_:
{
lean_object* v___x_5121_; 
if (v_isShared_5119_ == 0)
{
lean_ctor_set_tag(v___x_5118_, 0);
v___x_5121_ = v___x_5118_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_a_5116_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
v_val_5103_ = v___x_5121_;
goto v___jp_5102_;
}
}
}
v___jp_5102_:
{
lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5106_; 
v___x_5104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5104_, 0, v_val_5103_);
v___x_5105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5105_, 0, v___x_5104_);
v___x_5106_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5100_, v___x_5101_, v___x_5105_, v___f_5099_);
return v___x_5106_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___boxed(lean_object* v_task_5124_, lean_object* v_a_5125_){
_start:
{
lean_object* v_res_5126_; 
v_res_5126_ = l_Std_Async_Async_ofIOTask___redArg(v_task_5124_);
return v_res_5126_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask(lean_object* v_00_u03b1_5127_, lean_object* v_task_5128_){
_start:
{
lean_object* v___f_5130_; lean_object* v___x_5131_; uint8_t v___x_5132_; lean_object* v_val_5134_; lean_object* v___x_5138_; 
v___f_5130_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__1));
v___x_5131_ = lean_unsigned_to_nat(0u);
v___x_5132_ = 0;
v___x_5138_ = lean_apply_1(v_task_5128_, lean_box(0));
if (lean_ptr_tag(v___x_5138_) == 0)
{
lean_object* v_a_5139_; lean_object* v___x_5141_; uint8_t v_isShared_5142_; uint8_t v_isSharedCheck_5146_; 
v_a_5139_ = lean_ctor_get(v___x_5138_, 0);
v_isSharedCheck_5146_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5146_ == 0)
{
v___x_5141_ = v___x_5138_;
v_isShared_5142_ = v_isSharedCheck_5146_;
goto v_resetjp_5140_;
}
else
{
lean_inc(v_a_5139_);
lean_dec(v___x_5138_);
v___x_5141_ = lean_box(0);
v_isShared_5142_ = v_isSharedCheck_5146_;
goto v_resetjp_5140_;
}
v_resetjp_5140_:
{
lean_object* v___x_5144_; 
if (v_isShared_5142_ == 0)
{
lean_ctor_set_tag(v___x_5141_, 1);
v___x_5144_ = v___x_5141_;
goto v_reusejp_5143_;
}
else
{
lean_object* v_reuseFailAlloc_5145_; 
v_reuseFailAlloc_5145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5145_, 0, v_a_5139_);
v___x_5144_ = v_reuseFailAlloc_5145_;
goto v_reusejp_5143_;
}
v_reusejp_5143_:
{
v_val_5134_ = v___x_5144_;
goto v___jp_5133_;
}
}
}
else
{
lean_object* v_a_5147_; lean_object* v___x_5149_; uint8_t v_isShared_5150_; uint8_t v_isSharedCheck_5154_; 
v_a_5147_ = lean_ctor_get(v___x_5138_, 0);
v_isSharedCheck_5154_ = !lean_is_exclusive(v___x_5138_);
if (v_isSharedCheck_5154_ == 0)
{
v___x_5149_ = v___x_5138_;
v_isShared_5150_ = v_isSharedCheck_5154_;
goto v_resetjp_5148_;
}
else
{
lean_inc(v_a_5147_);
lean_dec(v___x_5138_);
v___x_5149_ = lean_box(0);
v_isShared_5150_ = v_isSharedCheck_5154_;
goto v_resetjp_5148_;
}
v_resetjp_5148_:
{
lean_object* v___x_5152_; 
if (v_isShared_5150_ == 0)
{
lean_ctor_set_tag(v___x_5149_, 0);
v___x_5152_ = v___x_5149_;
goto v_reusejp_5151_;
}
else
{
lean_object* v_reuseFailAlloc_5153_; 
v_reuseFailAlloc_5153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5153_, 0, v_a_5147_);
v___x_5152_ = v_reuseFailAlloc_5153_;
goto v_reusejp_5151_;
}
v_reusejp_5151_:
{
v_val_5134_ = v___x_5152_;
goto v___jp_5133_;
}
}
}
v___jp_5133_:
{
lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; 
v___x_5135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5135_, 0, v_val_5134_);
v___x_5136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5136_, 0, v___x_5135_);
v___x_5137_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5131_, v___x_5132_, v___x_5136_, v___f_5130_);
return v___x_5137_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___boxed(lean_object* v_00_u03b1_5155_, lean_object* v_task_5156_, lean_object* v_a_5157_){
_start:
{
lean_object* v_res_5158_; 
v_res_5158_ = l_Std_Async_Async_ofIOTask(v_00_u03b1_5155_, v_task_5156_);
return v_res_5158_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___redArg(lean_object* v_except_5159_){
_start:
{
lean_object* v___x_5161_; 
v___x_5161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5161_, 0, v_except_5159_);
return v___x_5161_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___redArg___boxed(lean_object* v_except_5162_, lean_object* v_a_5163_){
_start:
{
lean_object* v_res_5164_; 
v_res_5164_ = l_Std_Async_Async_ofExcept___redArg(v_except_5162_);
return v_res_5164_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept(lean_object* v_00_u03b1_5165_, lean_object* v_except_5166_){
_start:
{
lean_object* v___x_5168_; 
v___x_5168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5168_, 0, v_except_5166_);
return v___x_5168_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___boxed(lean_object* v_00_u03b1_5169_, lean_object* v_except_5170_, lean_object* v_a_5171_){
_start:
{
lean_object* v_res_5172_; 
v_res_5172_ = l_Std_Async_Async_ofExcept(v_00_u03b1_5169_, v_except_5170_);
return v_res_5172_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___redArg(lean_object* v_task_5173_){
_start:
{
lean_object* v___f_5175_; lean_object* v___x_5176_; uint8_t v___x_5177_; lean_object* v___x_5178_; lean_object* v___x_5179_; 
v___f_5175_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5176_ = lean_unsigned_to_nat(0u);
v___x_5177_ = 1;
v___x_5178_ = lean_task_map(v___f_5175_, v_task_5173_, v___x_5176_, v___x_5177_);
v___x_5179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5179_, 0, v___x_5178_);
return v___x_5179_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___redArg___boxed(lean_object* v_task_5180_, lean_object* v_a_5181_){
_start:
{
lean_object* v_res_5182_; 
v_res_5182_ = l_Std_Async_Async_ofTask___redArg(v_task_5180_);
return v_res_5182_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask(lean_object* v_00_u03b1_5183_, lean_object* v_task_5184_){
_start:
{
lean_object* v___f_5186_; lean_object* v___x_5187_; uint8_t v___x_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; 
v___f_5186_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5187_ = lean_unsigned_to_nat(0u);
v___x_5188_ = 1;
v___x_5189_ = lean_task_map(v___f_5186_, v_task_5184_, v___x_5187_, v___x_5188_);
v___x_5190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5190_, 0, v___x_5189_);
return v___x_5190_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___boxed(lean_object* v_00_u03b1_5191_, lean_object* v_task_5192_, lean_object* v_a_5193_){
_start:
{
lean_object* v_res_5194_; 
v_res_5194_ = l_Std_Async_Async_ofTask(v_00_u03b1_5191_, v_task_5192_);
return v_res_5194_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___redArg(lean_object* v_task_5195_, lean_object* v_error_5196_){
_start:
{
lean_object* v___f_5198_; lean_object* v___x_5199_; 
v___f_5198_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5198_, 0, v_error_5196_);
v___x_5199_ = lean_apply_1(v_task_5195_, lean_box(0));
if (lean_ptr_tag(v___x_5199_) == 0)
{
lean_object* v_a_5200_; lean_object* v___x_5202_; uint8_t v_isShared_5203_; uint8_t v_isSharedCheck_5211_; 
v_a_5200_ = lean_ctor_get(v___x_5199_, 0);
v_isSharedCheck_5211_ = !lean_is_exclusive(v___x_5199_);
if (v_isSharedCheck_5211_ == 0)
{
v___x_5202_ = v___x_5199_;
v_isShared_5203_ = v_isSharedCheck_5211_;
goto v_resetjp_5201_;
}
else
{
lean_inc(v_a_5200_);
lean_dec(v___x_5199_);
v___x_5202_ = lean_box(0);
v_isShared_5203_ = v_isSharedCheck_5211_;
goto v_resetjp_5201_;
}
v_resetjp_5201_:
{
lean_object* v___x_5204_; lean_object* v___x_5205_; uint8_t v___x_5206_; lean_object* v___x_5207_; lean_object* v___x_5209_; 
v___x_5204_ = lean_io_promise_result_opt(v_a_5200_);
lean_dec(v_a_5200_);
v___x_5205_ = lean_unsigned_to_nat(0u);
v___x_5206_ = 1;
v___x_5207_ = lean_task_map(v___f_5198_, v___x_5204_, v___x_5205_, v___x_5206_);
if (v_isShared_5203_ == 0)
{
lean_ctor_set_tag(v___x_5202_, 1);
lean_ctor_set(v___x_5202_, 0, v___x_5207_);
v___x_5209_ = v___x_5202_;
goto v_reusejp_5208_;
}
else
{
lean_object* v_reuseFailAlloc_5210_; 
v_reuseFailAlloc_5210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5210_, 0, v___x_5207_);
v___x_5209_ = v_reuseFailAlloc_5210_;
goto v_reusejp_5208_;
}
v_reusejp_5208_:
{
return v___x_5209_;
}
}
}
else
{
lean_object* v_a_5212_; lean_object* v___x_5214_; uint8_t v_isShared_5215_; uint8_t v_isSharedCheck_5220_; 
lean_dec_ref(v___f_5198_);
v_a_5212_ = lean_ctor_get(v___x_5199_, 0);
v_isSharedCheck_5220_ = !lean_is_exclusive(v___x_5199_);
if (v_isSharedCheck_5220_ == 0)
{
v___x_5214_ = v___x_5199_;
v_isShared_5215_ = v_isSharedCheck_5220_;
goto v_resetjp_5213_;
}
else
{
lean_inc(v_a_5212_);
lean_dec(v___x_5199_);
v___x_5214_ = lean_box(0);
v_isShared_5215_ = v_isSharedCheck_5220_;
goto v_resetjp_5213_;
}
v_resetjp_5213_:
{
lean_object* v___x_5217_; 
if (v_isShared_5215_ == 0)
{
lean_ctor_set_tag(v___x_5214_, 0);
v___x_5217_ = v___x_5214_;
goto v_reusejp_5216_;
}
else
{
lean_object* v_reuseFailAlloc_5219_; 
v_reuseFailAlloc_5219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5219_, 0, v_a_5212_);
v___x_5217_ = v_reuseFailAlloc_5219_;
goto v_reusejp_5216_;
}
v_reusejp_5216_:
{
lean_object* v___x_5218_; 
v___x_5218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5218_, 0, v___x_5217_);
return v___x_5218_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___redArg___boxed(lean_object* v_task_5221_, lean_object* v_error_5222_, lean_object* v_a_5223_){
_start:
{
lean_object* v_res_5224_; 
v_res_5224_ = l_Std_Async_Async_ofPurePromise___redArg(v_task_5221_, v_error_5222_);
return v_res_5224_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise(lean_object* v_00_u03b1_5225_, lean_object* v_task_5226_, lean_object* v_error_5227_){
_start:
{
lean_object* v___f_5229_; lean_object* v___x_5230_; 
v___f_5229_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5229_, 0, v_error_5227_);
v___x_5230_ = lean_apply_1(v_task_5226_, lean_box(0));
if (lean_ptr_tag(v___x_5230_) == 0)
{
lean_object* v_a_5231_; lean_object* v___x_5233_; uint8_t v_isShared_5234_; uint8_t v_isSharedCheck_5242_; 
v_a_5231_ = lean_ctor_get(v___x_5230_, 0);
v_isSharedCheck_5242_ = !lean_is_exclusive(v___x_5230_);
if (v_isSharedCheck_5242_ == 0)
{
v___x_5233_ = v___x_5230_;
v_isShared_5234_ = v_isSharedCheck_5242_;
goto v_resetjp_5232_;
}
else
{
lean_inc(v_a_5231_);
lean_dec(v___x_5230_);
v___x_5233_ = lean_box(0);
v_isShared_5234_ = v_isSharedCheck_5242_;
goto v_resetjp_5232_;
}
v_resetjp_5232_:
{
lean_object* v___x_5235_; lean_object* v___x_5236_; uint8_t v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5240_; 
v___x_5235_ = lean_io_promise_result_opt(v_a_5231_);
lean_dec(v_a_5231_);
v___x_5236_ = lean_unsigned_to_nat(0u);
v___x_5237_ = 1;
v___x_5238_ = lean_task_map(v___f_5229_, v___x_5235_, v___x_5236_, v___x_5237_);
if (v_isShared_5234_ == 0)
{
lean_ctor_set_tag(v___x_5233_, 1);
lean_ctor_set(v___x_5233_, 0, v___x_5238_);
v___x_5240_ = v___x_5233_;
goto v_reusejp_5239_;
}
else
{
lean_object* v_reuseFailAlloc_5241_; 
v_reuseFailAlloc_5241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5241_, 0, v___x_5238_);
v___x_5240_ = v_reuseFailAlloc_5241_;
goto v_reusejp_5239_;
}
v_reusejp_5239_:
{
return v___x_5240_;
}
}
}
else
{
lean_object* v_a_5243_; lean_object* v___x_5245_; uint8_t v_isShared_5246_; uint8_t v_isSharedCheck_5251_; 
lean_dec_ref(v___f_5229_);
v_a_5243_ = lean_ctor_get(v___x_5230_, 0);
v_isSharedCheck_5251_ = !lean_is_exclusive(v___x_5230_);
if (v_isSharedCheck_5251_ == 0)
{
v___x_5245_ = v___x_5230_;
v_isShared_5246_ = v_isSharedCheck_5251_;
goto v_resetjp_5244_;
}
else
{
lean_inc(v_a_5243_);
lean_dec(v___x_5230_);
v___x_5245_ = lean_box(0);
v_isShared_5246_ = v_isSharedCheck_5251_;
goto v_resetjp_5244_;
}
v_resetjp_5244_:
{
lean_object* v___x_5248_; 
if (v_isShared_5246_ == 0)
{
lean_ctor_set_tag(v___x_5245_, 0);
v___x_5248_ = v___x_5245_;
goto v_reusejp_5247_;
}
else
{
lean_object* v_reuseFailAlloc_5250_; 
v_reuseFailAlloc_5250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5250_, 0, v_a_5243_);
v___x_5248_ = v_reuseFailAlloc_5250_;
goto v_reusejp_5247_;
}
v_reusejp_5247_:
{
lean_object* v___x_5249_; 
v___x_5249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5249_, 0, v___x_5248_);
return v___x_5249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___boxed(lean_object* v_00_u03b1_5252_, lean_object* v_task_5253_, lean_object* v_error_5254_, lean_object* v_a_5255_){
_start:
{
lean_object* v_res_5256_; 
v_res_5256_ = l_Std_Async_Async_ofPurePromise(v_00_u03b1_5252_, v_task_5253_, v_error_5254_);
return v_res_5256_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg(lean_object* v_t_5258_){
_start:
{
lean_object* v___x_5260_; 
v___x_5260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5260_, 0, v_t_5258_);
return v___x_5260_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg___boxed(lean_object* v_t_5261_, lean_object* v_a_5262_){
_start:
{
lean_object* v_res_5263_; 
v_res_5263_ = l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg(v_t_5261_);
return v_res_5263_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1(lean_object* v_00_u03b1_5264_, lean_object* v_t_5265_){
_start:
{
lean_object* v___x_5267_; 
v___x_5267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5267_, 0, v_t_5265_);
return v___x_5267_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___boxed(lean_object* v_00_u03b1_5268_, lean_object* v_t_5269_, lean_object* v_a_5270_){
_start:
{
lean_object* v_res_5271_; 
v_res_5271_ = l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1(v_00_u03b1_5268_, v_t_5269_);
return v_res_5271_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg(lean_object* v_t_5274_){
_start:
{
lean_object* v___f_5276_; lean_object* v___x_5277_; lean_object* v___x_5278_; uint8_t v___x_5279_; lean_object* v___x_5280_; lean_object* v___x_5281_; 
v___f_5276_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5277_ = l_IO_Promise_result_x21___redArg(v_t_5274_);
v___x_5278_ = lean_unsigned_to_nat(0u);
v___x_5279_ = 1;
v___x_5280_ = lean_task_map(v___f_5276_, v___x_5277_, v___x_5278_, v___x_5279_);
v___x_5281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5281_, 0, v___x_5280_);
return v___x_5281_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg___boxed(lean_object* v_t_5282_, lean_object* v_a_5283_){
_start:
{
lean_object* v_res_5284_; 
v_res_5284_ = l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg(v_t_5282_);
lean_dec(v_t_5282_);
return v_res_5284_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1(lean_object* v_00_u03b1_5285_, lean_object* v_t_5286_){
_start:
{
lean_object* v___f_5288_; lean_object* v___x_5289_; lean_object* v___x_5290_; uint8_t v___x_5291_; lean_object* v___x_5292_; lean_object* v___x_5293_; 
v___f_5288_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5289_ = l_IO_Promise_result_x21___redArg(v_t_5286_);
v___x_5290_ = lean_unsigned_to_nat(0u);
v___x_5291_ = 1;
v___x_5292_ = lean_task_map(v___f_5288_, v___x_5289_, v___x_5290_, v___x_5291_);
v___x_5293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5293_, 0, v___x_5292_);
return v___x_5293_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___boxed(lean_object* v_00_u03b1_5294_, lean_object* v_t_5295_, lean_object* v_a_5296_){
_start:
{
lean_object* v_res_5297_; 
v_res_5297_ = l_Std_Async_Async_instMonadAwaitPromise___aux__1(v_00_u03b1_5294_, v_t_5295_);
lean_dec(v_t_5295_);
return v_res_5297_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__1(lean_object* v_a_5300_, lean_object* v_x_5301_){
_start:
{
if (lean_ptr_tag(v_x_5301_) == 0)
{
lean_object* v_a_5303_; lean_object* v___x_5305_; uint8_t v_isShared_5306_; uint8_t v_isSharedCheck_5311_; 
lean_dec(v_a_5300_);
v_a_5303_ = lean_ctor_get(v_x_5301_, 0);
v_isSharedCheck_5311_ = !lean_is_exclusive(v_x_5301_);
if (v_isSharedCheck_5311_ == 0)
{
v___x_5305_ = v_x_5301_;
v_isShared_5306_ = v_isSharedCheck_5311_;
goto v_resetjp_5304_;
}
else
{
lean_inc(v_a_5303_);
lean_dec(v_x_5301_);
v___x_5305_ = lean_box(0);
v_isShared_5306_ = v_isSharedCheck_5311_;
goto v_resetjp_5304_;
}
v_resetjp_5304_:
{
lean_object* v___x_5308_; 
if (v_isShared_5306_ == 0)
{
v___x_5308_ = v___x_5305_;
goto v_reusejp_5307_;
}
else
{
lean_object* v_reuseFailAlloc_5310_; 
v_reuseFailAlloc_5310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5310_, 0, v_a_5303_);
v___x_5308_ = v_reuseFailAlloc_5310_;
goto v_reusejp_5307_;
}
v_reusejp_5307_:
{
lean_object* v___x_5309_; 
v___x_5309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5309_, 0, v___x_5308_);
return v___x_5309_;
}
}
}
else
{
lean_object* v_a_5312_; lean_object* v___x_5314_; uint8_t v_isShared_5315_; uint8_t v_isSharedCheck_5321_; 
v_a_5312_ = lean_ctor_get(v_x_5301_, 0);
v_isSharedCheck_5321_ = !lean_is_exclusive(v_x_5301_);
if (v_isSharedCheck_5321_ == 0)
{
v___x_5314_ = v_x_5301_;
v_isShared_5315_ = v_isSharedCheck_5321_;
goto v_resetjp_5313_;
}
else
{
lean_inc(v_a_5312_);
lean_dec(v_x_5301_);
v___x_5314_ = lean_box(0);
v_isShared_5315_ = v_isSharedCheck_5321_;
goto v_resetjp_5313_;
}
v_resetjp_5313_:
{
lean_object* v___x_5316_; lean_object* v___x_5318_; 
v___x_5316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5316_, 0, v_a_5300_);
lean_ctor_set(v___x_5316_, 1, v_a_5312_);
if (v_isShared_5315_ == 0)
{
lean_ctor_set(v___x_5314_, 0, v___x_5316_);
v___x_5318_ = v___x_5314_;
goto v_reusejp_5317_;
}
else
{
lean_object* v_reuseFailAlloc_5320_; 
v_reuseFailAlloc_5320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5320_, 0, v___x_5316_);
v___x_5318_ = v_reuseFailAlloc_5320_;
goto v_reusejp_5317_;
}
v_reusejp_5317_:
{
lean_object* v___x_5319_; 
v___x_5319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5319_, 0, v___x_5318_);
return v___x_5319_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__1___boxed(lean_object* v_a_5322_, lean_object* v_x_5323_, lean_object* v___y_5324_){
_start:
{
lean_object* v_res_5325_; 
v_res_5325_ = l_Std_Async_Async_concurrently___redArg___lam__1(v_a_5322_, v_x_5323_);
return v_res_5325_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__0(lean_object* v_a_5326_, lean_object* v_x_5327_){
_start:
{
if (lean_ptr_tag(v_x_5327_) == 0)
{
lean_object* v_a_5329_; lean_object* v___x_5331_; uint8_t v_isShared_5332_; uint8_t v_isSharedCheck_5337_; 
lean_dec_ref(v_a_5326_);
v_a_5329_ = lean_ctor_get(v_x_5327_, 0);
v_isSharedCheck_5337_ = !lean_is_exclusive(v_x_5327_);
if (v_isSharedCheck_5337_ == 0)
{
v___x_5331_ = v_x_5327_;
v_isShared_5332_ = v_isSharedCheck_5337_;
goto v_resetjp_5330_;
}
else
{
lean_inc(v_a_5329_);
lean_dec(v_x_5327_);
v___x_5331_ = lean_box(0);
v_isShared_5332_ = v_isSharedCheck_5337_;
goto v_resetjp_5330_;
}
v_resetjp_5330_:
{
lean_object* v___x_5334_; 
if (v_isShared_5332_ == 0)
{
v___x_5334_ = v___x_5331_;
goto v_reusejp_5333_;
}
else
{
lean_object* v_reuseFailAlloc_5336_; 
v_reuseFailAlloc_5336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5336_, 0, v_a_5329_);
v___x_5334_ = v_reuseFailAlloc_5336_;
goto v_reusejp_5333_;
}
v_reusejp_5333_:
{
lean_object* v___x_5335_; 
v___x_5335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5335_, 0, v___x_5334_);
return v___x_5335_;
}
}
}
else
{
lean_object* v_a_5338_; lean_object* v___f_5339_; lean_object* v___x_5340_; uint8_t v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; 
v_a_5338_ = lean_ctor_get(v_x_5327_, 0);
lean_inc(v_a_5338_);
lean_dec_ref_known(v_x_5327_, 1);
v___f_5339_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_5339_, 0, v_a_5338_);
v___x_5340_ = lean_unsigned_to_nat(0u);
v___x_5341_ = 0;
v___x_5342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5342_, 0, v_a_5326_);
v___x_5343_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5340_, v___x_5341_, v___x_5342_, v___f_5339_);
return v___x_5343_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__0___boxed(lean_object* v_a_5344_, lean_object* v_x_5345_, lean_object* v___y_5346_){
_start:
{
lean_object* v_res_5347_; 
v_res_5347_ = l_Std_Async_Async_concurrently___redArg___lam__0(v_a_5344_, v_x_5345_);
return v_res_5347_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__2(lean_object* v_a_5348_, lean_object* v_x_5349_){
_start:
{
if (lean_ptr_tag(v_x_5349_) == 0)
{
lean_object* v_a_5351_; lean_object* v___x_5353_; uint8_t v_isShared_5354_; uint8_t v_isSharedCheck_5359_; 
lean_dec_ref(v_a_5348_);
v_a_5351_ = lean_ctor_get(v_x_5349_, 0);
v_isSharedCheck_5359_ = !lean_is_exclusive(v_x_5349_);
if (v_isSharedCheck_5359_ == 0)
{
v___x_5353_ = v_x_5349_;
v_isShared_5354_ = v_isSharedCheck_5359_;
goto v_resetjp_5352_;
}
else
{
lean_inc(v_a_5351_);
lean_dec(v_x_5349_);
v___x_5353_ = lean_box(0);
v_isShared_5354_ = v_isSharedCheck_5359_;
goto v_resetjp_5352_;
}
v_resetjp_5352_:
{
lean_object* v___x_5356_; 
if (v_isShared_5354_ == 0)
{
v___x_5356_ = v___x_5353_;
goto v_reusejp_5355_;
}
else
{
lean_object* v_reuseFailAlloc_5358_; 
v_reuseFailAlloc_5358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5358_, 0, v_a_5351_);
v___x_5356_ = v_reuseFailAlloc_5358_;
goto v_reusejp_5355_;
}
v_reusejp_5355_:
{
lean_object* v___x_5357_; 
v___x_5357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5357_, 0, v___x_5356_);
return v___x_5357_;
}
}
}
else
{
lean_object* v_a_5360_; lean_object* v___f_5361_; lean_object* v___x_5362_; uint8_t v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; 
v_a_5360_ = lean_ctor_get(v_x_5349_, 0);
lean_inc(v_a_5360_);
lean_dec_ref_known(v_x_5349_, 1);
v___f_5361_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5361_, 0, v_a_5360_);
v___x_5362_ = lean_unsigned_to_nat(0u);
v___x_5363_ = 0;
v___x_5364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5364_, 0, v_a_5348_);
v___x_5365_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5362_, v___x_5363_, v___x_5364_, v___f_5361_);
return v___x_5365_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__2___boxed(lean_object* v_a_5366_, lean_object* v_x_5367_, lean_object* v___y_5368_){
_start:
{
lean_object* v_res_5369_; 
v_res_5369_ = l_Std_Async_Async_concurrently___redArg___lam__2(v_a_5366_, v_x_5367_);
return v_res_5369_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__3(lean_object* v_y_5370_, lean_object* v_prio_5371_, lean_object* v___f_5372_, lean_object* v_x_5373_){
_start:
{
if (lean_ptr_tag(v_x_5373_) == 0)
{
lean_object* v_a_5375_; lean_object* v___x_5377_; uint8_t v_isShared_5378_; uint8_t v_isSharedCheck_5383_; 
lean_dec_ref(v___f_5372_);
lean_dec(v_prio_5371_);
lean_dec_ref(v_y_5370_);
v_a_5375_ = lean_ctor_get(v_x_5373_, 0);
v_isSharedCheck_5383_ = !lean_is_exclusive(v_x_5373_);
if (v_isSharedCheck_5383_ == 0)
{
v___x_5377_ = v_x_5373_;
v_isShared_5378_ = v_isSharedCheck_5383_;
goto v_resetjp_5376_;
}
else
{
lean_inc(v_a_5375_);
lean_dec(v_x_5373_);
v___x_5377_ = lean_box(0);
v_isShared_5378_ = v_isSharedCheck_5383_;
goto v_resetjp_5376_;
}
v_resetjp_5376_:
{
lean_object* v___x_5380_; 
if (v_isShared_5378_ == 0)
{
v___x_5380_ = v___x_5377_;
goto v_reusejp_5379_;
}
else
{
lean_object* v_reuseFailAlloc_5382_; 
v_reuseFailAlloc_5382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5382_, 0, v_a_5375_);
v___x_5380_ = v_reuseFailAlloc_5382_;
goto v_reusejp_5379_;
}
v_reusejp_5379_:
{
lean_object* v___x_5381_; 
v___x_5381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5381_, 0, v___x_5380_);
return v___x_5381_;
}
}
}
else
{
lean_object* v_a_5384_; lean_object* v___x_5386_; uint8_t v_isShared_5387_; uint8_t v_isSharedCheck_5400_; 
v_a_5384_ = lean_ctor_get(v_x_5373_, 0);
v_isSharedCheck_5400_ = !lean_is_exclusive(v_x_5373_);
if (v_isSharedCheck_5400_ == 0)
{
v___x_5386_ = v_x_5373_;
v_isShared_5387_ = v_isSharedCheck_5400_;
goto v_resetjp_5385_;
}
else
{
lean_inc(v_a_5384_);
lean_dec(v_x_5373_);
v___x_5386_ = lean_box(0);
v_isShared_5387_ = v_isSharedCheck_5400_;
goto v_resetjp_5385_;
}
v_resetjp_5385_:
{
lean_object* v___f_5388_; lean_object* v___x_5389_; uint8_t v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; uint8_t v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5396_; 
v___f_5388_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_5388_, 0, v_a_5384_);
v___x_5389_ = lean_unsigned_to_nat(0u);
v___x_5390_ = 0;
v___x_5391_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5391_, 0, lean_box(0));
lean_closure_set(v___x_5391_, 1, v_y_5370_);
v___x_5392_ = lean_io_as_task(v___x_5391_, v_prio_5371_);
v___x_5393_ = 1;
v___x_5394_ = lean_task_bind(v___x_5392_, v___f_5372_, v___x_5389_, v___x_5393_);
if (v_isShared_5387_ == 0)
{
lean_ctor_set(v___x_5386_, 0, v___x_5394_);
v___x_5396_ = v___x_5386_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5399_; 
v_reuseFailAlloc_5399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5399_, 0, v___x_5394_);
v___x_5396_ = v_reuseFailAlloc_5399_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
lean_object* v___x_5397_; lean_object* v___x_5398_; 
v___x_5397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5397_, 0, v___x_5396_);
v___x_5398_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5389_, v___x_5390_, v___x_5397_, v___f_5388_);
return v___x_5398_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__3___boxed(lean_object* v_y_5401_, lean_object* v_prio_5402_, lean_object* v___f_5403_, lean_object* v_x_5404_, lean_object* v___y_5405_){
_start:
{
lean_object* v_res_5406_; 
v_res_5406_ = l_Std_Async_Async_concurrently___redArg___lam__3(v_y_5401_, v_prio_5402_, v___f_5403_, v_x_5404_);
return v_res_5406_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg(lean_object* v_x_5407_, lean_object* v_y_5408_, lean_object* v_prio_5409_){
_start:
{
lean_object* v___f_5411_; lean_object* v___f_5412_; lean_object* v___x_5413_; uint8_t v___x_5414_; lean_object* v___x_5415_; lean_object* v___x_5416_; uint8_t v___x_5417_; lean_object* v___x_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; 
v___f_5411_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
lean_inc(v_prio_5409_);
v___f_5412_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_5412_, 0, v_y_5408_);
lean_closure_set(v___f_5412_, 1, v_prio_5409_);
lean_closure_set(v___f_5412_, 2, v___f_5411_);
v___x_5413_ = lean_unsigned_to_nat(0u);
v___x_5414_ = 0;
v___x_5415_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5415_, 0, lean_box(0));
lean_closure_set(v___x_5415_, 1, v_x_5407_);
v___x_5416_ = lean_io_as_task(v___x_5415_, v_prio_5409_);
v___x_5417_ = 1;
v___x_5418_ = lean_task_bind(v___x_5416_, v___f_5411_, v___x_5413_, v___x_5417_);
v___x_5419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5419_, 0, v___x_5418_);
v___x_5420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5420_, 0, v___x_5419_);
v___x_5421_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5413_, v___x_5414_, v___x_5420_, v___f_5412_);
return v___x_5421_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___boxed(lean_object* v_x_5422_, lean_object* v_y_5423_, lean_object* v_prio_5424_, lean_object* v_a_5425_){
_start:
{
lean_object* v_res_5426_; 
v_res_5426_ = l_Std_Async_Async_concurrently___redArg(v_x_5422_, v_y_5423_, v_prio_5424_);
return v_res_5426_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently(lean_object* v_00_u03b1_5427_, lean_object* v_00_u03b2_5428_, lean_object* v_x_5429_, lean_object* v_y_5430_, lean_object* v_prio_5431_){
_start:
{
lean_object* v___f_5433_; lean_object* v___f_5434_; lean_object* v___x_5435_; uint8_t v___x_5436_; lean_object* v___x_5437_; lean_object* v___x_5438_; uint8_t v___x_5439_; lean_object* v___x_5440_; lean_object* v___x_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; 
v___f_5433_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
lean_inc(v_prio_5431_);
v___f_5434_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_5434_, 0, v_y_5430_);
lean_closure_set(v___f_5434_, 1, v_prio_5431_);
lean_closure_set(v___f_5434_, 2, v___f_5433_);
v___x_5435_ = lean_unsigned_to_nat(0u);
v___x_5436_ = 0;
v___x_5437_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5437_, 0, lean_box(0));
lean_closure_set(v___x_5437_, 1, v_x_5429_);
v___x_5438_ = lean_io_as_task(v___x_5437_, v_prio_5431_);
v___x_5439_ = 1;
v___x_5440_ = lean_task_bind(v___x_5438_, v___f_5433_, v___x_5435_, v___x_5439_);
v___x_5441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5441_, 0, v___x_5440_);
v___x_5442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5442_, 0, v___x_5441_);
v___x_5443_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5435_, v___x_5436_, v___x_5442_, v___f_5434_);
return v___x_5443_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___boxed(lean_object* v_00_u03b1_5444_, lean_object* v_00_u03b2_5445_, lean_object* v_x_5446_, lean_object* v_y_5447_, lean_object* v_prio_5448_, lean_object* v_a_5449_){
_start:
{
lean_object* v_res_5450_; 
v_res_5450_ = l_Std_Async_Async_concurrently(v_00_u03b1_5444_, v_00_u03b2_5445_, v_x_5446_, v_y_5447_, v_prio_5448_);
return v_res_5450_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__1(lean_object* v_x_5451_){
_start:
{
if (lean_ptr_tag(v_x_5451_) == 0)
{
lean_object* v_a_5453_; lean_object* v___x_5455_; uint8_t v_isShared_5456_; uint8_t v_isSharedCheck_5461_; 
v_a_5453_ = lean_ctor_get(v_x_5451_, 0);
v_isSharedCheck_5461_ = !lean_is_exclusive(v_x_5451_);
if (v_isSharedCheck_5461_ == 0)
{
v___x_5455_ = v_x_5451_;
v_isShared_5456_ = v_isSharedCheck_5461_;
goto v_resetjp_5454_;
}
else
{
lean_inc(v_a_5453_);
lean_dec(v_x_5451_);
v___x_5455_ = lean_box(0);
v_isShared_5456_ = v_isSharedCheck_5461_;
goto v_resetjp_5454_;
}
v_resetjp_5454_:
{
lean_object* v___x_5458_; 
if (v_isShared_5456_ == 0)
{
v___x_5458_ = v___x_5455_;
goto v_reusejp_5457_;
}
else
{
lean_object* v_reuseFailAlloc_5460_; 
v_reuseFailAlloc_5460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5460_, 0, v_a_5453_);
v___x_5458_ = v_reuseFailAlloc_5460_;
goto v_reusejp_5457_;
}
v_reusejp_5457_:
{
lean_object* v___x_5459_; 
v___x_5459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5459_, 0, v___x_5458_);
return v___x_5459_;
}
}
}
else
{
lean_object* v_a_5462_; lean_object* v___x_5463_; 
v_a_5462_ = lean_ctor_get(v_x_5451_, 0);
lean_inc(v_a_5462_);
lean_dec_ref_known(v_x_5451_, 1);
v___x_5463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5463_, 0, v_a_5462_);
return v___x_5463_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__1___boxed(lean_object* v_x_5464_, lean_object* v___y_5465_){
_start:
{
lean_object* v_res_5466_; 
v_res_5466_ = l_Std_Async_Async_race___redArg___lam__1(v_x_5464_);
return v_res_5466_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Async_Async_race___redArg___lam__0(lean_object* v_a_5467_){
_start:
{
uint8_t v_tag_5468_; 
v_tag_5468_ = 1;
struct lean_results_1 _res = {v_a_5467_, v_tag_5468_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__0___boxed(lean_object* v_a_5469_){
_start:
{
lean_object* v_res_5470_; 
{
struct lean_results_1 _res = l_Std_Async_Async_race___redArg___lam__0(v_a_5469_);
v_res_5470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5470_, 0, _res.v0);
}
return v_res_5470_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__3(lean_object* v_a_5471_, lean_object* v_value_5472_){
_start:
{
lean_object* v___x_5474_; 
v___x_5474_ = lean_io_promise_resolve(v_value_5472_, v_a_5471_);
return v___x_5474_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__3___boxed(lean_object* v_a_5475_, lean_object* v_value_5476_, lean_object* v___y_5477_){
_start:
{
lean_object* v_res_5478_; 
v_res_5478_ = l_Std_Async_Async_race___redArg___lam__3(v_a_5475_, v_value_5476_);
lean_dec(v_a_5475_);
return v_res_5478_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__2(lean_object* v_a_5479_, lean_object* v___f_5480_, lean_object* v___f_5481_, lean_object* v_x_5482_){
_start:
{
if (lean_ptr_tag(v_x_5482_) == 0)
{
lean_object* v_a_5484_; lean_object* v___x_5486_; uint8_t v_isShared_5487_; uint8_t v_isSharedCheck_5492_; 
lean_dec_ref(v___f_5481_);
lean_dec_ref(v___f_5480_);
v_a_5484_ = lean_ctor_get(v_x_5482_, 0);
v_isSharedCheck_5492_ = !lean_is_exclusive(v_x_5482_);
if (v_isSharedCheck_5492_ == 0)
{
v___x_5486_ = v_x_5482_;
v_isShared_5487_ = v_isSharedCheck_5492_;
goto v_resetjp_5485_;
}
else
{
lean_inc(v_a_5484_);
lean_dec(v_x_5482_);
v___x_5486_ = lean_box(0);
v_isShared_5487_ = v_isSharedCheck_5492_;
goto v_resetjp_5485_;
}
v_resetjp_5485_:
{
lean_object* v___x_5489_; 
if (v_isShared_5487_ == 0)
{
v___x_5489_ = v___x_5486_;
goto v_reusejp_5488_;
}
else
{
lean_object* v_reuseFailAlloc_5491_; 
v_reuseFailAlloc_5491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5491_, 0, v_a_5484_);
v___x_5489_ = v_reuseFailAlloc_5491_;
goto v_reusejp_5488_;
}
v_reusejp_5488_:
{
lean_object* v___x_5490_; 
v___x_5490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5490_, 0, v___x_5489_);
return v___x_5490_;
}
}
}
else
{
lean_object* v___x_5493_; uint8_t v___x_5494_; lean_object* v___x_5495_; uint8_t v___x_5496_; lean_object* v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; 
lean_dec_ref_known(v_x_5482_, 1);
v___x_5493_ = lean_unsigned_to_nat(0u);
v___x_5494_ = 0;
v___x_5495_ = l_IO_Promise_result_x21___redArg(v_a_5479_);
v___x_5496_ = 1;
v___x_5497_ = lean_task_map(v___f_5480_, v___x_5495_, v___x_5493_, v___x_5496_);
v___x_5498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5498_, 0, v___x_5497_);
v___x_5499_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5493_, v___x_5494_, v___x_5498_, v___f_5481_);
return v___x_5499_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__2___boxed(lean_object* v_a_5500_, lean_object* v___f_5501_, lean_object* v___f_5502_, lean_object* v_x_5503_, lean_object* v___y_5504_){
_start:
{
lean_object* v_res_5505_; 
v_res_5505_ = l_Std_Async_Async_race___redArg___lam__2(v_a_5500_, v___f_5501_, v___f_5502_, v_x_5503_);
lean_dec(v_a_5500_);
return v_res_5505_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__4(lean_object* v_a_5506_, lean_object* v___x_5507_, lean_object* v___x_5508_, uint8_t v___x_5509_, lean_object* v___f_5510_, lean_object* v_x_5511_){
_start:
{
if (lean_ptr_tag(v_x_5511_) == 0)
{
lean_object* v_a_5513_; lean_object* v___x_5515_; uint8_t v_isShared_5516_; uint8_t v_isSharedCheck_5521_; 
lean_dec_ref(v___f_5510_);
lean_dec(v___x_5508_);
lean_dec_ref(v___x_5507_);
lean_dec_ref(v_a_5506_);
v_a_5513_ = lean_ctor_get(v_x_5511_, 0);
v_isSharedCheck_5521_ = !lean_is_exclusive(v_x_5511_);
if (v_isSharedCheck_5521_ == 0)
{
v___x_5515_ = v_x_5511_;
v_isShared_5516_ = v_isSharedCheck_5521_;
goto v_resetjp_5514_;
}
else
{
lean_inc(v_a_5513_);
lean_dec(v_x_5511_);
v___x_5515_ = lean_box(0);
v_isShared_5516_ = v_isSharedCheck_5521_;
goto v_resetjp_5514_;
}
v_resetjp_5514_:
{
lean_object* v___x_5518_; 
if (v_isShared_5516_ == 0)
{
v___x_5518_ = v___x_5515_;
goto v_reusejp_5517_;
}
else
{
lean_object* v_reuseFailAlloc_5520_; 
v_reuseFailAlloc_5520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5520_, 0, v_a_5513_);
v___x_5518_ = v_reuseFailAlloc_5520_;
goto v_reusejp_5517_;
}
v_reusejp_5517_:
{
lean_object* v___x_5519_; 
v___x_5519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5519_, 0, v___x_5518_);
return v___x_5519_;
}
}
}
else
{
lean_object* v___x_5523_; uint8_t v_isShared_5524_; uint8_t v_isSharedCheck_5531_; 
v_isSharedCheck_5531_ = !lean_is_exclusive(v_x_5511_);
if (v_isSharedCheck_5531_ == 0)
{
lean_object* v_unused_5532_; 
v_unused_5532_ = lean_ctor_get(v_x_5511_, 0);
lean_dec(v_unused_5532_);
v___x_5523_ = v_x_5511_;
v_isShared_5524_ = v_isSharedCheck_5531_;
goto v_resetjp_5522_;
}
else
{
lean_dec(v_x_5511_);
v___x_5523_ = lean_box(0);
v_isShared_5524_ = v_isSharedCheck_5531_;
goto v_resetjp_5522_;
}
v_resetjp_5522_:
{
lean_object* v___x_5525_; lean_object* v___x_5527_; 
lean_inc(v___x_5508_);
v___x_5525_ = l_BaseIO_chainTask___redArg(v_a_5506_, v___x_5507_, v___x_5508_, v___x_5509_);
if (v_isShared_5524_ == 0)
{
lean_ctor_set(v___x_5523_, 0, v___x_5525_);
v___x_5527_ = v___x_5523_;
goto v_reusejp_5526_;
}
else
{
lean_object* v_reuseFailAlloc_5530_; 
v_reuseFailAlloc_5530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5530_, 0, v___x_5525_);
v___x_5527_ = v_reuseFailAlloc_5530_;
goto v_reusejp_5526_;
}
v_reusejp_5526_:
{
lean_object* v___x_5528_; lean_object* v___x_5529_; 
v___x_5528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5528_, 0, v___x_5527_);
v___x_5529_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5508_, v___x_5509_, v___x_5528_, v___f_5510_);
return v___x_5529_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__4___boxed(lean_object* v_a_5533_, lean_object* v___x_5534_, lean_object* v___x_5535_, lean_object* v___x_5536_, lean_object* v___f_5537_, lean_object* v_x_5538_, lean_object* v___y_5539_){
_start:
{
uint8_t v___x_1316__boxed_5540_; lean_object* v_res_5541_; 
v___x_1316__boxed_5540_ = lean_unbox(v___x_5536_);
v_res_5541_ = l_Std_Async_Async_race___redArg___lam__4(v_a_5533_, v___x_5534_, v___x_5535_, v___x_1316__boxed_5540_, v___f_5537_, v_x_5538_);
return v_res_5541_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__5(lean_object* v___f_5542_, lean_object* v___f_5543_, lean_object* v___f_5544_, lean_object* v_a_5545_, lean_object* v_x_5546_){
_start:
{
if (lean_ptr_tag(v_x_5546_) == 0)
{
lean_object* v_a_5548_; lean_object* v___x_5550_; uint8_t v_isShared_5551_; uint8_t v_isSharedCheck_5556_; 
lean_dec_ref(v_a_5545_);
lean_dec_ref(v___f_5544_);
lean_dec_ref(v___f_5543_);
lean_dec(v___f_5542_);
v_a_5548_ = lean_ctor_get(v_x_5546_, 0);
v_isSharedCheck_5556_ = !lean_is_exclusive(v_x_5546_);
if (v_isSharedCheck_5556_ == 0)
{
v___x_5550_ = v_x_5546_;
v_isShared_5551_ = v_isSharedCheck_5556_;
goto v_resetjp_5549_;
}
else
{
lean_inc(v_a_5548_);
lean_dec(v_x_5546_);
v___x_5550_ = lean_box(0);
v_isShared_5551_ = v_isSharedCheck_5556_;
goto v_resetjp_5549_;
}
v_resetjp_5549_:
{
lean_object* v___x_5553_; 
if (v_isShared_5551_ == 0)
{
v___x_5553_ = v___x_5550_;
goto v_reusejp_5552_;
}
else
{
lean_object* v_reuseFailAlloc_5555_; 
v_reuseFailAlloc_5555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5555_, 0, v_a_5548_);
v___x_5553_ = v_reuseFailAlloc_5555_;
goto v_reusejp_5552_;
}
v_reusejp_5552_:
{
lean_object* v___x_5554_; 
v___x_5554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5554_, 0, v___x_5553_);
return v___x_5554_;
}
}
}
else
{
lean_object* v_a_5557_; lean_object* v___x_5559_; uint8_t v_isShared_5560_; uint8_t v_isSharedCheck_5573_; 
v_a_5557_ = lean_ctor_get(v_x_5546_, 0);
v_isSharedCheck_5573_ = !lean_is_exclusive(v_x_5546_);
if (v_isSharedCheck_5573_ == 0)
{
v___x_5559_ = v_x_5546_;
v_isShared_5560_ = v_isSharedCheck_5573_;
goto v_resetjp_5558_;
}
else
{
lean_inc(v_a_5557_);
lean_dec(v_x_5546_);
v___x_5559_ = lean_box(0);
v_isShared_5560_ = v_isSharedCheck_5573_;
goto v_resetjp_5558_;
}
v_resetjp_5558_:
{
lean_object* v___x_5561_; lean_object* v___x_5562_; lean_object* v___x_5563_; uint8_t v___x_5564_; lean_object* v___x_5565_; lean_object* v___f_5566_; lean_object* v___x_5567_; lean_object* v___x_5569_; 
v___x_5561_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_5561_, 0, lean_box(0));
lean_closure_set(v___x_5561_, 1, lean_box(0));
lean_closure_set(v___x_5561_, 2, v___f_5542_);
lean_closure_set(v___x_5561_, 3, lean_box(0));
v___x_5562_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_5562_, 0, lean_box(0));
lean_closure_set(v___x_5562_, 1, lean_box(0));
lean_closure_set(v___x_5562_, 2, lean_box(0));
lean_closure_set(v___x_5562_, 3, v___x_5561_);
lean_closure_set(v___x_5562_, 4, v___f_5543_);
v___x_5563_ = lean_unsigned_to_nat(0u);
v___x_5564_ = 0;
v___x_5565_ = lean_box(v___x_5564_);
lean_inc_ref(v___x_5562_);
v___f_5566_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_5566_, 0, v_a_5557_);
lean_closure_set(v___f_5566_, 1, v___x_5562_);
lean_closure_set(v___f_5566_, 2, v___x_5563_);
lean_closure_set(v___f_5566_, 3, v___x_5565_);
lean_closure_set(v___f_5566_, 4, v___f_5544_);
v___x_5567_ = l_BaseIO_chainTask___redArg(v_a_5545_, v___x_5562_, v___x_5563_, v___x_5564_);
if (v_isShared_5560_ == 0)
{
lean_ctor_set(v___x_5559_, 0, v___x_5567_);
v___x_5569_ = v___x_5559_;
goto v_reusejp_5568_;
}
else
{
lean_object* v_reuseFailAlloc_5572_; 
v_reuseFailAlloc_5572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5572_, 0, v___x_5567_);
v___x_5569_ = v_reuseFailAlloc_5572_;
goto v_reusejp_5568_;
}
v_reusejp_5568_:
{
lean_object* v___x_5570_; lean_object* v___x_5571_; 
v___x_5570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5570_, 0, v___x_5569_);
v___x_5571_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5563_, v___x_5564_, v___x_5570_, v___f_5566_);
return v___x_5571_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__5___boxed(lean_object* v___f_5574_, lean_object* v___f_5575_, lean_object* v___f_5576_, lean_object* v_a_5577_, lean_object* v_x_5578_, lean_object* v___y_5579_){
_start:
{
lean_object* v_res_5580_; 
v_res_5580_ = l_Std_Async_Async_race___redArg___lam__5(v___f_5574_, v___f_5575_, v___f_5576_, v_a_5577_, v_x_5578_);
return v_res_5580_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__6(lean_object* v___f_5581_, lean_object* v___f_5582_, lean_object* v___f_5583_, lean_object* v_y_5584_, lean_object* v_prio_5585_, lean_object* v___f_5586_, lean_object* v_x_5587_){
_start:
{
if (lean_ptr_tag(v_x_5587_) == 0)
{
lean_object* v_a_5589_; lean_object* v___x_5591_; uint8_t v_isShared_5592_; uint8_t v_isSharedCheck_5597_; 
lean_dec_ref(v___f_5586_);
lean_dec(v_prio_5585_);
lean_dec_ref(v_y_5584_);
lean_dec_ref(v___f_5583_);
lean_dec_ref(v___f_5582_);
lean_dec(v___f_5581_);
v_a_5589_ = lean_ctor_get(v_x_5587_, 0);
v_isSharedCheck_5597_ = !lean_is_exclusive(v_x_5587_);
if (v_isSharedCheck_5597_ == 0)
{
v___x_5591_ = v_x_5587_;
v_isShared_5592_ = v_isSharedCheck_5597_;
goto v_resetjp_5590_;
}
else
{
lean_inc(v_a_5589_);
lean_dec(v_x_5587_);
v___x_5591_ = lean_box(0);
v_isShared_5592_ = v_isSharedCheck_5597_;
goto v_resetjp_5590_;
}
v_resetjp_5590_:
{
lean_object* v___x_5594_; 
if (v_isShared_5592_ == 0)
{
v___x_5594_ = v___x_5591_;
goto v_reusejp_5593_;
}
else
{
lean_object* v_reuseFailAlloc_5596_; 
v_reuseFailAlloc_5596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5596_, 0, v_a_5589_);
v___x_5594_ = v_reuseFailAlloc_5596_;
goto v_reusejp_5593_;
}
v_reusejp_5593_:
{
lean_object* v___x_5595_; 
v___x_5595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5595_, 0, v___x_5594_);
return v___x_5595_;
}
}
}
else
{
lean_object* v_a_5598_; lean_object* v___x_5600_; uint8_t v_isShared_5601_; uint8_t v_isSharedCheck_5614_; 
v_a_5598_ = lean_ctor_get(v_x_5587_, 0);
v_isSharedCheck_5614_ = !lean_is_exclusive(v_x_5587_);
if (v_isSharedCheck_5614_ == 0)
{
v___x_5600_ = v_x_5587_;
v_isShared_5601_ = v_isSharedCheck_5614_;
goto v_resetjp_5599_;
}
else
{
lean_inc(v_a_5598_);
lean_dec(v_x_5587_);
v___x_5600_ = lean_box(0);
v_isShared_5601_ = v_isSharedCheck_5614_;
goto v_resetjp_5599_;
}
v_resetjp_5599_:
{
lean_object* v___f_5602_; lean_object* v___x_5603_; uint8_t v___x_5604_; lean_object* v___x_5605_; lean_object* v___x_5606_; uint8_t v___x_5607_; lean_object* v___x_5608_; lean_object* v___x_5610_; 
v___f_5602_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__5___boxed), 6, 4);
lean_closure_set(v___f_5602_, 0, v___f_5581_);
lean_closure_set(v___f_5602_, 1, v___f_5582_);
lean_closure_set(v___f_5602_, 2, v___f_5583_);
lean_closure_set(v___f_5602_, 3, v_a_5598_);
v___x_5603_ = lean_unsigned_to_nat(0u);
v___x_5604_ = 0;
v___x_5605_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5605_, 0, lean_box(0));
lean_closure_set(v___x_5605_, 1, v_y_5584_);
v___x_5606_ = lean_io_as_task(v___x_5605_, v_prio_5585_);
v___x_5607_ = 1;
v___x_5608_ = lean_task_bind(v___x_5606_, v___f_5586_, v___x_5603_, v___x_5607_);
if (v_isShared_5601_ == 0)
{
lean_ctor_set(v___x_5600_, 0, v___x_5608_);
v___x_5610_ = v___x_5600_;
goto v_reusejp_5609_;
}
else
{
lean_object* v_reuseFailAlloc_5613_; 
v_reuseFailAlloc_5613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5613_, 0, v___x_5608_);
v___x_5610_ = v_reuseFailAlloc_5613_;
goto v_reusejp_5609_;
}
v_reusejp_5609_:
{
lean_object* v___x_5611_; lean_object* v___x_5612_; 
v___x_5611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5611_, 0, v___x_5610_);
v___x_5612_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5603_, v___x_5604_, v___x_5611_, v___f_5602_);
return v___x_5612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__6___boxed(lean_object* v___f_5615_, lean_object* v___f_5616_, lean_object* v___f_5617_, lean_object* v_y_5618_, lean_object* v_prio_5619_, lean_object* v___f_5620_, lean_object* v_x_5621_, lean_object* v___y_5622_){
_start:
{
lean_object* v_res_5623_; 
v_res_5623_ = l_Std_Async_Async_race___redArg___lam__6(v___f_5615_, v___f_5616_, v___f_5617_, v_y_5618_, v_prio_5619_, v___f_5620_, v_x_5621_);
return v_res_5623_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__7(lean_object* v___f_5624_, lean_object* v___f_5625_, lean_object* v___f_5626_, lean_object* v_y_5627_, lean_object* v_prio_5628_, lean_object* v___f_5629_, lean_object* v_x_5630_, lean_object* v___f_5631_, lean_object* v_x_5632_){
_start:
{
if (lean_ptr_tag(v_x_5632_) == 0)
{
lean_object* v_a_5634_; lean_object* v___x_5636_; uint8_t v_isShared_5637_; uint8_t v_isSharedCheck_5642_; 
lean_dec_ref(v___f_5631_);
lean_dec_ref(v_x_5630_);
lean_dec_ref(v___f_5629_);
lean_dec(v_prio_5628_);
lean_dec_ref(v_y_5627_);
lean_dec(v___f_5626_);
lean_dec_ref(v___f_5625_);
lean_dec_ref(v___f_5624_);
v_a_5634_ = lean_ctor_get(v_x_5632_, 0);
v_isSharedCheck_5642_ = !lean_is_exclusive(v_x_5632_);
if (v_isSharedCheck_5642_ == 0)
{
v___x_5636_ = v_x_5632_;
v_isShared_5637_ = v_isSharedCheck_5642_;
goto v_resetjp_5635_;
}
else
{
lean_inc(v_a_5634_);
lean_dec(v_x_5632_);
v___x_5636_ = lean_box(0);
v_isShared_5637_ = v_isSharedCheck_5642_;
goto v_resetjp_5635_;
}
v_resetjp_5635_:
{
lean_object* v___x_5639_; 
if (v_isShared_5637_ == 0)
{
v___x_5639_ = v___x_5636_;
goto v_reusejp_5638_;
}
else
{
lean_object* v_reuseFailAlloc_5641_; 
v_reuseFailAlloc_5641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5641_, 0, v_a_5634_);
v___x_5639_ = v_reuseFailAlloc_5641_;
goto v_reusejp_5638_;
}
v_reusejp_5638_:
{
lean_object* v___x_5640_; 
v___x_5640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5640_, 0, v___x_5639_);
return v___x_5640_;
}
}
}
else
{
lean_object* v_a_5643_; lean_object* v___x_5645_; uint8_t v_isShared_5646_; uint8_t v_isSharedCheck_5661_; 
v_a_5643_ = lean_ctor_get(v_x_5632_, 0);
v_isSharedCheck_5661_ = !lean_is_exclusive(v_x_5632_);
if (v_isSharedCheck_5661_ == 0)
{
v___x_5645_ = v_x_5632_;
v_isShared_5646_ = v_isSharedCheck_5661_;
goto v_resetjp_5644_;
}
else
{
lean_inc(v_a_5643_);
lean_dec(v_x_5632_);
v___x_5645_ = lean_box(0);
v_isShared_5646_ = v_isSharedCheck_5661_;
goto v_resetjp_5644_;
}
v_resetjp_5644_:
{
lean_object* v___f_5647_; lean_object* v___f_5648_; lean_object* v___f_5649_; lean_object* v___x_5650_; uint8_t v___x_5651_; lean_object* v___x_5652_; lean_object* v___x_5653_; uint8_t v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5657_; 
lean_inc(v_a_5643_);
v___f_5647_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_5647_, 0, v_a_5643_);
v___f_5648_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_5648_, 0, v_a_5643_);
lean_closure_set(v___f_5648_, 1, v___f_5624_);
lean_closure_set(v___f_5648_, 2, v___f_5625_);
lean_inc(v_prio_5628_);
v___f_5649_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_5649_, 0, v___f_5626_);
lean_closure_set(v___f_5649_, 1, v___f_5647_);
lean_closure_set(v___f_5649_, 2, v___f_5648_);
lean_closure_set(v___f_5649_, 3, v_y_5627_);
lean_closure_set(v___f_5649_, 4, v_prio_5628_);
lean_closure_set(v___f_5649_, 5, v___f_5629_);
v___x_5650_ = lean_unsigned_to_nat(0u);
v___x_5651_ = 0;
v___x_5652_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5652_, 0, lean_box(0));
lean_closure_set(v___x_5652_, 1, v_x_5630_);
v___x_5653_ = lean_io_as_task(v___x_5652_, v_prio_5628_);
v___x_5654_ = 1;
v___x_5655_ = lean_task_bind(v___x_5653_, v___f_5631_, v___x_5650_, v___x_5654_);
if (v_isShared_5646_ == 0)
{
lean_ctor_set(v___x_5645_, 0, v___x_5655_);
v___x_5657_ = v___x_5645_;
goto v_reusejp_5656_;
}
else
{
lean_object* v_reuseFailAlloc_5660_; 
v_reuseFailAlloc_5660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5660_, 0, v___x_5655_);
v___x_5657_ = v_reuseFailAlloc_5660_;
goto v_reusejp_5656_;
}
v_reusejp_5656_:
{
lean_object* v___x_5658_; lean_object* v___x_5659_; 
v___x_5658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5658_, 0, v___x_5657_);
v___x_5659_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5650_, v___x_5651_, v___x_5658_, v___f_5649_);
return v___x_5659_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__7___boxed(lean_object* v___f_5662_, lean_object* v___f_5663_, lean_object* v___f_5664_, lean_object* v_y_5665_, lean_object* v_prio_5666_, lean_object* v___f_5667_, lean_object* v_x_5668_, lean_object* v___f_5669_, lean_object* v_x_5670_, lean_object* v___y_5671_){
_start:
{
lean_object* v_res_5672_; 
v_res_5672_ = l_Std_Async_Async_race___redArg___lam__7(v___f_5662_, v___f_5663_, v___f_5664_, v_y_5665_, v_prio_5666_, v___f_5667_, v_x_5668_, v___f_5669_, v_x_5670_);
return v_res_5672_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg(lean_object* v_x_5675_, lean_object* v_y_5676_, lean_object* v_prio_5677_){
_start:
{
lean_object* v___f_5679_; lean_object* v___f_5680_; lean_object* v___f_5681_; lean_object* v___f_5682_; lean_object* v___f_5683_; lean_object* v___x_5684_; uint8_t v___x_5685_; lean_object* v___x_5686_; lean_object* v___x_5687_; lean_object* v___x_5688_; lean_object* v___x_5689_; 
v___f_5679_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5680_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_5681_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_5682_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_5683_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_5683_, 0, v___f_5681_);
lean_closure_set(v___f_5683_, 1, v___f_5680_);
lean_closure_set(v___f_5683_, 2, v___f_5682_);
lean_closure_set(v___f_5683_, 3, v_y_5676_);
lean_closure_set(v___f_5683_, 4, v_prio_5677_);
lean_closure_set(v___f_5683_, 5, v___f_5679_);
lean_closure_set(v___f_5683_, 6, v_x_5675_);
lean_closure_set(v___f_5683_, 7, v___f_5679_);
v___x_5684_ = lean_unsigned_to_nat(0u);
v___x_5685_ = 0;
v___x_5686_ = lean_io_promise_new();
v___x_5687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5687_, 0, v___x_5686_);
v___x_5688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5688_, 0, v___x_5687_);
v___x_5689_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5684_, v___x_5685_, v___x_5688_, v___f_5683_);
return v___x_5689_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___boxed(lean_object* v_x_5690_, lean_object* v_y_5691_, lean_object* v_prio_5692_, lean_object* v_a_5693_){
_start:
{
lean_object* v_res_5694_; 
v_res_5694_ = l_Std_Async_Async_race___redArg(v_x_5690_, v_y_5691_, v_prio_5692_);
return v_res_5694_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race(lean_object* v_00_u03b1_5695_, lean_object* v_inst_5696_, lean_object* v_x_5697_, lean_object* v_y_5698_, lean_object* v_prio_5699_){
_start:
{
lean_object* v___f_5701_; lean_object* v___f_5702_; lean_object* v___f_5703_; lean_object* v___f_5704_; lean_object* v___f_5705_; lean_object* v___x_5706_; uint8_t v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; 
v___f_5701_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5702_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_5703_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_5704_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_5705_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_5705_, 0, v___f_5703_);
lean_closure_set(v___f_5705_, 1, v___f_5702_);
lean_closure_set(v___f_5705_, 2, v___f_5704_);
lean_closure_set(v___f_5705_, 3, v_y_5698_);
lean_closure_set(v___f_5705_, 4, v_prio_5699_);
lean_closure_set(v___f_5705_, 5, v___f_5701_);
lean_closure_set(v___f_5705_, 6, v_x_5697_);
lean_closure_set(v___f_5705_, 7, v___f_5701_);
v___x_5706_ = lean_unsigned_to_nat(0u);
v___x_5707_ = 0;
v___x_5708_ = lean_io_promise_new();
v___x_5709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5709_, 0, v___x_5708_);
v___x_5710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5710_, 0, v___x_5709_);
v___x_5711_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5706_, v___x_5707_, v___x_5710_, v___f_5705_);
return v___x_5711_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___boxed(lean_object* v_00_u03b1_5712_, lean_object* v_inst_5713_, lean_object* v_x_5714_, lean_object* v_y_5715_, lean_object* v_prio_5716_, lean_object* v_a_5717_){
_start:
{
lean_object* v_res_5718_; 
v_res_5718_ = l_Std_Async_Async_race(v_00_u03b1_5712_, v_inst_5713_, v_x_5714_, v_y_5715_, v_prio_5716_);
lean_dec(v_inst_5713_);
return v_res_5718_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__1(lean_object* v_prio_5719_, lean_object* v___f_5720_, lean_object* v_x_5721_){
_start:
{
lean_object* v___x_5723_; lean_object* v___x_5724_; lean_object* v___x_5725_; uint8_t v___x_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; 
v___x_5723_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5723_, 0, lean_box(0));
lean_closure_set(v___x_5723_, 1, v_x_5721_);
v___x_5724_ = lean_io_as_task(v___x_5723_, v_prio_5719_);
v___x_5725_ = lean_unsigned_to_nat(0u);
v___x_5726_ = 1;
v___x_5727_ = lean_task_bind(v___x_5724_, v___f_5720_, v___x_5725_, v___x_5726_);
v___x_5728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5728_, 0, v___x_5727_);
v___x_5729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5729_, 0, v___x_5728_);
return v___x_5729_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__1___boxed(lean_object* v_prio_5730_, lean_object* v___f_5731_, lean_object* v_x_5732_, lean_object* v___y_5733_){
_start:
{
lean_object* v_res_5734_; 
v_res_5734_ = l_Std_Async_Async_concurrentlyAll___redArg___lam__1(v_prio_5730_, v___f_5731_, v_x_5732_);
return v_res_5734_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__0(lean_object* v___x_5736_, lean_object* v_x_5737_){
_start:
{
if (lean_ptr_tag(v_x_5737_) == 0)
{
lean_object* v_a_5739_; lean_object* v___x_5741_; uint8_t v_isShared_5742_; uint8_t v_isSharedCheck_5747_; 
lean_dec_ref(v___x_5736_);
v_a_5739_ = lean_ctor_get(v_x_5737_, 0);
v_isSharedCheck_5747_ = !lean_is_exclusive(v_x_5737_);
if (v_isSharedCheck_5747_ == 0)
{
v___x_5741_ = v_x_5737_;
v_isShared_5742_ = v_isSharedCheck_5747_;
goto v_resetjp_5740_;
}
else
{
lean_inc(v_a_5739_);
lean_dec(v_x_5737_);
v___x_5741_ = lean_box(0);
v_isShared_5742_ = v_isSharedCheck_5747_;
goto v_resetjp_5740_;
}
v_resetjp_5740_:
{
lean_object* v___x_5744_; 
if (v_isShared_5742_ == 0)
{
v___x_5744_ = v___x_5741_;
goto v_reusejp_5743_;
}
else
{
lean_object* v_reuseFailAlloc_5746_; 
v_reuseFailAlloc_5746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5746_, 0, v_a_5739_);
v___x_5744_ = v_reuseFailAlloc_5746_;
goto v_reusejp_5743_;
}
v_reusejp_5743_:
{
lean_object* v___x_5745_; 
v___x_5745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5745_, 0, v___x_5744_);
return v___x_5745_;
}
}
}
else
{
lean_object* v_a_5748_; lean_object* v___x_5749_; size_t v_sz_5750_; size_t v___x_5751_; lean_object* v___x_166__overap_5752_; lean_object* v___x_5753_; 
v_a_5748_ = lean_ctor_get(v_x_5737_, 0);
lean_inc(v_a_5748_);
lean_dec_ref_known(v_x_5737_, 1);
v___x_5749_ = ((lean_object*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__0___closed__0));
v_sz_5750_ = lean_array_size(v_a_5748_);
v___x_5751_ = ((size_t)0ULL);
v___x_166__overap_5752_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5736_, v___x_5749_, v_sz_5750_, v___x_5751_, v_a_5748_);
v___x_5753_ = lean_apply_1(v___x_166__overap_5752_, lean_box(0));
return v___x_5753_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__0___boxed(lean_object* v___x_5754_, lean_object* v_x_5755_, lean_object* v___y_5756_){
_start:
{
lean_object* v_res_5757_; 
v_res_5757_ = l_Std_Async_Async_concurrentlyAll___redArg___lam__0(v___x_5754_, v_x_5755_);
return v_res_5757_;
}
}
static lean_object* _init_l_Std_Async_Async_concurrentlyAll___redArg___closed__0(void){
_start:
{
lean_object* v___x_5758_; lean_object* v___f_5759_; 
v___x_5758_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_5759_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5759_, 0, v___x_5758_);
return v___f_5759_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg(lean_object* v_xs_5760_, lean_object* v_prio_5761_){
_start:
{
lean_object* v___f_5763_; lean_object* v___f_5764_; lean_object* v___x_5765_; lean_object* v___f_5766_; lean_object* v___x_5767_; uint8_t v___x_5768_; size_t v_sz_5769_; size_t v___x_5770_; lean_object* v___x_99__overap_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; 
v___f_5763_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5764_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_5764_, 0, v_prio_5761_);
lean_closure_set(v___f_5764_, 1, v___f_5763_);
v___x_5765_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_5766_ = lean_obj_once(&l_Std_Async_Async_concurrentlyAll___redArg___closed__0, &l_Std_Async_Async_concurrentlyAll___redArg___closed__0_once, _init_l_Std_Async_Async_concurrentlyAll___redArg___closed__0);
v___x_5767_ = lean_unsigned_to_nat(0u);
v___x_5768_ = 0;
v_sz_5769_ = lean_array_size(v_xs_5760_);
v___x_5770_ = ((size_t)0ULL);
v___x_99__overap_5771_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5765_, v___f_5764_, v_sz_5769_, v___x_5770_, v_xs_5760_);
v___x_5772_ = lean_apply_1(v___x_99__overap_5771_, lean_box(0));
v___x_5773_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5767_, v___x_5768_, v___x_5772_, v___f_5766_);
return v___x_5773_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___boxed(lean_object* v_xs_5774_, lean_object* v_prio_5775_, lean_object* v_a_5776_){
_start:
{
lean_object* v_res_5777_; 
v_res_5777_ = l_Std_Async_Async_concurrentlyAll___redArg(v_xs_5774_, v_prio_5775_);
return v_res_5777_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll(lean_object* v_00_u03b1_5778_, lean_object* v_xs_5779_, lean_object* v_prio_5780_){
_start:
{
lean_object* v___f_5782_; lean_object* v___f_5783_; lean_object* v___x_5784_; lean_object* v___f_5785_; lean_object* v___x_5786_; uint8_t v___x_5787_; size_t v_sz_5788_; size_t v___x_5789_; lean_object* v___x_136__overap_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; 
v___f_5782_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5783_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_5783_, 0, v_prio_5780_);
lean_closure_set(v___f_5783_, 1, v___f_5782_);
v___x_5784_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_5785_ = lean_obj_once(&l_Std_Async_Async_concurrentlyAll___redArg___closed__0, &l_Std_Async_Async_concurrentlyAll___redArg___closed__0_once, _init_l_Std_Async_Async_concurrentlyAll___redArg___closed__0);
v___x_5786_ = lean_unsigned_to_nat(0u);
v___x_5787_ = 0;
v_sz_5788_ = lean_array_size(v_xs_5779_);
v___x_5789_ = ((size_t)0ULL);
v___x_136__overap_5790_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5784_, v___f_5783_, v_sz_5788_, v___x_5789_, v_xs_5779_);
v___x_5791_ = lean_apply_1(v___x_136__overap_5790_, lean_box(0));
v___x_5792_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5786_, v___x_5787_, v___x_5791_, v___f_5785_);
return v___x_5792_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___boxed(lean_object* v_00_u03b1_5793_, lean_object* v_xs_5794_, lean_object* v_prio_5795_, lean_object* v_a_5796_){
_start:
{
lean_object* v_res_5797_; 
v_res_5797_ = l_Std_Async_Async_concurrentlyAll(v_00_u03b1_5793_, v_xs_5794_, v_prio_5795_);
return v_res_5797_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__3(lean_object* v_a_5798_, lean_object* v___f_5799_, lean_object* v___f_5800_, lean_object* v_____r_5801_){
_start:
{
lean_object* v___x_5803_; uint8_t v___x_5804_; lean_object* v___x_5805_; uint8_t v___x_5806_; lean_object* v___x_5807_; lean_object* v___x_5808_; lean_object* v___x_5809_; 
v___x_5803_ = lean_unsigned_to_nat(0u);
v___x_5804_ = 0;
v___x_5805_ = l_IO_Promise_result_x21___redArg(v_a_5798_);
v___x_5806_ = 1;
v___x_5807_ = lean_task_map(v___f_5799_, v___x_5805_, v___x_5803_, v___x_5806_);
v___x_5808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5808_, 0, v___x_5807_);
v___x_5809_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5803_, v___x_5804_, v___x_5808_, v___f_5800_);
return v___x_5809_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__3___boxed(lean_object* v_a_5810_, lean_object* v___f_5811_, lean_object* v___f_5812_, lean_object* v_____r_5813_, lean_object* v___y_5814_){
_start:
{
lean_object* v_res_5815_; 
v_res_5815_ = l_Std_Async_Async_raceAll___redArg___lam__3(v_a_5810_, v___f_5811_, v___f_5812_, v_____r_5813_);
lean_dec(v_a_5810_);
return v_res_5815_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__0(lean_object* v___f_5816_, lean_object* v_x_5817_){
_start:
{
if (lean_ptr_tag(v_x_5817_) == 0)
{
lean_object* v_a_5819_; lean_object* v___x_5821_; uint8_t v_isShared_5822_; uint8_t v_isSharedCheck_5827_; 
lean_dec_ref(v___f_5816_);
v_a_5819_ = lean_ctor_get(v_x_5817_, 0);
v_isSharedCheck_5827_ = !lean_is_exclusive(v_x_5817_);
if (v_isSharedCheck_5827_ == 0)
{
v___x_5821_ = v_x_5817_;
v_isShared_5822_ = v_isSharedCheck_5827_;
goto v_resetjp_5820_;
}
else
{
lean_inc(v_a_5819_);
lean_dec(v_x_5817_);
v___x_5821_ = lean_box(0);
v_isShared_5822_ = v_isSharedCheck_5827_;
goto v_resetjp_5820_;
}
v_resetjp_5820_:
{
lean_object* v___x_5824_; 
if (v_isShared_5822_ == 0)
{
v___x_5824_ = v___x_5821_;
goto v_reusejp_5823_;
}
else
{
lean_object* v_reuseFailAlloc_5826_; 
v_reuseFailAlloc_5826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5826_, 0, v_a_5819_);
v___x_5824_ = v_reuseFailAlloc_5826_;
goto v_reusejp_5823_;
}
v_reusejp_5823_:
{
lean_object* v___x_5825_; 
v___x_5825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5825_, 0, v___x_5824_);
return v___x_5825_;
}
}
}
else
{
lean_object* v_a_5828_; lean_object* v___x_5829_; 
v_a_5828_ = lean_ctor_get(v_x_5817_, 0);
lean_inc(v_a_5828_);
lean_dec_ref_known(v_x_5817_, 1);
v___x_5829_ = lean_apply_2(v___f_5816_, v_a_5828_, lean_box(0));
return v___x_5829_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__0___boxed(lean_object* v___f_5830_, lean_object* v_x_5831_, lean_object* v___y_5832_){
_start:
{
lean_object* v_res_5833_; 
v_res_5833_ = l_Std_Async_Async_raceAll___redArg___lam__0(v___f_5830_, v_x_5831_);
return v_res_5833_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__1(lean_object* v___f_5841_, lean_object* v___f_5842_, lean_object* v_x_5843_){
_start:
{
if (lean_ptr_tag(v_x_5843_) == 0)
{
lean_object* v_a_5845_; lean_object* v___x_5847_; uint8_t v_isShared_5848_; uint8_t v_isSharedCheck_5853_; 
lean_dec_ref(v___f_5842_);
lean_dec_ref(v___f_5841_);
v_a_5845_ = lean_ctor_get(v_x_5843_, 0);
v_isSharedCheck_5853_ = !lean_is_exclusive(v_x_5843_);
if (v_isSharedCheck_5853_ == 0)
{
v___x_5847_ = v_x_5843_;
v_isShared_5848_ = v_isSharedCheck_5853_;
goto v_resetjp_5846_;
}
else
{
lean_inc(v_a_5845_);
lean_dec(v_x_5843_);
v___x_5847_ = lean_box(0);
v_isShared_5848_ = v_isSharedCheck_5853_;
goto v_resetjp_5846_;
}
v_resetjp_5846_:
{
lean_object* v___x_5850_; 
if (v_isShared_5848_ == 0)
{
v___x_5850_ = v___x_5847_;
goto v_reusejp_5849_;
}
else
{
lean_object* v_reuseFailAlloc_5852_; 
v_reuseFailAlloc_5852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5852_, 0, v_a_5845_);
v___x_5850_ = v_reuseFailAlloc_5852_;
goto v_reusejp_5849_;
}
v_reusejp_5849_:
{
lean_object* v___x_5851_; 
v___x_5851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5851_, 0, v___x_5850_);
return v___x_5851_;
}
}
}
else
{
lean_object* v_a_5854_; uint8_t v___x_5855_; 
v_a_5854_ = lean_ctor_get(v_x_5843_, 0);
lean_inc(v_a_5854_);
lean_dec_ref_known(v_x_5843_, 1);
v___x_5855_ = lean_unbox(v_a_5854_);
lean_dec(v_a_5854_);
if (v___x_5855_ == 0)
{
lean_object* v___x_5856_; lean_object* v___x_5857_; 
lean_dec_ref(v___f_5842_);
v___x_5856_ = lean_box(0);
v___x_5857_ = lean_apply_2(v___f_5841_, v___x_5856_, lean_box(0));
return v___x_5857_;
}
else
{
lean_object* v___x_5858_; uint8_t v___x_5859_; lean_object* v___x_5860_; lean_object* v___x_5861_; 
lean_dec_ref(v___f_5841_);
v___x_5858_ = lean_unsigned_to_nat(0u);
v___x_5859_ = 0;
v___x_5860_ = ((lean_object*)(l_Std_Async_Async_raceAll___redArg___lam__1___closed__3));
v___x_5861_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5858_, v___x_5859_, v___x_5860_, v___f_5842_);
return v___x_5861_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__1___boxed(lean_object* v___f_5862_, lean_object* v___f_5863_, lean_object* v_x_5864_, lean_object* v___y_5865_){
_start:
{
lean_object* v_res_5866_; 
v_res_5866_ = l_Std_Async_Async_raceAll___redArg___lam__1(v___f_5862_, v___f_5863_, v_x_5864_);
return v_res_5866_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__4(lean_object* v___f_5867_, lean_object* v___f_5868_, uint8_t v___x_5869_, lean_object* v_x_5870_){
_start:
{
if (lean_ptr_tag(v_x_5870_) == 0)
{
lean_object* v_a_5872_; lean_object* v___x_5874_; uint8_t v_isShared_5875_; uint8_t v_isSharedCheck_5880_; 
lean_dec_ref(v___f_5868_);
lean_dec(v___f_5867_);
v_a_5872_ = lean_ctor_get(v_x_5870_, 0);
v_isSharedCheck_5880_ = !lean_is_exclusive(v_x_5870_);
if (v_isSharedCheck_5880_ == 0)
{
v___x_5874_ = v_x_5870_;
v_isShared_5875_ = v_isSharedCheck_5880_;
goto v_resetjp_5873_;
}
else
{
lean_inc(v_a_5872_);
lean_dec(v_x_5870_);
v___x_5874_ = lean_box(0);
v_isShared_5875_ = v_isSharedCheck_5880_;
goto v_resetjp_5873_;
}
v_resetjp_5873_:
{
lean_object* v___x_5877_; 
if (v_isShared_5875_ == 0)
{
v___x_5877_ = v___x_5874_;
goto v_reusejp_5876_;
}
else
{
lean_object* v_reuseFailAlloc_5879_; 
v_reuseFailAlloc_5879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5879_, 0, v_a_5872_);
v___x_5877_ = v_reuseFailAlloc_5879_;
goto v_reusejp_5876_;
}
v_reusejp_5876_:
{
lean_object* v___x_5878_; 
v___x_5878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5878_, 0, v___x_5877_);
return v___x_5878_;
}
}
}
else
{
lean_object* v_a_5881_; lean_object* v___x_5883_; uint8_t v_isShared_5884_; uint8_t v_isSharedCheck_5893_; 
v_a_5881_ = lean_ctor_get(v_x_5870_, 0);
v_isSharedCheck_5893_ = !lean_is_exclusive(v_x_5870_);
if (v_isSharedCheck_5893_ == 0)
{
v___x_5883_ = v_x_5870_;
v_isShared_5884_ = v_isSharedCheck_5893_;
goto v_resetjp_5882_;
}
else
{
lean_inc(v_a_5881_);
lean_dec(v_x_5870_);
v___x_5883_ = lean_box(0);
v_isShared_5884_ = v_isSharedCheck_5893_;
goto v_resetjp_5882_;
}
v_resetjp_5882_:
{
lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; lean_object* v___x_5890_; 
v___x_5885_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_5885_, 0, lean_box(0));
lean_closure_set(v___x_5885_, 1, lean_box(0));
lean_closure_set(v___x_5885_, 2, v___f_5867_);
lean_closure_set(v___x_5885_, 3, lean_box(0));
v___x_5886_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_5886_, 0, lean_box(0));
lean_closure_set(v___x_5886_, 1, lean_box(0));
lean_closure_set(v___x_5886_, 2, lean_box(0));
lean_closure_set(v___x_5886_, 3, v___x_5885_);
lean_closure_set(v___x_5886_, 4, v___f_5868_);
v___x_5887_ = lean_unsigned_to_nat(0u);
v___x_5888_ = l_BaseIO_chainTask___redArg(v_a_5881_, v___x_5886_, v___x_5887_, v___x_5869_);
if (v_isShared_5884_ == 0)
{
lean_ctor_set(v___x_5883_, 0, v___x_5888_);
v___x_5890_ = v___x_5883_;
goto v_reusejp_5889_;
}
else
{
lean_object* v_reuseFailAlloc_5892_; 
v_reuseFailAlloc_5892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5892_, 0, v___x_5888_);
v___x_5890_ = v_reuseFailAlloc_5892_;
goto v_reusejp_5889_;
}
v_reusejp_5889_:
{
lean_object* v___x_5891_; 
v___x_5891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5891_, 0, v___x_5890_);
return v___x_5891_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__4___boxed(lean_object* v___f_5894_, lean_object* v___f_5895_, lean_object* v___x_5896_, lean_object* v_x_5897_, lean_object* v___y_5898_){
_start:
{
uint8_t v___x_1892__boxed_5899_; lean_object* v_res_5900_; 
v___x_1892__boxed_5899_ = lean_unbox(v___x_5896_);
v_res_5900_ = l_Std_Async_Async_raceAll___redArg___lam__4(v___f_5894_, v___f_5895_, v___x_1892__boxed_5899_, v_x_5897_);
return v_res_5900_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__2(lean_object* v_x_5901_, lean_object* v_prio_5902_, lean_object* v___f_5903_, uint8_t v___x_5904_, lean_object* v___f_5905_, lean_object* v_x_5906_){
_start:
{
if (lean_ptr_tag(v_x_5906_) == 0)
{
lean_object* v___x_5908_; 
lean_dec_ref(v___f_5905_);
lean_dec_ref(v___f_5903_);
lean_dec(v_prio_5902_);
lean_dec_ref(v_x_5901_);
v___x_5908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5908_, 0, v_x_5906_);
return v___x_5908_;
}
else
{
lean_object* v___x_5910_; uint8_t v_isShared_5911_; uint8_t v_isSharedCheck_5922_; 
v_isSharedCheck_5922_ = !lean_is_exclusive(v_x_5906_);
if (v_isSharedCheck_5922_ == 0)
{
lean_object* v_unused_5923_; 
v_unused_5923_ = lean_ctor_get(v_x_5906_, 0);
lean_dec(v_unused_5923_);
v___x_5910_ = v_x_5906_;
v_isShared_5911_ = v_isSharedCheck_5922_;
goto v_resetjp_5909_;
}
else
{
lean_dec(v_x_5906_);
v___x_5910_ = lean_box(0);
v_isShared_5911_ = v_isSharedCheck_5922_;
goto v_resetjp_5909_;
}
v_resetjp_5909_:
{
lean_object* v___x_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; uint8_t v___x_5915_; lean_object* v___x_5916_; lean_object* v___x_5918_; 
v___x_5912_ = lean_unsigned_to_nat(0u);
v___x_5913_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5913_, 0, lean_box(0));
lean_closure_set(v___x_5913_, 1, v_x_5901_);
v___x_5914_ = lean_io_as_task(v___x_5913_, v_prio_5902_);
v___x_5915_ = 1;
v___x_5916_ = lean_task_bind(v___x_5914_, v___f_5903_, v___x_5912_, v___x_5915_);
if (v_isShared_5911_ == 0)
{
lean_ctor_set(v___x_5910_, 0, v___x_5916_);
v___x_5918_ = v___x_5910_;
goto v_reusejp_5917_;
}
else
{
lean_object* v_reuseFailAlloc_5921_; 
v_reuseFailAlloc_5921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5921_, 0, v___x_5916_);
v___x_5918_ = v_reuseFailAlloc_5921_;
goto v_reusejp_5917_;
}
v_reusejp_5917_:
{
lean_object* v___x_5919_; lean_object* v___x_5920_; 
v___x_5919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5919_, 0, v___x_5918_);
v___x_5920_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5912_, v___x_5904_, v___x_5919_, v___f_5905_);
return v___x_5920_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__2___boxed(lean_object* v_x_5924_, lean_object* v_prio_5925_, lean_object* v___f_5926_, lean_object* v___x_5927_, lean_object* v___f_5928_, lean_object* v_x_5929_, lean_object* v___y_5930_){
_start:
{
uint8_t v___x_1950__boxed_5931_; lean_object* v_res_5932_; 
v___x_1950__boxed_5931_ = lean_unbox(v___x_5927_);
v_res_5932_ = l_Std_Async_Async_raceAll___redArg___lam__2(v_x_5924_, v_prio_5925_, v___f_5926_, v___x_1950__boxed_5931_, v___f_5928_, v_x_5929_);
return v_res_5932_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__5(lean_object* v___f_5937_, lean_object* v___f_5938_, lean_object* v_prio_5939_, lean_object* v___f_5940_, lean_object* v_a_5941_, lean_object* v_x_5942_){
_start:
{
uint8_t v___x_5944_; lean_object* v___x_5945_; lean_object* v___f_5946_; lean_object* v___x_5947_; lean_object* v___f_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; 
v___x_5944_ = 0;
v___x_5945_ = lean_box(v___x_5944_);
v___f_5946_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_5946_, 0, v___f_5937_);
lean_closure_set(v___f_5946_, 1, v___f_5938_);
lean_closure_set(v___f_5946_, 2, v___x_5945_);
v___x_5947_ = lean_box(v___x_5944_);
v___f_5948_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_5948_, 0, v_x_5942_);
lean_closure_set(v___f_5948_, 1, v_prio_5939_);
lean_closure_set(v___f_5948_, 2, v___f_5940_);
lean_closure_set(v___f_5948_, 3, v___x_5947_);
lean_closure_set(v___f_5948_, 4, v___f_5946_);
v___x_5949_ = lean_unsigned_to_nat(0u);
v___x_5950_ = lean_box(v___x_5944_);
v___x_5951_ = lean_st_ref_swap(v_a_5941_, v___x_5950_);
lean_dec(v___x_5951_);
v___x_5952_ = ((lean_object*)(l_Std_Async_Async_raceAll___redArg___lam__5___closed__1));
v___x_5953_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5949_, v___x_5944_, v___x_5952_, v___f_5948_);
return v___x_5953_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__5___boxed(lean_object* v___f_5954_, lean_object* v___f_5955_, lean_object* v_prio_5956_, lean_object* v___f_5957_, lean_object* v_a_5958_, lean_object* v_x_5959_, lean_object* v___y_5960_){
_start:
{
lean_object* v_res_5961_; 
v_res_5961_ = l_Std_Async_Async_raceAll___redArg___lam__5(v___f_5954_, v___f_5955_, v_prio_5956_, v___f_5957_, v_a_5958_, v_x_5959_);
lean_dec(v_a_5958_);
return v_res_5961_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__6(lean_object* v_a_5962_, lean_object* v___f_5963_, lean_object* v_x_5964_){
_start:
{
if (lean_ptr_tag(v_x_5964_) == 0)
{
lean_object* v_a_5966_; lean_object* v___x_5968_; uint8_t v_isShared_5969_; uint8_t v_isSharedCheck_5974_; 
lean_dec_ref(v___f_5963_);
v_a_5966_ = lean_ctor_get(v_x_5964_, 0);
v_isSharedCheck_5974_ = !lean_is_exclusive(v_x_5964_);
if (v_isSharedCheck_5974_ == 0)
{
v___x_5968_ = v_x_5964_;
v_isShared_5969_ = v_isSharedCheck_5974_;
goto v_resetjp_5967_;
}
else
{
lean_inc(v_a_5966_);
lean_dec(v_x_5964_);
v___x_5968_ = lean_box(0);
v_isShared_5969_ = v_isSharedCheck_5974_;
goto v_resetjp_5967_;
}
v_resetjp_5967_:
{
lean_object* v___x_5971_; 
if (v_isShared_5969_ == 0)
{
v___x_5971_ = v___x_5968_;
goto v_reusejp_5970_;
}
else
{
lean_object* v_reuseFailAlloc_5973_; 
v_reuseFailAlloc_5973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5973_, 0, v_a_5966_);
v___x_5971_ = v_reuseFailAlloc_5973_;
goto v_reusejp_5970_;
}
v_reusejp_5970_:
{
lean_object* v___x_5972_; 
v___x_5972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5972_, 0, v___x_5971_);
return v___x_5972_;
}
}
}
else
{
lean_object* v___x_5976_; uint8_t v_isShared_5977_; uint8_t v_isSharedCheck_5986_; 
v_isSharedCheck_5986_ = !lean_is_exclusive(v_x_5964_);
if (v_isSharedCheck_5986_ == 0)
{
lean_object* v_unused_5987_; 
v_unused_5987_ = lean_ctor_get(v_x_5964_, 0);
lean_dec(v_unused_5987_);
v___x_5976_ = v_x_5964_;
v_isShared_5977_ = v_isSharedCheck_5986_;
goto v_resetjp_5975_;
}
else
{
lean_dec(v_x_5964_);
v___x_5976_ = lean_box(0);
v_isShared_5977_ = v_isSharedCheck_5986_;
goto v_resetjp_5975_;
}
v_resetjp_5975_:
{
lean_object* v___x_5978_; uint8_t v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5982_; 
v___x_5978_ = lean_unsigned_to_nat(0u);
v___x_5979_ = 0;
v___x_5980_ = lean_st_ref_get(v_a_5962_);
if (v_isShared_5977_ == 0)
{
lean_ctor_set(v___x_5976_, 0, v___x_5980_);
v___x_5982_ = v___x_5976_;
goto v_reusejp_5981_;
}
else
{
lean_object* v_reuseFailAlloc_5985_; 
v_reuseFailAlloc_5985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5985_, 0, v___x_5980_);
v___x_5982_ = v_reuseFailAlloc_5985_;
goto v_reusejp_5981_;
}
v_reusejp_5981_:
{
lean_object* v___x_5983_; lean_object* v___x_5984_; 
v___x_5983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5983_, 0, v___x_5982_);
v___x_5984_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5978_, v___x_5979_, v___x_5983_, v___f_5963_);
return v___x_5984_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__6___boxed(lean_object* v_a_5988_, lean_object* v___f_5989_, lean_object* v_x_5990_, lean_object* v___y_5991_){
_start:
{
lean_object* v_res_5992_; 
v_res_5992_ = l_Std_Async_Async_raceAll___redArg___lam__6(v_a_5988_, v___f_5989_, v_x_5990_);
lean_dec(v_a_5988_);
return v_res_5992_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__7(lean_object* v___f_5993_, lean_object* v___f_5994_, lean_object* v_prio_5995_, lean_object* v___f_5996_, lean_object* v___f_5997_, lean_object* v_inst_5998_, lean_object* v_xs_5999_, lean_object* v_x_6000_){
_start:
{
if (lean_ptr_tag(v_x_6000_) == 0)
{
lean_object* v_a_6002_; lean_object* v___x_6004_; uint8_t v_isShared_6005_; uint8_t v_isSharedCheck_6010_; 
lean_dec(v_xs_5999_);
lean_dec_ref(v_inst_5998_);
lean_dec_ref(v___f_5997_);
lean_dec_ref(v___f_5996_);
lean_dec(v_prio_5995_);
lean_dec_ref(v___f_5994_);
lean_dec(v___f_5993_);
v_a_6002_ = lean_ctor_get(v_x_6000_, 0);
v_isSharedCheck_6010_ = !lean_is_exclusive(v_x_6000_);
if (v_isSharedCheck_6010_ == 0)
{
v___x_6004_ = v_x_6000_;
v_isShared_6005_ = v_isSharedCheck_6010_;
goto v_resetjp_6003_;
}
else
{
lean_inc(v_a_6002_);
lean_dec(v_x_6000_);
v___x_6004_ = lean_box(0);
v_isShared_6005_ = v_isSharedCheck_6010_;
goto v_resetjp_6003_;
}
v_resetjp_6003_:
{
lean_object* v___x_6007_; 
if (v_isShared_6005_ == 0)
{
v___x_6007_ = v___x_6004_;
goto v_reusejp_6006_;
}
else
{
lean_object* v_reuseFailAlloc_6009_; 
v_reuseFailAlloc_6009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6009_, 0, v_a_6002_);
v___x_6007_ = v_reuseFailAlloc_6009_;
goto v_reusejp_6006_;
}
v_reusejp_6006_:
{
lean_object* v___x_6008_; 
v___x_6008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6008_, 0, v___x_6007_);
return v___x_6008_;
}
}
}
else
{
lean_object* v_a_6011_; lean_object* v___f_6012_; lean_object* v___f_6013_; lean_object* v___x_6014_; uint8_t v___x_6015_; lean_object* v___x_6016_; lean_object* v___x_6017_; 
v_a_6011_ = lean_ctor_get(v_x_6000_, 0);
lean_inc_n(v_a_6011_, 2);
lean_dec_ref_known(v_x_6000_, 1);
v___f_6012_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__5___boxed), 7, 5);
lean_closure_set(v___f_6012_, 0, v___f_5993_);
lean_closure_set(v___f_6012_, 1, v___f_5994_);
lean_closure_set(v___f_6012_, 2, v_prio_5995_);
lean_closure_set(v___f_6012_, 3, v___f_5996_);
lean_closure_set(v___f_6012_, 4, v_a_6011_);
v___f_6013_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_6013_, 0, v_a_6011_);
lean_closure_set(v___f_6013_, 1, v___f_5997_);
v___x_6014_ = lean_unsigned_to_nat(0u);
v___x_6015_ = 0;
v___x_6016_ = lean_apply_3(v_inst_5998_, v_xs_5999_, v___f_6012_, lean_box(0));
v___x_6017_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6014_, v___x_6015_, v___x_6016_, v___f_6013_);
return v___x_6017_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__7___boxed(lean_object* v___f_6018_, lean_object* v___f_6019_, lean_object* v_prio_6020_, lean_object* v___f_6021_, lean_object* v___f_6022_, lean_object* v_inst_6023_, lean_object* v_xs_6024_, lean_object* v_x_6025_, lean_object* v___y_6026_){
_start:
{
lean_object* v_res_6027_; 
v_res_6027_ = l_Std_Async_Async_raceAll___redArg___lam__7(v___f_6018_, v___f_6019_, v_prio_6020_, v___f_6021_, v___f_6022_, v_inst_6023_, v_xs_6024_, v_x_6025_);
return v_res_6027_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__8(lean_object* v___f_6028_, lean_object* v___f_6029_, lean_object* v___f_6030_, lean_object* v_prio_6031_, lean_object* v___f_6032_, lean_object* v_inst_6033_, lean_object* v_xs_6034_, lean_object* v_x_6035_){
_start:
{
if (lean_ptr_tag(v_x_6035_) == 0)
{
lean_object* v_a_6037_; lean_object* v___x_6039_; uint8_t v_isShared_6040_; uint8_t v_isSharedCheck_6045_; 
lean_dec(v_xs_6034_);
lean_dec_ref(v_inst_6033_);
lean_dec_ref(v___f_6032_);
lean_dec(v_prio_6031_);
lean_dec(v___f_6030_);
lean_dec_ref(v___f_6029_);
lean_dec_ref(v___f_6028_);
v_a_6037_ = lean_ctor_get(v_x_6035_, 0);
v_isSharedCheck_6045_ = !lean_is_exclusive(v_x_6035_);
if (v_isSharedCheck_6045_ == 0)
{
v___x_6039_ = v_x_6035_;
v_isShared_6040_ = v_isSharedCheck_6045_;
goto v_resetjp_6038_;
}
else
{
lean_inc(v_a_6037_);
lean_dec(v_x_6035_);
v___x_6039_ = lean_box(0);
v_isShared_6040_ = v_isSharedCheck_6045_;
goto v_resetjp_6038_;
}
v_resetjp_6038_:
{
lean_object* v___x_6042_; 
if (v_isShared_6040_ == 0)
{
v___x_6042_ = v___x_6039_;
goto v_reusejp_6041_;
}
else
{
lean_object* v_reuseFailAlloc_6044_; 
v_reuseFailAlloc_6044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6044_, 0, v_a_6037_);
v___x_6042_ = v_reuseFailAlloc_6044_;
goto v_reusejp_6041_;
}
v_reusejp_6041_:
{
lean_object* v___x_6043_; 
v___x_6043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6043_, 0, v___x_6042_);
return v___x_6043_;
}
}
}
else
{
lean_object* v_a_6046_; lean_object* v___x_6048_; uint8_t v_isShared_6049_; uint8_t v_isSharedCheck_6065_; 
v_a_6046_ = lean_ctor_get(v_x_6035_, 0);
v_isSharedCheck_6065_ = !lean_is_exclusive(v_x_6035_);
if (v_isSharedCheck_6065_ == 0)
{
v___x_6048_ = v_x_6035_;
v_isShared_6049_ = v_isSharedCheck_6065_;
goto v_resetjp_6047_;
}
else
{
lean_inc(v_a_6046_);
lean_dec(v_x_6035_);
v___x_6048_ = lean_box(0);
v_isShared_6049_ = v_isSharedCheck_6065_;
goto v_resetjp_6047_;
}
v_resetjp_6047_:
{
lean_object* v___f_6050_; lean_object* v___f_6051_; lean_object* v___f_6052_; lean_object* v___f_6053_; lean_object* v___f_6054_; uint8_t v___x_6055_; lean_object* v___x_6056_; uint8_t v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6061_; 
lean_inc(v_a_6046_);
v___f_6050_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_6050_, 0, v_a_6046_);
lean_closure_set(v___f_6050_, 1, v___f_6028_);
lean_closure_set(v___f_6050_, 2, v___f_6029_);
lean_inc_ref(v___f_6050_);
v___f_6051_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6051_, 0, v___f_6050_);
v___f_6052_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6052_, 0, v___f_6050_);
lean_closure_set(v___f_6052_, 1, v___f_6051_);
v___f_6053_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_6053_, 0, v_a_6046_);
v___f_6054_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_6054_, 0, v___f_6030_);
lean_closure_set(v___f_6054_, 1, v___f_6053_);
lean_closure_set(v___f_6054_, 2, v_prio_6031_);
lean_closure_set(v___f_6054_, 3, v___f_6032_);
lean_closure_set(v___f_6054_, 4, v___f_6052_);
lean_closure_set(v___f_6054_, 5, v_inst_6033_);
lean_closure_set(v___f_6054_, 6, v_xs_6034_);
v___x_6055_ = 1;
v___x_6056_ = lean_unsigned_to_nat(0u);
v___x_6057_ = 0;
v___x_6058_ = lean_box(v___x_6055_);
v___x_6059_ = lean_st_mk_ref(v___x_6058_);
if (v_isShared_6049_ == 0)
{
lean_ctor_set(v___x_6048_, 0, v___x_6059_);
v___x_6061_ = v___x_6048_;
goto v_reusejp_6060_;
}
else
{
lean_object* v_reuseFailAlloc_6064_; 
v_reuseFailAlloc_6064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6064_, 0, v___x_6059_);
v___x_6061_ = v_reuseFailAlloc_6064_;
goto v_reusejp_6060_;
}
v_reusejp_6060_:
{
lean_object* v___x_6062_; lean_object* v___x_6063_; 
v___x_6062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6062_, 0, v___x_6061_);
v___x_6063_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6056_, v___x_6057_, v___x_6062_, v___f_6054_);
return v___x_6063_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__8___boxed(lean_object* v___f_6066_, lean_object* v___f_6067_, lean_object* v___f_6068_, lean_object* v_prio_6069_, lean_object* v___f_6070_, lean_object* v_inst_6071_, lean_object* v_xs_6072_, lean_object* v_x_6073_, lean_object* v___y_6074_){
_start:
{
lean_object* v_res_6075_; 
v_res_6075_ = l_Std_Async_Async_raceAll___redArg___lam__8(v___f_6066_, v___f_6067_, v___f_6068_, v_prio_6069_, v___f_6070_, v_inst_6071_, v_xs_6072_, v_x_6073_);
return v_res_6075_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg(lean_object* v_inst_6076_, lean_object* v_xs_6077_, lean_object* v_prio_6078_){
_start:
{
lean_object* v___f_6080_; lean_object* v___f_6081_; lean_object* v___f_6082_; lean_object* v___f_6083_; lean_object* v___f_6084_; lean_object* v___x_6085_; uint8_t v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; 
v___f_6080_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_6081_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_6082_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_6083_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_6084_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_6084_, 0, v___f_6082_);
lean_closure_set(v___f_6084_, 1, v___f_6081_);
lean_closure_set(v___f_6084_, 2, v___f_6083_);
lean_closure_set(v___f_6084_, 3, v_prio_6078_);
lean_closure_set(v___f_6084_, 4, v___f_6080_);
lean_closure_set(v___f_6084_, 5, v_inst_6076_);
lean_closure_set(v___f_6084_, 6, v_xs_6077_);
v___x_6085_ = lean_unsigned_to_nat(0u);
v___x_6086_ = 0;
v___x_6087_ = lean_io_promise_new();
v___x_6088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6088_, 0, v___x_6087_);
v___x_6089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6089_, 0, v___x_6088_);
v___x_6090_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6085_, v___x_6086_, v___x_6089_, v___f_6084_);
return v___x_6090_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___boxed(lean_object* v_inst_6091_, lean_object* v_xs_6092_, lean_object* v_prio_6093_, lean_object* v_a_6094_){
_start:
{
lean_object* v_res_6095_; 
v_res_6095_ = l_Std_Async_Async_raceAll___redArg(v_inst_6091_, v_xs_6092_, v_prio_6093_);
return v_res_6095_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll(lean_object* v_c_6096_, lean_object* v_00_u03b1_6097_, lean_object* v_inst_6098_, lean_object* v_xs_6099_, lean_object* v_prio_6100_){
_start:
{
lean_object* v___f_6102_; lean_object* v___f_6103_; lean_object* v___f_6104_; lean_object* v___f_6105_; lean_object* v___f_6106_; lean_object* v___x_6107_; uint8_t v___x_6108_; lean_object* v___x_6109_; lean_object* v___x_6110_; lean_object* v___x_6111_; lean_object* v___x_6112_; 
v___f_6102_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_6103_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_6104_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_6105_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_6106_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_6106_, 0, v___f_6104_);
lean_closure_set(v___f_6106_, 1, v___f_6103_);
lean_closure_set(v___f_6106_, 2, v___f_6105_);
lean_closure_set(v___f_6106_, 3, v_prio_6100_);
lean_closure_set(v___f_6106_, 4, v___f_6102_);
lean_closure_set(v___f_6106_, 5, v_inst_6098_);
lean_closure_set(v___f_6106_, 6, v_xs_6099_);
v___x_6107_ = lean_unsigned_to_nat(0u);
v___x_6108_ = 0;
v___x_6109_ = lean_io_promise_new();
v___x_6110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6110_, 0, v___x_6109_);
v___x_6111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6111_, 0, v___x_6110_);
v___x_6112_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6107_, v___x_6108_, v___x_6111_, v___f_6106_);
return v___x_6112_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___boxed(lean_object* v_c_6113_, lean_object* v_00_u03b1_6114_, lean_object* v_inst_6115_, lean_object* v_xs_6116_, lean_object* v_prio_6117_, lean_object* v_a_6118_){
_start:
{
lean_object* v_res_6119_; 
v_res_6119_ = l_Std_Async_Async_raceAll(v_c_6113_, v_00_u03b1_6114_, v_inst_6115_, v_xs_6116_, v_prio_6117_);
return v_res_6119_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_background___redArg(lean_object* v_inst_6120_, lean_object* v_inst_6121_, lean_object* v_action_6122_, lean_object* v_prio_6123_){
_start:
{
lean_object* v_toApplicative_6124_; lean_object* v_toFunctor_6125_; lean_object* v_mapConst_6126_; lean_object* v___x_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; 
v_toApplicative_6124_ = lean_ctor_get(v_inst_6120_, 0);
lean_inc_ref(v_toApplicative_6124_);
lean_dec_ref(v_inst_6120_);
v_toFunctor_6125_ = lean_ctor_get(v_toApplicative_6124_, 0);
lean_inc_ref(v_toFunctor_6125_);
lean_dec_ref(v_toApplicative_6124_);
v_mapConst_6126_ = lean_ctor_get(v_toFunctor_6125_, 1);
lean_inc(v_mapConst_6126_);
lean_dec_ref(v_toFunctor_6125_);
v___x_6127_ = lean_apply_3(v_inst_6121_, lean_box(0), v_action_6122_, v_prio_6123_);
v___x_6128_ = lean_box(0);
v___x_6129_ = lean_apply_4(v_mapConst_6126_, lean_box(0), lean_box(0), v___x_6128_, v___x_6127_);
return v___x_6129_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_background(lean_object* v_m_6130_, lean_object* v_t_6131_, lean_object* v_00_u03b1_6132_, lean_object* v_inst_6133_, lean_object* v_inst_6134_, lean_object* v_action_6135_, lean_object* v_prio_6136_){
_start:
{
lean_object* v_toApplicative_6137_; lean_object* v_toFunctor_6138_; lean_object* v_mapConst_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; lean_object* v___x_6142_; 
v_toApplicative_6137_ = lean_ctor_get(v_inst_6133_, 0);
lean_inc_ref(v_toApplicative_6137_);
lean_dec_ref(v_inst_6133_);
v_toFunctor_6138_ = lean_ctor_get(v_toApplicative_6137_, 0);
lean_inc_ref(v_toFunctor_6138_);
lean_dec_ref(v_toApplicative_6137_);
v_mapConst_6139_ = lean_ctor_get(v_toFunctor_6138_, 1);
lean_inc(v_mapConst_6139_);
lean_dec_ref(v_toFunctor_6138_);
v___x_6140_ = lean_apply_3(v_inst_6134_, lean_box(0), v_action_6135_, v_prio_6136_);
v___x_6141_ = lean_box(0);
v___x_6142_ = lean_apply_4(v_mapConst_6139_, lean_box(0), lean_box(0), v___x_6141_, v___x_6140_);
return v___x_6142_;
}
}
lean_object* runtime_initialize_Init_System_Promise(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_PRange(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Async_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_Promise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Async_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_Promise(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_PRange(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Async_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_Promise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Async_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Async_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
