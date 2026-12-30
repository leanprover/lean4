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
lean_object* l_Except_pure(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Except_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_block(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_ETask_ofPurePromise___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_pure, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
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
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__1(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___lam__0(lean_object*);
static const lean_closure_object l_Std_Async_EAsync_asTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_asTask___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Async_EAsync_asTask___redArg___closed__0 = (const lean_object*)&l_Std_Async_EAsync_asTask___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__0(lean_object*);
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
static const lean_closure_object l_Std_Async_EAsync_race___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_EAsync_race___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_block___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_block___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_block(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Async_Async_ofIOTask___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_ofIOTask___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__0(lean_object*);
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
static const lean_closure_object l_Std_Async_Async_race___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Async_Async_race___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__0(lean_object* v_a_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_27_, 0, v_a_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__1(lean_object* v_inst_28_, lean_object* v_inst_29_, lean_object* v___f_30_, lean_object* v_00_u03b1_31_, lean_object* v___y_32_){
_start:
{
lean_object* v_toApplicative_33_; lean_object* v_toFunctor_34_; lean_object* v_map_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v_toApplicative_33_ = lean_ctor_get(v_inst_28_, 0);
lean_inc_ref(v_toApplicative_33_);
lean_dec_ref(v_inst_28_);
v_toFunctor_34_ = lean_ctor_get(v_toApplicative_33_, 0);
lean_inc_ref(v_toFunctor_34_);
lean_dec_ref(v_toApplicative_33_);
v_map_35_ = lean_ctor_get(v_toFunctor_34_, 0);
lean_inc(v_map_35_);
lean_dec_ref(v_toFunctor_34_);
v___x_36_ = lean_apply_2(v_inst_29_, lean_box(0), v___y_32_);
v___x_37_ = lean_apply_4(v_map_35_, lean_box(0), lean_box(0), v___f_30_, v___x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad___redArg(lean_object* v_inst_39_, lean_object* v_inst_40_){
_start:
{
lean_object* v___f_41_; lean_object* v___f_42_; 
v___f_41_ = ((lean_object*)(l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___closed__0));
v___f_42_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitExceptTOfMonad___redArg___lam__1), 5, 3);
lean_closure_set(v___f_42_, 0, v_inst_39_);
lean_closure_set(v___f_42_, 1, v_inst_40_);
lean_closure_set(v___f_42_, 2, v___f_41_);
return v___f_42_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitExceptTOfMonad(lean_object* v_m_43_, lean_object* v_t_44_, lean_object* v_n_45_, lean_object* v_inst_46_, lean_object* v_inst_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Std_Async_instMonadAwaitExceptTOfMonad___redArg(v_inst_46_, v_inst_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0(lean_object* v_inst_49_, lean_object* v_00_u03b1_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = lean_apply_2(v_inst_49_, lean_box(0), v___y_51_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed(lean_object* v_inst_54_, lean_object* v_00_u03b1_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0(v_inst_54_, v_00_u03b1_55_, v___y_56_, v___y_57_);
lean_dec(v___y_57_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___redArg(lean_object* v_inst_59_){
_start:
{
lean_object* v___f_60_; 
v___f_60_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_60_, 0, v_inst_59_);
return v___f_60_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad(lean_object* v_m_61_, lean_object* v_t_62_, lean_object* v_n_63_, lean_object* v_inst_64_, lean_object* v_inst_65_){
_start:
{
lean_object* v___f_66_; 
v___f_66_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_66_, 0, v_inst_65_);
return v___f_66_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitReaderTOfMonad___boxed(lean_object* v_m_67_, lean_object* v_t_68_, lean_object* v_n_69_, lean_object* v_inst_70_, lean_object* v_inst_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Std_Async_instMonadAwaitReaderTOfMonad(v_m_67_, v_t_68_, v_n_69_, v_inst_70_, v_inst_71_);
lean_dec_ref(v_inst_70_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateRefT_x27___redArg(lean_object* v_inst_73_){
_start:
{
lean_object* v___f_74_; 
v___f_74_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_74_, 0, v_inst_73_);
return v___f_74_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateRefT_x27(lean_object* v_t_75_, lean_object* v_m_76_, lean_object* v_s_77_, lean_object* v_n_78_, lean_object* v_inst_79_){
_start:
{
lean_object* v___f_80_; 
v___f_80_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitReaderTOfMonad___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_80_, 0, v_inst_79_);
return v___f_80_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad__1___redArg(lean_object* v_inst_81_, lean_object* v_inst_82_){
_start:
{
lean_object* v___f_83_; 
v___f_83_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1), 5, 2);
lean_closure_set(v___f_83_, 0, v_inst_81_);
lean_closure_set(v___f_83_, 1, v_inst_82_);
return v___f_83_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAwaitStateTOfMonad__1(lean_object* v_m_84_, lean_object* v_t_85_, lean_object* v_s_86_, lean_object* v_inst_87_, lean_object* v_inst_88_){
_start:
{
lean_object* v___f_89_; 
v___f_89_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAwaitStateTOfMonad___redArg___lam__1), 5, 2);
lean_closure_set(v___f_89_, 0, v_inst_87_);
lean_closure_set(v___f_89_, 1, v_inst_88_);
return v___f_89_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT___redArg___lam__0(lean_object* v_inst_90_, lean_object* v_00_u03b1_91_, lean_object* v_p_92_, lean_object* v_prio_93_, lean_object* v___y_94_){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_95_ = lean_apply_1(v_p_92_, v___y_94_);
v___x_96_ = lean_apply_3(v_inst_90_, lean_box(0), v___x_95_, v_prio_93_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT___redArg(lean_object* v_inst_97_){
_start:
{
lean_object* v___f_98_; 
v___f_98_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_98_, 0, v_inst_97_);
return v___f_98_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncReaderT(lean_object* v_t_99_, lean_object* v_m_100_, lean_object* v_n_101_, lean_object* v_inst_102_){
_start:
{
lean_object* v___f_103_; 
v___f_103_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_103_, 0, v_inst_102_);
return v___f_103_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateRefT_x27___redArg(lean_object* v_inst_104_){
_start:
{
lean_object* v___f_105_; 
v___f_105_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_105_, 0, v_inst_104_);
return v___f_105_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateRefT_x27(lean_object* v_t_106_, lean_object* v_m_107_, lean_object* v_s_108_, lean_object* v_n_109_, lean_object* v_inst_110_){
_start:
{
lean_object* v___f_111_; 
v___f_111_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncReaderT___redArg___lam__0), 5, 1);
lean_closure_set(v___f_111_, 0, v_inst_110_);
return v___f_111_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0(lean_object* v_self_112_){
_start:
{
lean_object* v_fst_113_; 
v_fst_113_ = lean_ctor_get(v_self_112_, 0);
lean_inc(v_fst_113_);
return v_fst_113_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0___boxed(lean_object* v_self_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__0(v_self_114_);
lean_dec_ref(v_self_114_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__1(lean_object* v_inst_116_, lean_object* v___f_117_, lean_object* v_s_118_, lean_object* v_toPure_119_, lean_object* v_t_120_){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = l_Functor_mapRev___redArg(v_inst_116_, v_t_120_, v___f_117_);
v___x_122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_122_, 0, v___x_121_);
lean_ctor_set(v___x_122_, 1, v_s_118_);
v___x_123_ = lean_apply_2(v_toPure_119_, lean_box(0), v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__2(lean_object* v_inst_124_, lean_object* v___f_125_, lean_object* v_toPure_126_, lean_object* v_inst_127_, lean_object* v_toBind_128_, lean_object* v_00_u03b1_129_, lean_object* v_p_130_, lean_object* v_prio_131_, lean_object* v_s_132_){
_start:
{
lean_object* v___f_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
lean_inc(v_s_132_);
v___f_133_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__1), 5, 4);
lean_closure_set(v___f_133_, 0, v_inst_124_);
lean_closure_set(v___f_133_, 1, v___f_125_);
lean_closure_set(v___f_133_, 2, v_s_132_);
lean_closure_set(v___f_133_, 3, v_toPure_126_);
v___x_134_ = lean_apply_1(v_p_130_, v_s_132_);
v___x_135_ = lean_apply_3(v_inst_127_, lean_box(0), v___x_134_, v_prio_131_);
v___x_136_ = lean_apply_4(v_toBind_128_, lean_box(0), lean_box(0), v___x_135_, v___f_133_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg(lean_object* v_inst_138_, lean_object* v_inst_139_, lean_object* v_inst_140_){
_start:
{
lean_object* v_toApplicative_141_; lean_object* v_toBind_142_; lean_object* v_toPure_143_; lean_object* v___f_144_; lean_object* v___f_145_; 
v_toApplicative_141_ = lean_ctor_get(v_inst_138_, 0);
lean_inc_ref(v_toApplicative_141_);
v_toBind_142_ = lean_ctor_get(v_inst_138_, 1);
lean_inc(v_toBind_142_);
lean_dec_ref(v_inst_138_);
v_toPure_143_ = lean_ctor_get(v_toApplicative_141_, 1);
lean_inc(v_toPure_143_);
lean_dec_ref(v_toApplicative_141_);
v___f_144_ = ((lean_object*)(l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___closed__0));
v___f_145_ = lean_alloc_closure((void*)(l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg___lam__2), 9, 5);
lean_closure_set(v___f_145_, 0, v_inst_139_);
lean_closure_set(v___f_145_, 1, v___f_144_);
lean_closure_set(v___f_145_, 2, v_toPure_143_);
lean_closure_set(v___f_145_, 3, v_inst_140_);
lean_closure_set(v___f_145_, 4, v_toBind_142_);
return v___f_145_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor(lean_object* v_m_146_, lean_object* v_t_147_, lean_object* v_s_148_, lean_object* v_inst_149_, lean_object* v_inst_150_, lean_object* v_inst_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Std_Async_instMonadAsyncStateTOfMonadOfFunctor___redArg(v_inst_149_, v_inst_150_, v_inst_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_pure___redArg(lean_object* v_x_153_){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_154_, 0, v_x_153_);
v___x_155_ = lean_task_pure(v___x_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_pure(lean_object* v_00_u03b1_156_, lean_object* v_00_u03b5_157_, lean_object* v_x_158_){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_159_, 0, v_x_158_);
v___x_160_ = lean_task_pure(v___x_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg___lam__0(lean_object* v_f_161_, lean_object* v_x_162_){
_start:
{
if (lean_ptr_tag(v_x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_170_; 
lean_dec(v_f_161_);
v_a_163_ = lean_ctor_get(v_x_162_, 0);
v_isSharedCheck_170_ = !lean_is_exclusive(v_x_162_);
if (v_isSharedCheck_170_ == 0)
{
v___x_165_ = v_x_162_;
v_isShared_166_ = v_isSharedCheck_170_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_dec(v_x_162_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_170_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v___x_168_; 
if (v_isShared_166_ == 0)
{
v___x_168_ = v___x_165_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_a_163_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
return v___x_168_;
}
}
}
else
{
lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_179_; 
v_a_171_ = lean_ctor_get(v_x_162_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v_x_162_);
if (v_isSharedCheck_179_ == 0)
{
v___x_173_ = v_x_162_;
v_isShared_174_ = v_isSharedCheck_179_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v_x_162_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_179_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___x_175_; lean_object* v___x_177_; 
v___x_175_ = lean_apply_1(v_f_161_, v_a_171_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_175_);
v___x_177_ = v___x_173_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v___x_175_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg(lean_object* v_f_180_, lean_object* v_x_181_, lean_object* v_prio_182_, uint8_t v_sync_183_){
_start:
{
lean_object* v___f_184_; lean_object* v___x_185_; 
v___f_184_ = lean_alloc_closure((void*)(l_Std_Async_ETask_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_184_, 0, v_f_180_);
v___x_185_ = lean_task_map(v___f_184_, v_x_181_, v_prio_182_, v_sync_183_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___redArg___boxed(lean_object* v_f_186_, lean_object* v_x_187_, lean_object* v_prio_188_, lean_object* v_sync_189_){
_start:
{
uint8_t v_sync_boxed_190_; lean_object* v_res_191_; 
v_sync_boxed_190_ = lean_unbox(v_sync_189_);
v_res_191_ = l_Std_Async_ETask_map___redArg(v_f_186_, v_x_187_, v_prio_188_, v_sync_boxed_190_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map(lean_object* v_00_u03b1_192_, lean_object* v_00_u03b2_193_, lean_object* v_00_u03b5_194_, lean_object* v_f_195_, lean_object* v_x_196_, lean_object* v_prio_197_, uint8_t v_sync_198_){
_start:
{
lean_object* v___f_199_; lean_object* v___x_200_; 
v___f_199_ = lean_alloc_closure((void*)(l_Std_Async_ETask_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_199_, 0, v_f_195_);
v___x_200_ = lean_task_map(v___f_199_, v_x_196_, v_prio_197_, v_sync_198_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_map___boxed(lean_object* v_00_u03b1_201_, lean_object* v_00_u03b2_202_, lean_object* v_00_u03b5_203_, lean_object* v_f_204_, lean_object* v_x_205_, lean_object* v_prio_206_, lean_object* v_sync_207_){
_start:
{
uint8_t v_sync_boxed_208_; lean_object* v_res_209_; 
v_sync_boxed_208_ = lean_unbox(v_sync_207_);
v_res_209_ = l_Std_Async_ETask_map(v_00_u03b1_201_, v_00_u03b2_202_, v_00_u03b5_203_, v_f_204_, v_x_205_, v_prio_206_, v_sync_boxed_208_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg___lam__0(lean_object* v_f_210_, lean_object* v_x_211_){
_start:
{
if (lean_ptr_tag(v_x_211_) == 0)
{
lean_object* v_a_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_220_; 
lean_dec_ref(v_f_210_);
v_a_212_ = lean_ctor_get(v_x_211_, 0);
v_isSharedCheck_220_ = !lean_is_exclusive(v_x_211_);
if (v_isSharedCheck_220_ == 0)
{
v___x_214_ = v_x_211_;
v_isShared_215_ = v_isSharedCheck_220_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_a_212_);
lean_dec(v_x_211_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_220_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_217_; 
if (v_isShared_215_ == 0)
{
v___x_217_ = v___x_214_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_a_212_);
v___x_217_ = v_reuseFailAlloc_219_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; 
v___x_218_ = lean_task_pure(v___x_217_);
return v___x_218_;
}
}
}
else
{
lean_object* v_a_221_; lean_object* v___x_222_; 
v_a_221_ = lean_ctor_get(v_x_211_, 0);
lean_inc(v_a_221_);
lean_dec_ref_known(v_x_211_, 1);
v___x_222_ = lean_apply_1(v_f_210_, v_a_221_);
return v___x_222_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg(lean_object* v_x_223_, lean_object* v_f_224_, lean_object* v_prio_225_, uint8_t v_sync_226_){
_start:
{
lean_object* v___f_227_; lean_object* v___x_228_; 
v___f_227_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_227_, 0, v_f_224_);
v___x_228_ = lean_task_bind(v_x_223_, v___f_227_, v_prio_225_, v_sync_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___redArg___boxed(lean_object* v_x_229_, lean_object* v_f_230_, lean_object* v_prio_231_, lean_object* v_sync_232_){
_start:
{
uint8_t v_sync_boxed_233_; lean_object* v_res_234_; 
v_sync_boxed_233_ = lean_unbox(v_sync_232_);
v_res_234_ = l_Std_Async_ETask_bind___redArg(v_x_229_, v_f_230_, v_prio_231_, v_sync_boxed_233_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind(lean_object* v_00_u03b5_235_, lean_object* v_00_u03b1_236_, lean_object* v_00_u03b2_237_, lean_object* v_x_238_, lean_object* v_f_239_, lean_object* v_prio_240_, uint8_t v_sync_241_){
_start:
{
lean_object* v___f_242_; lean_object* v___x_243_; 
v___f_242_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_242_, 0, v_f_239_);
v___x_243_ = lean_task_bind(v_x_238_, v___f_242_, v_prio_240_, v_sync_241_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bind___boxed(lean_object* v_00_u03b5_244_, lean_object* v_00_u03b1_245_, lean_object* v_00_u03b2_246_, lean_object* v_x_247_, lean_object* v_f_248_, lean_object* v_prio_249_, lean_object* v_sync_250_){
_start:
{
uint8_t v_sync_boxed_251_; lean_object* v_res_252_; 
v_sync_boxed_251_ = lean_unbox(v_sync_250_);
v_res_252_ = l_Std_Async_ETask_bind(v_00_u03b5_244_, v_00_u03b1_245_, v_00_u03b2_246_, v_x_247_, v_f_248_, v_prio_249_, v_sync_boxed_251_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___lam__0(lean_object* v_f_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_a_257_; 
if (lean_ptr_tag(v_a_254_) == 0)
{
lean_object* v_a_260_; 
lean_dec_ref(v_f_253_);
v_a_260_ = lean_ctor_get(v_a_254_, 0);
lean_inc(v_a_260_);
lean_dec_ref_known(v_a_254_, 1);
v_a_257_ = v_a_260_;
goto v___jp_256_;
}
else
{
lean_object* v_a_261_; lean_object* v___x_262_; 
v_a_261_ = lean_ctor_get(v_a_254_, 0);
lean_inc(v_a_261_);
lean_dec_ref_known(v_a_254_, 1);
v___x_262_ = lean_apply_2(v_f_253_, v_a_261_, lean_box(0));
if (lean_ptr_tag(v___x_262_) == 0)
{
lean_object* v_a_263_; 
v_a_263_ = lean_ctor_get(v___x_262_, 0);
lean_inc(v_a_263_);
lean_dec_ref_known(v___x_262_, 1);
return v_a_263_;
}
else
{
lean_object* v_a_264_; 
v_a_264_ = lean_ctor_get(v___x_262_, 0);
lean_inc(v_a_264_);
lean_dec_ref_known(v___x_262_, 1);
v_a_257_ = v_a_264_;
goto v___jp_256_;
}
}
v___jp_256_:
{
lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_258_, 0, v_a_257_);
v___x_259_ = lean_task_pure(v___x_258_);
return v___x_259_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___lam__0___boxed(lean_object* v_f_265_, lean_object* v_a_266_, lean_object* v___y_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Std_Async_ETask_bindEIO___redArg___lam__0(v_f_265_, v_a_266_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg(lean_object* v_x_269_, lean_object* v_f_270_, lean_object* v_prio_271_, uint8_t v_sync_272_){
_start:
{
lean_object* v___f_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___f_274_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bindEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_274_, 0, v_f_270_);
v___x_275_ = lean_io_bind_task(v_x_269_, v___f_274_, v_prio_271_, v_sync_272_);
v___x_276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_276_, 0, v___x_275_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___redArg___boxed(lean_object* v_x_277_, lean_object* v_f_278_, lean_object* v_prio_279_, lean_object* v_sync_280_, lean_object* v_a_281_){
_start:
{
uint8_t v_sync_boxed_282_; lean_object* v_res_283_; 
v_sync_boxed_282_ = lean_unbox(v_sync_280_);
v_res_283_ = l_Std_Async_ETask_bindEIO___redArg(v_x_277_, v_f_278_, v_prio_279_, v_sync_boxed_282_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO(lean_object* v_00_u03b5_284_, lean_object* v_00_u03b1_285_, lean_object* v_00_u03b2_286_, lean_object* v_x_287_, lean_object* v_f_288_, lean_object* v_prio_289_, uint8_t v_sync_290_){
_start:
{
lean_object* v___f_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___f_292_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bindEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_292_, 0, v_f_288_);
v___x_293_ = lean_io_bind_task(v_x_287_, v___f_292_, v_prio_289_, v_sync_290_);
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_bindEIO___boxed(lean_object* v_00_u03b5_295_, lean_object* v_00_u03b1_296_, lean_object* v_00_u03b2_297_, lean_object* v_x_298_, lean_object* v_f_299_, lean_object* v_prio_300_, lean_object* v_sync_301_, lean_object* v_a_302_){
_start:
{
uint8_t v_sync_boxed_303_; lean_object* v_res_304_; 
v_sync_boxed_303_ = lean_unbox(v_sync_301_);
v_res_304_ = l_Std_Async_ETask_bindEIO(v_00_u03b5_295_, v_00_u03b1_296_, v_00_u03b2_297_, v_x_298_, v_f_299_, v_prio_300_, v_sync_boxed_303_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0(lean_object* v_f_305_, lean_object* v_a_306_){
_start:
{
lean_object* v_a_309_; 
if (lean_ptr_tag(v_a_306_) == 0)
{
lean_object* v_a_311_; 
lean_dec_ref(v_f_305_);
v_a_311_ = lean_ctor_get(v_a_306_, 0);
lean_inc(v_a_311_);
lean_dec_ref_known(v_a_306_, 1);
v_a_309_ = v_a_311_;
goto v___jp_308_;
}
else
{
lean_object* v_a_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_322_; 
v_a_312_ = lean_ctor_get(v_a_306_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v_a_306_);
if (v_isSharedCheck_322_ == 0)
{
v___x_314_ = v_a_306_;
v_isShared_315_ = v_isSharedCheck_322_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_a_312_);
lean_dec(v_a_306_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_322_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_316_; 
v___x_316_ = lean_apply_2(v_f_305_, v_a_312_, lean_box(0));
if (lean_ptr_tag(v___x_316_) == 0)
{
lean_object* v_a_317_; lean_object* v___x_319_; 
v_a_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_317_);
lean_dec_ref_known(v___x_316_, 1);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 0, v_a_317_);
v___x_319_ = v___x_314_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_a_317_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
else
{
lean_object* v_a_321_; 
lean_del_object(v___x_314_);
v_a_321_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_321_);
lean_dec_ref_known(v___x_316_, 1);
v_a_309_ = v_a_321_;
goto v___jp_308_;
}
}
}
v___jp_308_:
{
lean_object* v___x_310_; 
v___x_310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_310_, 0, v_a_309_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed(lean_object* v_f_323_, lean_object* v_a_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l_Std_Async_ETask_mapEIO___redArg___lam__0(v_f_323_, v_a_324_);
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg(lean_object* v_f_327_, lean_object* v_x_328_, lean_object* v_prio_329_, uint8_t v_sync_330_){
_start:
{
lean_object* v___f_332_; lean_object* v___x_333_; 
v___f_332_ = lean_alloc_closure((void*)(l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_332_, 0, v_f_327_);
v___x_333_ = lean_io_map_task(v___f_332_, v_x_328_, v_prio_329_, v_sync_330_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___redArg___boxed(lean_object* v_f_334_, lean_object* v_x_335_, lean_object* v_prio_336_, lean_object* v_sync_337_, lean_object* v_a_338_){
_start:
{
uint8_t v_sync_boxed_339_; lean_object* v_res_340_; 
v_sync_boxed_339_ = lean_unbox(v_sync_337_);
v_res_340_ = l_Std_Async_ETask_mapEIO___redArg(v_f_334_, v_x_335_, v_prio_336_, v_sync_boxed_339_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO(lean_object* v_00_u03b1_341_, lean_object* v_00_u03b5_342_, lean_object* v_00_u03b2_343_, lean_object* v_f_344_, lean_object* v_x_345_, lean_object* v_prio_346_, uint8_t v_sync_347_){
_start:
{
lean_object* v___f_349_; lean_object* v___x_350_; 
v___f_349_ = lean_alloc_closure((void*)(l_Std_Async_ETask_mapEIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_349_, 0, v_f_344_);
v___x_350_ = lean_io_map_task(v___f_349_, v_x_345_, v_prio_346_, v_sync_347_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_mapEIO___boxed(lean_object* v_00_u03b1_351_, lean_object* v_00_u03b5_352_, lean_object* v_00_u03b2_353_, lean_object* v_f_354_, lean_object* v_x_355_, lean_object* v_prio_356_, lean_object* v_sync_357_, lean_object* v_a_358_){
_start:
{
uint8_t v_sync_boxed_359_; lean_object* v_res_360_; 
v_sync_boxed_359_ = lean_unbox(v_sync_357_);
v_res_360_ = l_Std_Async_ETask_mapEIO(v_00_u03b1_351_, v_00_u03b5_352_, v_00_u03b2_353_, v_f_354_, v_x_355_, v_prio_356_, v_sync_boxed_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___redArg(lean_object* v_x_361_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = lean_task_get_own(v_x_361_);
if (lean_obj_tag(v___x_363_) == 0)
{
lean_object* v_a_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_371_; 
v_a_364_ = lean_ctor_get(v___x_363_, 0);
v_isSharedCheck_371_ = !lean_is_exclusive(v___x_363_);
if (v_isSharedCheck_371_ == 0)
{
v___x_366_ = v___x_363_;
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_a_364_);
lean_dec(v___x_363_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_369_; 
if (v_isShared_367_ == 0)
{
lean_ctor_set_tag(v___x_366_, 1);
v___x_369_ = v___x_366_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_a_364_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
return v___x_369_;
}
}
}
else
{
lean_object* v_a_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_379_; 
v_a_372_ = lean_ctor_get(v___x_363_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_363_);
if (v_isSharedCheck_379_ == 0)
{
v___x_374_ = v___x_363_;
v_isShared_375_ = v_isSharedCheck_379_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_a_372_);
lean_dec(v___x_363_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_379_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v___x_377_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set_tag(v___x_374_, 0);
v___x_377_ = v___x_374_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_a_372_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___redArg___boxed(lean_object* v_x_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Std_Async_ETask_block___redArg(v_x_380_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_block(lean_object* v_00_u03b5_383_, lean_object* v_00_u03b1_384_, lean_object* v_x_385_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = lean_task_get_own(v_x_385_);
if (lean_obj_tag(v___x_387_) == 0)
{
lean_object* v_a_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_395_; 
v_a_388_ = lean_ctor_get(v___x_387_, 0);
v_isSharedCheck_395_ = !lean_is_exclusive(v___x_387_);
if (v_isSharedCheck_395_ == 0)
{
v___x_390_ = v___x_387_;
v_isShared_391_ = v_isSharedCheck_395_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_a_388_);
lean_dec(v___x_387_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_395_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_393_; 
if (v_isShared_391_ == 0)
{
lean_ctor_set_tag(v___x_390_, 1);
v___x_393_ = v___x_390_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v_a_388_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
}
else
{
lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_403_; 
v_a_396_ = lean_ctor_get(v___x_387_, 0);
v_isSharedCheck_403_ = !lean_is_exclusive(v___x_387_);
if (v_isSharedCheck_403_ == 0)
{
v___x_398_ = v___x_387_;
v_isShared_399_ = v_isSharedCheck_403_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_dec(v___x_387_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_403_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_401_; 
if (v_isShared_399_ == 0)
{
lean_ctor_set_tag(v___x_398_, 0);
v___x_401_ = v___x_398_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_a_396_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
return v___x_401_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_block___boxed(lean_object* v_00_u03b5_404_, lean_object* v_00_u03b1_405_, lean_object* v_x_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Std_Async_ETask_block(v_00_u03b5_404_, v_00_u03b1_405_, v_x_406_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg(lean_object* v_x_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_IO_Promise_result_x21___redArg(v_x_409_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___redArg___boxed(lean_object* v_x_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l_Std_Async_ETask_ofPromise_x21___redArg(v_x_411_);
lean_dec(v_x_411_);
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21(lean_object* v_00_u03b5_413_, lean_object* v_00_u03b1_414_, lean_object* v_x_415_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l_IO_Promise_result_x21___redArg(v_x_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPromise_x21___boxed(lean_object* v_00_u03b5_417_, lean_object* v_00_u03b1_418_, lean_object* v_x_419_){
_start:
{
lean_object* v_res_420_; 
v_res_420_ = l_Std_Async_ETask_ofPromise_x21(v_00_u03b5_417_, v_00_u03b1_418_, v_x_419_);
lean_dec(v_x_419_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___redArg(lean_object* v_x_422_){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; lean_object* v___x_427_; 
v___x_423_ = ((lean_object*)(l_Std_Async_ETask_ofPurePromise___redArg___closed__0));
v___x_424_ = l_IO_Promise_result_x21___redArg(v_x_422_);
v___x_425_ = lean_unsigned_to_nat(0u);
v___x_426_ = 1;
v___x_427_ = lean_task_map(v___x_423_, v___x_424_, v___x_425_, v___x_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___redArg___boxed(lean_object* v_x_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Std_Async_ETask_ofPurePromise___redArg(v_x_428_);
lean_dec(v_x_428_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise(lean_object* v_00_u03b1_430_, lean_object* v_00_u03b5_431_, lean_object* v_x_432_){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; uint8_t v___x_436_; lean_object* v___x_437_; 
v___x_433_ = ((lean_object*)(l_Std_Async_ETask_ofPurePromise___redArg___closed__0));
v___x_434_ = l_IO_Promise_result_x21___redArg(v_x_432_);
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = 1;
v___x_437_ = lean_task_map(v___x_433_, v___x_434_, v___x_435_, v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_ofPurePromise___boxed(lean_object* v_00_u03b1_438_, lean_object* v_00_u03b5_439_, lean_object* v_x_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_Std_Async_ETask_ofPurePromise(v_00_u03b1_438_, v_00_u03b5_439_, v_x_440_);
lean_dec(v_x_440_);
return v_res_441_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_ETask_getState___redArg(lean_object* v_x_442_){
_start:
{
uint8_t v___x_444_; 
v___x_444_ = lean_io_get_task_state(v_x_442_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_getState___redArg___boxed(lean_object* v_x_445_, lean_object* v_a_446_){
_start:
{
uint8_t v_res_447_; lean_object* v_r_448_; 
v_res_447_ = l_Std_Async_ETask_getState___redArg(v_x_445_);
lean_dec_ref(v_x_445_);
v_r_448_ = lean_box(v_res_447_);
return v_r_448_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_ETask_getState(lean_object* v_00_u03b5_449_, lean_object* v_00_u03b1_450_, lean_object* v_x_451_){
_start:
{
uint8_t v___x_453_; 
v___x_453_ = lean_io_get_task_state(v_x_451_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_getState___boxed(lean_object* v_00_u03b5_454_, lean_object* v_00_u03b1_455_, lean_object* v_x_456_, lean_object* v_a_457_){
_start:
{
uint8_t v_res_458_; lean_object* v_r_459_; 
v_res_458_ = l_Std_Async_ETask_getState(v_00_u03b5_454_, v_00_u03b1_455_, v_x_456_);
lean_dec_ref(v_x_456_);
v_r_459_ = lean_box(v_res_458_);
return v_r_459_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___lam__1(lean_object* v_00_u03b1_460_, lean_object* v_00_u03b2_461_, lean_object* v_f_462_, lean_object* v_x_463_){
_start:
{
lean_object* v___f_464_; lean_object* v___x_465_; uint8_t v___x_466_; lean_object* v___x_467_; 
v___f_464_ = lean_alloc_closure((void*)(l_Std_Async_ETask_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_464_, 0, v_f_462_);
v___x_465_ = lean_unsigned_to_nat(0u);
v___x_466_ = 0;
v___x_467_ = lean_task_map(v___f_464_, v_x_463_, v___x_465_, v___x_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___lam__0(lean_object* v___f_468_, lean_object* v_00_u03b1_469_, lean_object* v_00_u03b2_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_473_, 0, lean_box(0));
lean_closure_set(v___x_473_, 1, lean_box(0));
lean_closure_set(v___x_473_, 2, v___y_471_);
v___x_474_ = lean_apply_4(v___f_468_, lean_box(0), lean_box(0), v___x_473_, v___y_472_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg(){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = ((lean_object*)(l_Std_Async_ETask_instFunctor___redArg___closed__2));
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor___redArg___boxed(lean_object* v___dummy_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Std_Async_ETask_instFunctor___redArg();
return v_res_484_;
}
}
static lean_object* _init_l_Std_Async_ETask_instFunctor___closed__0(void){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = l_Std_Async_ETask_instFunctor___redArg();
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instFunctor(lean_object* v_00_u03b5_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = lean_obj_once(&l_Std_Async_ETask_instFunctor___closed__0, &l_Std_Async_ETask_instFunctor___closed__0_once, _init_l_Std_Async_ETask_instFunctor___closed__0);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__0(lean_object* v_00_u03b1_488_, lean_object* v___y_489_){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_490_, 0, v___y_489_);
v___x_491_ = lean_task_pure(v___x_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__1(lean_object* v_a_492_, lean_object* v_x_493_){
_start:
{
if (lean_ptr_tag(v_x_493_) == 0)
{
lean_object* v_a_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_501_; 
lean_dec(v_a_492_);
v_a_494_ = lean_ctor_get(v_x_493_, 0);
v_isSharedCheck_501_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_501_ == 0)
{
v___x_496_ = v_x_493_;
v_isShared_497_ = v_isSharedCheck_501_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_a_494_);
lean_dec(v_x_493_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_501_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_499_; 
if (v_isShared_497_ == 0)
{
v___x_499_ = v___x_496_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v_a_494_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
}
else
{
lean_object* v_a_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_510_; 
v_a_502_ = lean_ctor_get(v_x_493_, 0);
v_isSharedCheck_510_ = !lean_is_exclusive(v_x_493_);
if (v_isSharedCheck_510_ == 0)
{
v___x_504_ = v_x_493_;
v_isShared_505_ = v_isSharedCheck_510_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_a_502_);
lean_dec(v_x_493_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_510_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v___x_506_; lean_object* v___x_508_; 
v___x_506_ = lean_apply_1(v_a_492_, v_a_502_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 0, v___x_506_);
v___x_508_ = v___x_504_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v___x_506_);
v___x_508_ = v_reuseFailAlloc_509_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
return v___x_508_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__2(lean_object* v_x_511_, lean_object* v_x_512_){
_start:
{
if (lean_ptr_tag(v_x_512_) == 0)
{
lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_521_; 
lean_dec_ref(v_x_511_);
v_a_513_ = lean_ctor_get(v_x_512_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v_x_512_);
if (v_isSharedCheck_521_ == 0)
{
v___x_515_ = v_x_512_;
v_isShared_516_ = v_isSharedCheck_521_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_dec(v_x_512_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_521_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_518_; 
if (v_isShared_516_ == 0)
{
v___x_518_ = v___x_515_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_a_513_);
v___x_518_ = v_reuseFailAlloc_520_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; 
v___x_519_ = lean_task_pure(v___x_518_);
return v___x_519_;
}
}
}
else
{
lean_object* v_a_522_; lean_object* v___f_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; lean_object* v___x_528_; 
v_a_522_ = lean_ctor_get(v_x_512_, 0);
lean_inc(v_a_522_);
lean_dec_ref_known(v_x_512_, 1);
v___f_523_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_523_, 0, v_a_522_);
v___x_524_ = lean_box(0);
v___x_525_ = lean_apply_1(v_x_511_, v___x_524_);
v___x_526_ = lean_unsigned_to_nat(0u);
v___x_527_ = 0;
v___x_528_ = lean_task_map(v___f_523_, v___x_525_, v___x_526_, v___x_527_);
return v___x_528_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__3(lean_object* v_00_u03b1_529_, lean_object* v_00_u03b2_530_, lean_object* v_f_531_, lean_object* v_x_532_){
_start:
{
lean_object* v___f_533_; lean_object* v___x_534_; uint8_t v___x_535_; lean_object* v___x_536_; 
v___f_533_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__2), 2, 1);
lean_closure_set(v___f_533_, 0, v_x_532_);
v___x_534_ = lean_unsigned_to_nat(0u);
v___x_535_ = 0;
v___x_536_ = lean_task_bind(v_f_531_, v___f_533_, v___x_534_, v___x_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__5(lean_object* v_00_u03b1_537_, lean_object* v_00_u03b2_538_, lean_object* v_x_539_, lean_object* v_f_540_){
_start:
{
lean_object* v___f_541_; lean_object* v___x_542_; uint8_t v___x_543_; lean_object* v___x_544_; 
v___f_541_ = lean_alloc_closure((void*)(l_Std_Async_ETask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_541_, 0, v_f_540_);
v___x_542_ = lean_unsigned_to_nat(0u);
v___x_543_ = 0;
v___x_544_ = lean_task_bind(v_x_539_, v___f_541_, v___x_542_, v___x_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__4(lean_object* v___f_545_, lean_object* v_a_546_, lean_object* v_x_547_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = lean_apply_2(v___f_545_, lean_box(0), v_a_546_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__4___boxed(lean_object* v___f_549_, lean_object* v_a_550_, lean_object* v_x_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Std_Async_ETask_instMonad___redArg___lam__4(v___f_549_, v_a_550_, v_x_551_);
lean_dec(v_x_551_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__6(lean_object* v___f_553_, lean_object* v_y_554_, lean_object* v___f_555_, lean_object* v_a_556_){
_start:
{
lean_object* v___f_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v___f_557_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__4___boxed), 3, 2);
lean_closure_set(v___f_557_, 0, v___f_553_);
lean_closure_set(v___f_557_, 1, v_a_556_);
v___x_558_ = lean_box(0);
v___x_559_ = lean_apply_1(v_y_554_, v___x_558_);
v___x_560_ = lean_apply_4(v___f_555_, lean_box(0), lean_box(0), v___x_559_, v___f_557_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__7(lean_object* v___f_561_, lean_object* v___f_562_, lean_object* v_00_u03b1_563_, lean_object* v_00_u03b2_564_, lean_object* v_x_565_, lean_object* v_y_566_){
_start:
{
lean_object* v___f_567_; lean_object* v___x_568_; 
lean_inc_ref(v___f_562_);
v___f_567_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__6), 4, 3);
lean_closure_set(v___f_567_, 0, v___f_561_);
lean_closure_set(v___f_567_, 1, v_y_566_);
lean_closure_set(v___f_567_, 2, v___f_562_);
v___x_568_ = lean_apply_4(v___f_562_, lean_box(0), lean_box(0), v_x_565_, v___f_567_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__8(lean_object* v_y_569_, lean_object* v_x_570_){
_start:
{
if (lean_ptr_tag(v_x_570_) == 0)
{
lean_object* v_a_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_579_; 
lean_dec_ref(v_y_569_);
v_a_571_ = lean_ctor_get(v_x_570_, 0);
v_isSharedCheck_579_ = !lean_is_exclusive(v_x_570_);
if (v_isSharedCheck_579_ == 0)
{
v___x_573_ = v_x_570_;
v_isShared_574_ = v_isSharedCheck_579_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_a_571_);
lean_dec(v_x_570_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_579_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_576_; 
if (v_isShared_574_ == 0)
{
v___x_576_ = v___x_573_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v_a_571_);
v___x_576_ = v_reuseFailAlloc_578_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
lean_object* v___x_577_; 
v___x_577_ = lean_task_pure(v___x_576_);
return v___x_577_;
}
}
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; 
lean_dec_ref_known(v_x_570_, 1);
v___x_580_ = lean_box(0);
v___x_581_ = lean_apply_1(v_y_569_, v___x_580_);
return v___x_581_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___lam__9(lean_object* v_00_u03b1_582_, lean_object* v_00_u03b2_583_, lean_object* v_x_584_, lean_object* v_y_585_){
_start:
{
lean_object* v___f_586_; lean_object* v___x_587_; uint8_t v___x_588_; lean_object* v___x_589_; 
v___f_586_ = lean_alloc_closure((void*)(l_Std_Async_ETask_instMonad___redArg___lam__8), 2, 1);
lean_closure_set(v___f_586_, 0, v_y_585_);
v___x_587_ = lean_unsigned_to_nat(0u);
v___x_588_ = 0;
v___x_589_ = lean_task_bind(v_x_584_, v___f_586_, v___x_587_, v___x_588_);
return v___x_589_;
}
}
static lean_object* _init_l_Std_Async_ETask_instMonad___redArg___closed__5(void){
_start:
{
lean_object* v___f_597_; lean_object* v___f_598_; lean_object* v___f_599_; lean_object* v___f_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v___f_597_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__4));
v___f_598_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__3));
v___f_599_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__1));
v___f_600_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__0));
v___x_601_ = lean_obj_once(&l_Std_Async_ETask_instFunctor___closed__0, &l_Std_Async_ETask_instFunctor___closed__0_once, _init_l_Std_Async_ETask_instFunctor___closed__0);
v___x_602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
lean_ctor_set(v___x_602_, 1, v___f_600_);
lean_ctor_set(v___x_602_, 2, v___f_599_);
lean_ctor_set(v___x_602_, 3, v___f_598_);
lean_ctor_set(v___x_602_, 4, v___f_597_);
return v___x_602_;
}
}
static lean_object* _init_l_Std_Async_ETask_instMonad___redArg___closed__6(void){
_start:
{
lean_object* v___f_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v___f_603_ = ((lean_object*)(l_Std_Async_ETask_instMonad___redArg___closed__2));
v___x_604_ = lean_obj_once(&l_Std_Async_ETask_instMonad___redArg___closed__5, &l_Std_Async_ETask_instMonad___redArg___closed__5_once, _init_l_Std_Async_ETask_instMonad___redArg___closed__5);
v___x_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
lean_ctor_set(v___x_605_, 1, v___f_603_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg(){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = lean_obj_once(&l_Std_Async_ETask_instMonad___redArg___closed__6, &l_Std_Async_ETask_instMonad___redArg___closed__6_once, _init_l_Std_Async_ETask_instMonad___redArg___closed__6);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad___redArg___boxed(lean_object* v___dummy_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_Std_Async_ETask_instMonad___redArg();
return v_res_609_;
}
}
static lean_object* _init_l_Std_Async_ETask_instMonad___closed__0(void){
_start:
{
lean_object* v___x_610_; 
v___x_610_ = l_Std_Async_ETask_instMonad___redArg();
return v___x_610_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_ETask_instMonad(lean_object* v_00_u03b5_611_){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = lean_obj_once(&l_Std_Async_ETask_instMonad___closed__0, &l_Std_Async_ETask_instMonad___closed__0_once, _init_l_Std_Async_ETask_instMonad___closed__0);
return v___x_612_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___lam__0(lean_object* v_f_613_, lean_object* v_a_614_){
_start:
{
lean_object* v_a_617_; 
if (lean_ptr_tag(v_a_614_) == 0)
{
lean_object* v_a_619_; 
lean_dec_ref(v_f_613_);
v_a_619_ = lean_ctor_get(v_a_614_, 0);
lean_inc(v_a_619_);
lean_dec_ref_known(v_a_614_, 1);
v_a_617_ = v_a_619_;
goto v___jp_616_;
}
else
{
lean_object* v_a_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_630_; 
v_a_620_ = lean_ctor_get(v_a_614_, 0);
v_isSharedCheck_630_ = !lean_is_exclusive(v_a_614_);
if (v_isSharedCheck_630_ == 0)
{
v___x_622_ = v_a_614_;
v_isShared_623_ = v_isSharedCheck_630_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_a_620_);
lean_dec(v_a_614_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_630_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___x_624_; 
v___x_624_ = lean_apply_2(v_f_613_, v_a_620_, lean_box(0));
if (lean_ptr_tag(v___x_624_) == 0)
{
lean_object* v_a_625_; lean_object* v___x_627_; 
v_a_625_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v___x_624_, 1);
if (v_isShared_623_ == 0)
{
lean_ctor_set(v___x_622_, 0, v_a_625_);
v___x_627_ = v___x_622_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v_a_625_);
v___x_627_ = v_reuseFailAlloc_628_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
return v___x_627_;
}
}
else
{
lean_object* v_a_629_; 
lean_del_object(v___x_622_);
v_a_629_ = lean_ctor_get(v___x_624_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_624_, 1);
v_a_617_ = v_a_629_;
goto v___jp_616_;
}
}
}
v___jp_616_:
{
lean_object* v___x_618_; 
v___x_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_618_, 0, v_a_617_);
return v___x_618_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed(lean_object* v_f_631_, lean_object* v_a_632_, lean_object* v___y_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Std_Async_AsyncTask_mapIO___redArg___lam__0(v_f_631_, v_a_632_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg(lean_object* v_f_635_, lean_object* v_x_636_, lean_object* v_prio_637_, uint8_t v_sync_638_){
_start:
{
lean_object* v___f_640_; lean_object* v___x_641_; 
v___f_640_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_640_, 0, v_f_635_);
v___x_641_ = lean_io_map_task(v___f_640_, v_x_636_, v_prio_637_, v_sync_638_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___redArg___boxed(lean_object* v_f_642_, lean_object* v_x_643_, lean_object* v_prio_644_, lean_object* v_sync_645_, lean_object* v_a_646_){
_start:
{
uint8_t v_sync_boxed_647_; lean_object* v_res_648_; 
v_sync_boxed_647_ = lean_unbox(v_sync_645_);
v_res_648_ = l_Std_Async_AsyncTask_mapIO___redArg(v_f_642_, v_x_643_, v_prio_644_, v_sync_boxed_647_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO(lean_object* v_00_u03b1_649_, lean_object* v_00_u03b2_650_, lean_object* v_f_651_, lean_object* v_x_652_, lean_object* v_prio_653_, uint8_t v_sync_654_){
_start:
{
lean_object* v___f_656_; lean_object* v___x_657_; 
v___f_656_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_656_, 0, v_f_651_);
v___x_657_ = lean_io_map_task(v___f_656_, v_x_652_, v_prio_653_, v_sync_654_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapIO___boxed(lean_object* v_00_u03b1_658_, lean_object* v_00_u03b2_659_, lean_object* v_f_660_, lean_object* v_x_661_, lean_object* v_prio_662_, lean_object* v_sync_663_, lean_object* v_a_664_){
_start:
{
uint8_t v_sync_boxed_665_; lean_object* v_res_666_; 
v_sync_boxed_665_ = lean_unbox(v_sync_663_);
v_res_666_ = l_Std_Async_AsyncTask_mapIO(v_00_u03b1_658_, v_00_u03b2_659_, v_f_660_, v_x_661_, v_prio_662_, v_sync_boxed_665_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_pure___redArg(lean_object* v_x_667_){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_668_, 0, v_x_667_);
v___x_669_ = lean_task_pure(v___x_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_pure(lean_object* v_00_u03b1_670_, lean_object* v_x_671_){
_start:
{
lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_672_, 0, v_x_671_);
v___x_673_ = lean_task_pure(v___x_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg___lam__0(lean_object* v_f_674_, lean_object* v_x_675_){
_start:
{
if (lean_ptr_tag(v_x_675_) == 0)
{
lean_object* v_a_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_684_; 
lean_dec_ref(v_f_674_);
v_a_676_ = lean_ctor_get(v_x_675_, 0);
v_isSharedCheck_684_ = !lean_is_exclusive(v_x_675_);
if (v_isSharedCheck_684_ == 0)
{
v___x_678_ = v_x_675_;
v_isShared_679_ = v_isSharedCheck_684_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_a_676_);
lean_dec(v_x_675_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_684_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_a_676_);
v___x_681_ = v_reuseFailAlloc_683_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
lean_object* v___x_682_; 
v___x_682_ = lean_task_pure(v___x_681_);
return v___x_682_;
}
}
}
else
{
lean_object* v_a_685_; lean_object* v___x_686_; 
v_a_685_ = lean_ctor_get(v_x_675_, 0);
lean_inc(v_a_685_);
lean_dec_ref_known(v_x_675_, 1);
v___x_686_ = lean_apply_1(v_f_674_, v_a_685_);
return v___x_686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg(lean_object* v_x_687_, lean_object* v_f_688_, lean_object* v_prio_689_, uint8_t v_sync_690_){
_start:
{
lean_object* v___f_691_; lean_object* v___x_692_; 
v___f_691_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_691_, 0, v_f_688_);
v___x_692_ = lean_task_bind(v_x_687_, v___f_691_, v_prio_689_, v_sync_690_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___redArg___boxed(lean_object* v_x_693_, lean_object* v_f_694_, lean_object* v_prio_695_, lean_object* v_sync_696_){
_start:
{
uint8_t v_sync_boxed_697_; lean_object* v_res_698_; 
v_sync_boxed_697_ = lean_unbox(v_sync_696_);
v_res_698_ = l_Std_Async_AsyncTask_bind___redArg(v_x_693_, v_f_694_, v_prio_695_, v_sync_boxed_697_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind(lean_object* v_00_u03b1_699_, lean_object* v_00_u03b2_700_, lean_object* v_x_701_, lean_object* v_f_702_, lean_object* v_prio_703_, uint8_t v_sync_704_){
_start:
{
lean_object* v___f_705_; lean_object* v___x_706_; 
v___f_705_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_705_, 0, v_f_702_);
v___x_706_ = lean_task_bind(v_x_701_, v___f_705_, v_prio_703_, v_sync_704_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bind___boxed(lean_object* v_00_u03b1_707_, lean_object* v_00_u03b2_708_, lean_object* v_x_709_, lean_object* v_f_710_, lean_object* v_prio_711_, lean_object* v_sync_712_){
_start:
{
uint8_t v_sync_boxed_713_; lean_object* v_res_714_; 
v_sync_boxed_713_ = lean_unbox(v_sync_712_);
v_res_714_ = l_Std_Async_AsyncTask_bind(v_00_u03b1_707_, v_00_u03b2_708_, v_x_709_, v_f_710_, v_prio_711_, v_sync_boxed_713_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg___lam__0(lean_object* v_f_715_, lean_object* v_x_716_){
_start:
{
if (lean_ptr_tag(v_x_716_) == 0)
{
lean_object* v_a_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_724_; 
lean_dec(v_f_715_);
v_a_717_ = lean_ctor_get(v_x_716_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v_x_716_);
if (v_isSharedCheck_724_ == 0)
{
v___x_719_ = v_x_716_;
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_a_717_);
lean_dec(v_x_716_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_722_; 
if (v_isShared_720_ == 0)
{
v___x_722_ = v___x_719_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_a_717_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
else
{
lean_object* v_a_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_733_; 
v_a_725_ = lean_ctor_get(v_x_716_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v_x_716_);
if (v_isSharedCheck_733_ == 0)
{
v___x_727_ = v_x_716_;
v_isShared_728_ = v_isSharedCheck_733_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_a_725_);
lean_dec(v_x_716_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_733_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v___x_729_; lean_object* v___x_731_; 
v___x_729_ = lean_apply_1(v_f_715_, v_a_725_);
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 0, v___x_729_);
v___x_731_ = v___x_727_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_729_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg(lean_object* v_f_734_, lean_object* v_x_735_, lean_object* v_prio_736_, uint8_t v_sync_737_){
_start:
{
lean_object* v___f_738_; lean_object* v___x_739_; 
v___f_738_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_738_, 0, v_f_734_);
v___x_739_ = lean_task_map(v___f_738_, v_x_735_, v_prio_736_, v_sync_737_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___redArg___boxed(lean_object* v_f_740_, lean_object* v_x_741_, lean_object* v_prio_742_, lean_object* v_sync_743_){
_start:
{
uint8_t v_sync_boxed_744_; lean_object* v_res_745_; 
v_sync_boxed_744_ = lean_unbox(v_sync_743_);
v_res_745_ = l_Std_Async_AsyncTask_map___redArg(v_f_740_, v_x_741_, v_prio_742_, v_sync_boxed_744_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map(lean_object* v_00_u03b1_746_, lean_object* v_00_u03b2_747_, lean_object* v_f_748_, lean_object* v_x_749_, lean_object* v_prio_750_, uint8_t v_sync_751_){
_start:
{
lean_object* v___f_752_; lean_object* v___x_753_; 
v___f_752_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_752_, 0, v_f_748_);
v___x_753_ = lean_task_map(v___f_752_, v_x_749_, v_prio_750_, v_sync_751_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_map___boxed(lean_object* v_00_u03b1_754_, lean_object* v_00_u03b2_755_, lean_object* v_f_756_, lean_object* v_x_757_, lean_object* v_prio_758_, lean_object* v_sync_759_){
_start:
{
uint8_t v_sync_boxed_760_; lean_object* v_res_761_; 
v_sync_boxed_760_ = lean_unbox(v_sync_759_);
v_res_761_ = l_Std_Async_AsyncTask_map(v_00_u03b1_754_, v_00_u03b2_755_, v_f_756_, v_x_757_, v_prio_758_, v_sync_boxed_760_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___lam__0(lean_object* v_f_762_, lean_object* v_a_763_){
_start:
{
lean_object* v_a_766_; 
if (lean_ptr_tag(v_a_763_) == 0)
{
lean_object* v_a_769_; 
lean_dec_ref(v_f_762_);
v_a_769_ = lean_ctor_get(v_a_763_, 0);
lean_inc(v_a_769_);
lean_dec_ref_known(v_a_763_, 1);
v_a_766_ = v_a_769_;
goto v___jp_765_;
}
else
{
lean_object* v_a_770_; lean_object* v___x_771_; 
v_a_770_ = lean_ctor_get(v_a_763_, 0);
lean_inc(v_a_770_);
lean_dec_ref_known(v_a_763_, 1);
v___x_771_ = lean_apply_2(v_f_762_, v_a_770_, lean_box(0));
if (lean_ptr_tag(v___x_771_) == 0)
{
lean_object* v_a_772_; 
v_a_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_772_);
lean_dec_ref_known(v___x_771_, 1);
return v_a_772_;
}
else
{
lean_object* v_a_773_; 
v_a_773_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_773_);
lean_dec_ref_known(v___x_771_, 1);
v_a_766_ = v_a_773_;
goto v___jp_765_;
}
}
v___jp_765_:
{
lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_767_, 0, v_a_766_);
v___x_768_ = lean_task_pure(v___x_767_);
return v___x_768_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___lam__0___boxed(lean_object* v_f_774_, lean_object* v_a_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_Std_Async_AsyncTask_bindIO___redArg___lam__0(v_f_774_, v_a_775_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg(lean_object* v_x_778_, lean_object* v_f_779_, lean_object* v_prio_780_, uint8_t v_sync_781_){
_start:
{
lean_object* v___f_783_; lean_object* v___x_784_; 
v___f_783_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bindIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_783_, 0, v_f_779_);
v___x_784_ = lean_io_bind_task(v_x_778_, v___f_783_, v_prio_780_, v_sync_781_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___redArg___boxed(lean_object* v_x_785_, lean_object* v_f_786_, lean_object* v_prio_787_, lean_object* v_sync_788_, lean_object* v_a_789_){
_start:
{
uint8_t v_sync_boxed_790_; lean_object* v_res_791_; 
v_sync_boxed_790_ = lean_unbox(v_sync_788_);
v_res_791_ = l_Std_Async_AsyncTask_bindIO___redArg(v_x_785_, v_f_786_, v_prio_787_, v_sync_boxed_790_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO(lean_object* v_00_u03b1_792_, lean_object* v_00_u03b2_793_, lean_object* v_x_794_, lean_object* v_f_795_, lean_object* v_prio_796_, uint8_t v_sync_797_){
_start:
{
lean_object* v___f_799_; lean_object* v___x_800_; 
v___f_799_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_bindIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_799_, 0, v_f_795_);
v___x_800_ = lean_io_bind_task(v_x_794_, v___f_799_, v_prio_796_, v_sync_797_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_bindIO___boxed(lean_object* v_00_u03b1_801_, lean_object* v_00_u03b2_802_, lean_object* v_x_803_, lean_object* v_f_804_, lean_object* v_prio_805_, lean_object* v_sync_806_, lean_object* v_a_807_){
_start:
{
uint8_t v_sync_boxed_808_; lean_object* v_res_809_; 
v_sync_boxed_808_ = lean_unbox(v_sync_806_);
v_res_809_ = l_Std_Async_AsyncTask_bindIO(v_00_u03b1_801_, v_00_u03b2_802_, v_x_803_, v_f_804_, v_prio_805_, v_sync_boxed_808_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___redArg(lean_object* v_f_810_, lean_object* v_x_811_, lean_object* v_prio_812_, uint8_t v_sync_813_){
_start:
{
lean_object* v___f_815_; lean_object* v___x_816_; 
v___f_815_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_815_, 0, v_f_810_);
v___x_816_ = lean_io_map_task(v___f_815_, v_x_811_, v_prio_812_, v_sync_813_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___redArg___boxed(lean_object* v_f_817_, lean_object* v_x_818_, lean_object* v_prio_819_, lean_object* v_sync_820_, lean_object* v_a_821_){
_start:
{
uint8_t v_sync_boxed_822_; lean_object* v_res_823_; 
v_sync_boxed_822_ = lean_unbox(v_sync_820_);
v_res_823_ = l_Std_Async_AsyncTask_mapTaskIO___redArg(v_f_817_, v_x_818_, v_prio_819_, v_sync_boxed_822_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO(lean_object* v_00_u03b1_824_, lean_object* v_00_u03b2_825_, lean_object* v_f_826_, lean_object* v_x_827_, lean_object* v_prio_828_, uint8_t v_sync_829_){
_start:
{
lean_object* v___f_831_; lean_object* v___x_832_; 
v___f_831_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_mapIO___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_831_, 0, v_f_826_);
v___x_832_ = lean_io_map_task(v___f_831_, v_x_827_, v_prio_828_, v_sync_829_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_mapTaskIO___boxed(lean_object* v_00_u03b1_833_, lean_object* v_00_u03b2_834_, lean_object* v_f_835_, lean_object* v_x_836_, lean_object* v_prio_837_, lean_object* v_sync_838_, lean_object* v_a_839_){
_start:
{
uint8_t v_sync_boxed_840_; lean_object* v_res_841_; 
v_sync_boxed_840_ = lean_unbox(v_sync_838_);
v_res_841_ = l_Std_Async_AsyncTask_mapTaskIO(v_00_u03b1_833_, v_00_u03b2_834_, v_f_835_, v_x_836_, v_prio_837_, v_sync_boxed_840_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___redArg(lean_object* v_x_842_){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = lean_task_get_own(v_x_842_);
if (lean_obj_tag(v___x_844_) == 0)
{
lean_object* v_a_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_852_; 
v_a_845_ = lean_ctor_get(v___x_844_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_844_);
if (v_isSharedCheck_852_ == 0)
{
v___x_847_ = v___x_844_;
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_a_845_);
lean_dec(v___x_844_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_848_ == 0)
{
lean_ctor_set_tag(v___x_847_, 1);
v___x_850_ = v___x_847_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_a_845_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
else
{
lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_860_; 
v_a_853_ = lean_ctor_get(v___x_844_, 0);
v_isSharedCheck_860_ = !lean_is_exclusive(v___x_844_);
if (v_isSharedCheck_860_ == 0)
{
v___x_855_ = v___x_844_;
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v___x_844_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_860_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
lean_object* v___x_858_; 
if (v_isShared_856_ == 0)
{
lean_ctor_set_tag(v___x_855_, 0);
v___x_858_ = v___x_855_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v_a_853_);
v___x_858_ = v_reuseFailAlloc_859_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
return v___x_858_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___redArg___boxed(lean_object* v_x_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_res_863_; 
v_res_863_ = l_Std_Async_AsyncTask_block___redArg(v_x_861_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block(lean_object* v_00_u03b1_864_, lean_object* v_x_865_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Std_Async_AsyncTask_block___redArg(v_x_865_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_block___boxed(lean_object* v_00_u03b1_868_, lean_object* v_x_869_, lean_object* v_a_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Std_Async_AsyncTask_block(v_00_u03b1_868_, v_x_869_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___lam__0(lean_object* v_error_872_, lean_object* v_x_873_){
_start:
{
if (!lean_is_scalar(v_x_873_))
{
lean_object* v_val_876_; 
lean_dec_ref(v_error_872_);
v_val_876_ = lean_ctor_get(v_x_873_, 0);
lean_inc(v_val_876_);
return v_val_876_;
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_874_ = lean_mk_io_user_error(v_error_872_);
v___x_875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_875_, 0, v___x_874_);
return v___x_875_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed(lean_object* v_error_877_, lean_object* v_x_878_){
_start:
{
lean_object* v_res_879_; 
v_res_879_ = l_Std_Async_AsyncTask_ofPromise___redArg___lam__0(v_error_877_, v_x_878_);
lean_dec(v_x_878_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg(lean_object* v_x_880_, lean_object* v_error_881_){
_start:
{
lean_object* v___f_882_; lean_object* v___x_883_; lean_object* v___x_884_; uint8_t v___x_885_; lean_object* v___x_886_; 
v___f_882_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_882_, 0, v_error_881_);
v___x_883_ = lean_io_promise_result_opt(v_x_880_);
v___x_884_ = lean_unsigned_to_nat(0u);
v___x_885_ = 1;
v___x_886_ = lean_task_map(v___f_882_, v___x_883_, v___x_884_, v___x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___redArg___boxed(lean_object* v_x_887_, lean_object* v_error_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l_Std_Async_AsyncTask_ofPromise___redArg(v_x_887_, v_error_888_);
lean_dec(v_x_887_);
return v_res_889_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise(lean_object* v_00_u03b1_890_, lean_object* v_x_891_, lean_object* v_error_892_){
_start:
{
lean_object* v___f_893_; lean_object* v___x_894_; lean_object* v___x_895_; uint8_t v___x_896_; lean_object* v___x_897_; 
v___f_893_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_893_, 0, v_error_892_);
v___x_894_ = lean_io_promise_result_opt(v_x_891_);
v___x_895_ = lean_unsigned_to_nat(0u);
v___x_896_ = 1;
v___x_897_ = lean_task_map(v___f_893_, v___x_894_, v___x_895_, v___x_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPromise___boxed(lean_object* v_00_u03b1_898_, lean_object* v_x_899_, lean_object* v_error_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l_Std_Async_AsyncTask_ofPromise(v_00_u03b1_898_, v_x_899_, v_error_900_);
lean_dec(v_x_899_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0(lean_object* v_error_902_, lean_object* v_x_903_){
_start:
{
if (!lean_is_scalar(v_x_903_))
{
lean_object* v_val_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_913_; 
lean_dec_ref(v_error_902_);
v_val_906_ = lean_ctor_get(v_x_903_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v_x_903_);
if (v_isSharedCheck_913_ == 0)
{
v___x_908_ = v_x_903_;
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_val_906_);
lean_dec(v_x_903_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_911_; 
if (v_isShared_909_ == 0)
{
v___x_911_ = v___x_908_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_val_906_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
else
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = lean_mk_io_user_error(v_error_902_);
v___x_905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
return v___x_905_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg(lean_object* v_x_914_, lean_object* v_error_915_){
_start:
{
lean_object* v___f_916_; lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; lean_object* v___x_920_; 
v___f_916_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0), 2, 1);
lean_closure_set(v___f_916_, 0, v_error_915_);
v___x_917_ = lean_io_promise_result_opt(v_x_914_);
v___x_918_ = lean_unsigned_to_nat(0u);
v___x_919_ = 1;
v___x_920_ = lean_task_map(v___f_916_, v___x_917_, v___x_918_, v___x_919_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___redArg___boxed(lean_object* v_x_921_, lean_object* v_error_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l_Std_Async_AsyncTask_ofPurePromise___redArg(v_x_921_, v_error_922_);
lean_dec(v_x_921_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise(lean_object* v_00_u03b1_924_, lean_object* v_x_925_, lean_object* v_error_926_){
_start:
{
lean_object* v___f_927_; lean_object* v___x_928_; lean_object* v___x_929_; uint8_t v___x_930_; lean_object* v___x_931_; 
v___f_927_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0), 2, 1);
lean_closure_set(v___f_927_, 0, v_error_926_);
v___x_928_ = lean_io_promise_result_opt(v_x_925_);
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = 1;
v___x_931_ = lean_task_map(v___f_927_, v___x_928_, v___x_929_, v___x_930_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_ofPurePromise___boxed(lean_object* v_00_u03b1_932_, lean_object* v_x_933_, lean_object* v_error_934_){
_start:
{
lean_object* v_res_935_; 
v_res_935_ = l_Std_Async_AsyncTask_ofPurePromise(v_00_u03b1_932_, v_x_933_, v_error_934_);
lean_dec(v_x_933_);
return v_res_935_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_AsyncTask_getState___redArg(lean_object* v_x_936_){
_start:
{
uint8_t v___x_938_; 
v___x_938_ = lean_io_get_task_state(v_x_936_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_getState___redArg___boxed(lean_object* v_x_939_, lean_object* v_a_940_){
_start:
{
uint8_t v_res_941_; lean_object* v_r_942_; 
v_res_941_ = l_Std_Async_AsyncTask_getState___redArg(v_x_939_);
lean_dec_ref(v_x_939_);
v_r_942_ = lean_box(v_res_941_);
return v_r_942_;
}
}
LEAN_EXPORT uint8_t l_Std_Async_AsyncTask_getState(lean_object* v_00_u03b1_943_, lean_object* v_x_944_){
_start:
{
uint8_t v___x_946_; 
v___x_946_ = lean_io_get_task_state(v_x_944_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_AsyncTask_getState___boxed(lean_object* v_00_u03b1_947_, lean_object* v_x_948_, lean_object* v_a_949_){
_start:
{
uint8_t v_res_950_; lean_object* v_r_951_; 
v_res_950_ = l_Std_Async_AsyncTask_getState(v_00_u03b1_947_, v_x_948_);
lean_dec_ref(v_x_948_);
v_r_951_ = lean_box(v_res_950_);
return v_r_951_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___redArg(lean_object* v_x_952_){
_start:
{
lean_object* v___x_953_; 
v___x_953_ = lean_obj_tag_nat(v_x_952_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___redArg___boxed(lean_object* v_x_954_){
_start:
{
lean_object* v_res_955_; 
v_res_955_ = l_Std_Async_MaybeTask_ctorIdx___impl___redArg(v_x_954_);
lean_dec_ref(v_x_954_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl(lean_object* v_00_u03b1_956_, lean_object* v_x_957_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = lean_obj_tag_nat(v_x_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorIdx___impl___boxed(lean_object* v_00_u03b1_959_, lean_object* v_x_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Std_Async_MaybeTask_ctorIdx___impl(v_00_u03b1_959_, v_x_960_);
lean_dec_ref(v_x_960_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim___redArg(lean_object* v_t_962_, lean_object* v_k_963_){
_start:
{
if (lean_ptr_tag(v_t_962_) == 0)
{
lean_object* v_a_964_; lean_object* v___x_965_; 
v_a_964_ = lean_ctor_get(v_t_962_, 0);
lean_inc(v_a_964_);
lean_dec_ref_known(v_t_962_, 1);
v___x_965_ = lean_apply_1(v_k_963_, v_a_964_);
return v___x_965_;
}
else
{
lean_object* v_a_966_; lean_object* v___x_967_; 
v_a_966_ = lean_ctor_get(v_t_962_, 0);
lean_inc_ref(v_a_966_);
lean_dec_ref_known(v_t_962_, 1);
v___x_967_ = lean_apply_1(v_k_963_, v_a_966_);
return v___x_967_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim(lean_object* v_00_u03b1_968_, lean_object* v_motive_969_, lean_object* v_ctorIdx_970_, lean_object* v_t_971_, lean_object* v_h_972_, lean_object* v_k_973_){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_971_, v_k_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ctorElim___boxed(lean_object* v_00_u03b1_975_, lean_object* v_motive_976_, lean_object* v_ctorIdx_977_, lean_object* v_t_978_, lean_object* v_h_979_, lean_object* v_k_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Std_Async_MaybeTask_ctorElim(v_00_u03b1_975_, v_motive_976_, v_ctorIdx_977_, v_t_978_, v_h_979_, v_k_980_);
lean_dec(v_ctorIdx_977_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_pure_elim___redArg(lean_object* v_t_982_, lean_object* v_pure_983_){
_start:
{
lean_object* v___x_984_; 
v___x_984_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_982_, v_pure_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_pure_elim(lean_object* v_00_u03b1_985_, lean_object* v_motive_986_, lean_object* v_t_987_, lean_object* v_h_988_, lean_object* v_pure_989_){
_start:
{
lean_object* v___x_990_; 
v___x_990_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_987_, v_pure_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ofTask_elim___redArg(lean_object* v_t_991_, lean_object* v_ofTask_992_){
_start:
{
lean_object* v___x_993_; 
v___x_993_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_991_, v_ofTask_992_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_ofTask_elim(lean_object* v_00_u03b1_994_, lean_object* v_motive_995_, lean_object* v_t_996_, lean_object* v_h_997_, lean_object* v_ofTask_998_){
_start:
{
lean_object* v___x_999_; 
v___x_999_ = l_Std_Async_MaybeTask_ctorElim___redArg(v_t_996_, v_ofTask_998_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_toTask___redArg(lean_object* v_x_1000_){
_start:
{
if (lean_ptr_tag(v_x_1000_) == 0)
{
lean_object* v_a_1001_; lean_object* v___x_1002_; 
v_a_1001_ = lean_ctor_get(v_x_1000_, 0);
lean_inc(v_a_1001_);
lean_dec_ref_known(v_x_1000_, 1);
v___x_1002_ = lean_task_pure(v_a_1001_);
return v___x_1002_;
}
else
{
lean_object* v_a_1003_; 
v_a_1003_ = lean_ctor_get(v_x_1000_, 0);
lean_inc_ref(v_a_1003_);
lean_dec_ref_known(v_x_1000_, 1);
return v_a_1003_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_toTask(lean_object* v_00_u03b1_1004_, lean_object* v_x_1005_){
_start:
{
if (lean_ptr_tag(v_x_1005_) == 0)
{
lean_object* v_a_1006_; lean_object* v___x_1007_; 
v_a_1006_ = lean_ctor_get(v_x_1005_, 0);
lean_inc(v_a_1006_);
lean_dec_ref_known(v_x_1005_, 1);
v___x_1007_ = lean_task_pure(v_a_1006_);
return v___x_1007_;
}
else
{
lean_object* v_a_1008_; 
v_a_1008_ = lean_ctor_get(v_x_1005_, 0);
lean_inc_ref(v_a_1008_);
lean_dec_ref_known(v_x_1005_, 1);
return v_a_1008_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_get___redArg(lean_object* v_x_1009_){
_start:
{
if (lean_ptr_tag(v_x_1009_) == 0)
{
lean_object* v_a_1010_; 
v_a_1010_ = lean_ctor_get(v_x_1009_, 0);
lean_inc(v_a_1010_);
lean_dec_ref_known(v_x_1009_, 1);
return v_a_1010_;
}
else
{
lean_object* v_a_1011_; lean_object* v___x_1012_; 
v_a_1011_ = lean_ctor_get(v_x_1009_, 0);
lean_inc_ref(v_a_1011_);
lean_dec_ref_known(v_x_1009_, 1);
v___x_1012_ = lean_task_get_own(v_a_1011_);
return v___x_1012_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_get(lean_object* v_00_u03b1_1013_, lean_object* v_x_1014_){
_start:
{
if (lean_ptr_tag(v_x_1014_) == 0)
{
lean_object* v_a_1015_; 
v_a_1015_ = lean_ctor_get(v_x_1014_, 0);
lean_inc(v_a_1015_);
lean_dec_ref_known(v_x_1014_, 1);
return v_a_1015_;
}
else
{
lean_object* v_a_1016_; lean_object* v___x_1017_; 
v_a_1016_ = lean_ctor_get(v_x_1014_, 0);
lean_inc_ref(v_a_1016_);
lean_dec_ref_known(v_x_1014_, 1);
v___x_1017_ = lean_task_get_own(v_a_1016_);
return v___x_1017_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___redArg(lean_object* v_f_1018_, lean_object* v_prio_1019_, uint8_t v_sync_1020_, lean_object* v_x_1021_){
_start:
{
if (lean_ptr_tag(v_x_1021_) == 0)
{
lean_object* v_a_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1030_; 
lean_dec(v_prio_1019_);
v_a_1022_ = lean_ctor_get(v_x_1021_, 0);
v_isSharedCheck_1030_ = !lean_is_exclusive(v_x_1021_);
if (v_isSharedCheck_1030_ == 0)
{
v___x_1024_ = v_x_1021_;
v_isShared_1025_ = v_isSharedCheck_1030_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_a_1022_);
lean_dec(v_x_1021_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1030_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1026_; lean_object* v___x_1028_; 
v___x_1026_ = lean_apply_1(v_f_1018_, v_a_1022_);
if (v_isShared_1025_ == 0)
{
lean_ctor_set(v___x_1024_, 0, v___x_1026_);
v___x_1028_ = v___x_1024_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v___x_1026_);
v___x_1028_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
return v___x_1028_;
}
}
}
else
{
lean_object* v_a_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1039_; 
v_a_1031_ = lean_ctor_get(v_x_1021_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v_x_1021_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1033_ = v_x_1021_;
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_a_1031_);
lean_dec(v_x_1021_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1035_ = lean_task_map(v_f_1018_, v_a_1031_, v_prio_1019_, v_sync_1020_);
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 0, v___x_1035_);
v___x_1037_ = v___x_1033_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1035_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___redArg___boxed(lean_object* v_f_1040_, lean_object* v_prio_1041_, lean_object* v_sync_1042_, lean_object* v_x_1043_){
_start:
{
uint8_t v_sync_boxed_1044_; lean_object* v_res_1045_; 
v_sync_boxed_1044_ = lean_unbox(v_sync_1042_);
v_res_1045_ = l_Std_Async_MaybeTask_map___redArg(v_f_1040_, v_prio_1041_, v_sync_boxed_1044_, v_x_1043_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map(lean_object* v_00_u03b1_1046_, lean_object* v_00_u03b2_1047_, lean_object* v_f_1048_, lean_object* v_prio_1049_, uint8_t v_sync_1050_, lean_object* v_x_1051_){
_start:
{
if (lean_ptr_tag(v_x_1051_) == 0)
{
lean_object* v_a_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1060_; 
lean_dec(v_prio_1049_);
v_a_1052_ = lean_ctor_get(v_x_1051_, 0);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_x_1051_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1054_ = v_x_1051_;
v_isShared_1055_ = v_isSharedCheck_1060_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_a_1052_);
lean_dec(v_x_1051_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1060_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1056_; lean_object* v___x_1058_; 
v___x_1056_ = lean_apply_1(v_f_1048_, v_a_1052_);
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 0, v___x_1056_);
v___x_1058_ = v___x_1054_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 1, 0);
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
else
{
lean_object* v_a_1061_; lean_object* v___x_1063_; uint8_t v_isShared_1064_; uint8_t v_isSharedCheck_1069_; 
v_a_1061_ = lean_ctor_get(v_x_1051_, 0);
v_isSharedCheck_1069_ = !lean_is_exclusive(v_x_1051_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1063_ = v_x_1051_;
v_isShared_1064_ = v_isSharedCheck_1069_;
goto v_resetjp_1062_;
}
else
{
lean_inc(v_a_1061_);
lean_dec(v_x_1051_);
v___x_1063_ = lean_box(0);
v_isShared_1064_ = v_isSharedCheck_1069_;
goto v_resetjp_1062_;
}
v_resetjp_1062_:
{
lean_object* v___x_1065_; lean_object* v___x_1067_; 
v___x_1065_ = lean_task_map(v_f_1048_, v_a_1061_, v_prio_1049_, v_sync_1050_);
if (v_isShared_1064_ == 0)
{
lean_ctor_set(v___x_1063_, 0, v___x_1065_);
v___x_1067_ = v___x_1063_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v___x_1065_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_map___boxed(lean_object* v_00_u03b1_1070_, lean_object* v_00_u03b2_1071_, lean_object* v_f_1072_, lean_object* v_prio_1073_, lean_object* v_sync_1074_, lean_object* v_x_1075_){
_start:
{
uint8_t v_sync_boxed_1076_; lean_object* v_res_1077_; 
v_sync_boxed_1076_ = lean_unbox(v_sync_1074_);
v_res_1077_ = l_Std_Async_MaybeTask_map(v_00_u03b1_1070_, v_00_u03b2_1071_, v_f_1072_, v_prio_1073_, v_sync_boxed_1076_, v_x_1075_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg___lam__0(lean_object* v_f_1078_, lean_object* v_x_1079_){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = lean_apply_1(v_f_1078_, v_x_1079_);
if (lean_ptr_tag(v___x_1080_) == 0)
{
lean_object* v_a_1081_; lean_object* v___x_1082_; 
v_a_1081_ = lean_ctor_get(v___x_1080_, 0);
lean_inc(v_a_1081_);
lean_dec_ref_known(v___x_1080_, 1);
v___x_1082_ = lean_task_pure(v_a_1081_);
return v___x_1082_;
}
else
{
lean_object* v_a_1083_; 
v_a_1083_ = lean_ctor_get(v___x_1080_, 0);
lean_inc_ref(v_a_1083_);
lean_dec_ref_known(v___x_1080_, 1);
return v_a_1083_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg(lean_object* v_t_1084_, lean_object* v_f_1085_, lean_object* v_prio_1086_, uint8_t v_sync_1087_){
_start:
{
if (lean_ptr_tag(v_t_1084_) == 0)
{
lean_object* v_a_1088_; lean_object* v___x_1089_; 
lean_dec(v_prio_1086_);
v_a_1088_ = lean_ctor_get(v_t_1084_, 0);
lean_inc(v_a_1088_);
lean_dec_ref_known(v_t_1084_, 1);
v___x_1089_ = lean_apply_1(v_f_1085_, v_a_1088_);
return v___x_1089_;
}
else
{
lean_object* v_a_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1099_; 
v_a_1090_ = lean_ctor_get(v_t_1084_, 0);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_t_1084_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1092_ = v_t_1084_;
v_isShared_1093_ = v_isSharedCheck_1099_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_a_1090_);
lean_dec(v_t_1084_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1099_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___f_1094_; lean_object* v___x_1095_; lean_object* v___x_1097_; 
v___f_1094_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1094_, 0, v_f_1085_);
v___x_1095_ = lean_task_bind(v_a_1090_, v___f_1094_, v_prio_1086_, v_sync_1087_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 0, v___x_1095_);
v___x_1097_ = v___x_1092_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1095_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___redArg___boxed(lean_object* v_t_1100_, lean_object* v_f_1101_, lean_object* v_prio_1102_, lean_object* v_sync_1103_){
_start:
{
uint8_t v_sync_boxed_1104_; lean_object* v_res_1105_; 
v_sync_boxed_1104_ = lean_unbox(v_sync_1103_);
v_res_1105_ = l_Std_Async_MaybeTask_bind___redArg(v_t_1100_, v_f_1101_, v_prio_1102_, v_sync_boxed_1104_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind(lean_object* v_00_u03b1_1106_, lean_object* v_00_u03b2_1107_, lean_object* v_t_1108_, lean_object* v_f_1109_, lean_object* v_prio_1110_, uint8_t v_sync_1111_){
_start:
{
if (lean_ptr_tag(v_t_1108_) == 0)
{
lean_object* v_a_1112_; lean_object* v___x_1113_; 
lean_dec(v_prio_1110_);
v_a_1112_ = lean_ctor_get(v_t_1108_, 0);
lean_inc(v_a_1112_);
lean_dec_ref_known(v_t_1108_, 1);
v___x_1113_ = lean_apply_1(v_f_1109_, v_a_1112_);
return v___x_1113_;
}
else
{
lean_object* v_a_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1123_; 
v_a_1114_ = lean_ctor_get(v_t_1108_, 0);
v_isSharedCheck_1123_ = !lean_is_exclusive(v_t_1108_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1116_ = v_t_1108_;
v_isShared_1117_ = v_isSharedCheck_1123_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_a_1114_);
lean_dec(v_t_1108_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1123_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___f_1118_; lean_object* v___x_1119_; lean_object* v___x_1121_; 
v___f_1118_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1118_, 0, v_f_1109_);
v___x_1119_ = lean_task_bind(v_a_1114_, v___f_1118_, v_prio_1110_, v_sync_1111_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 0, v___x_1119_);
v___x_1121_ = v___x_1116_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v___x_1119_);
v___x_1121_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
return v___x_1121_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_bind___boxed(lean_object* v_00_u03b1_1124_, lean_object* v_00_u03b2_1125_, lean_object* v_t_1126_, lean_object* v_f_1127_, lean_object* v_prio_1128_, lean_object* v_sync_1129_){
_start:
{
uint8_t v_sync_boxed_1130_; lean_object* v_res_1131_; 
v_sync_boxed_1130_ = lean_unbox(v_sync_1129_);
v_res_1131_ = l_Std_Async_MaybeTask_bind(v_00_u03b1_1124_, v_00_u03b2_1125_, v_t_1126_, v_f_1127_, v_prio_1128_, v_sync_boxed_1130_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask___redArg___lam__0(lean_object* v_x_1132_){
_start:
{
if (lean_ptr_tag(v_x_1132_) == 0)
{
lean_object* v_a_1133_; lean_object* v___x_1134_; 
v_a_1133_ = lean_ctor_get(v_x_1132_, 0);
lean_inc(v_a_1133_);
lean_dec_ref_known(v_x_1132_, 1);
v___x_1134_ = lean_task_pure(v_a_1133_);
return v___x_1134_;
}
else
{
lean_object* v_a_1135_; 
v_a_1135_ = lean_ctor_get(v_x_1132_, 0);
lean_inc_ref(v_a_1135_);
lean_dec_ref_known(v_x_1132_, 1);
return v_a_1135_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask___redArg(lean_object* v_t_1137_){
_start:
{
lean_object* v___f_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; 
v___f_1138_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1139_ = lean_unsigned_to_nat(0u);
v___x_1140_ = 1;
v___x_1141_ = lean_task_bind(v_t_1137_, v___f_1138_, v___x_1139_, v___x_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_joinTask(lean_object* v_00_u03b1_1142_, lean_object* v_t_1143_){
_start:
{
lean_object* v___f_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; lean_object* v___x_1147_; 
v___f_1144_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1145_ = lean_unsigned_to_nat(0u);
v___x_1146_ = 1;
v___x_1147_ = lean_task_bind(v_t_1143_, v___f_1144_, v___x_1145_, v___x_1146_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instFunctor___lam__0(lean_object* v_00_u03b1_1148_, lean_object* v_00_u03b2_1149_, lean_object* v_f_1150_, lean_object* v___y_1151_){
_start:
{
if (lean_ptr_tag(v___y_1151_) == 0)
{
lean_object* v_a_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1160_; 
v_a_1152_ = lean_ctor_get(v___y_1151_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___y_1151_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1154_ = v___y_1151_;
v_isShared_1155_ = v_isSharedCheck_1160_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_a_1152_);
lean_dec(v___y_1151_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1160_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1156_; lean_object* v___x_1158_; 
v___x_1156_ = lean_apply_1(v_f_1150_, v_a_1152_);
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 0, v___x_1156_);
v___x_1158_ = v___x_1154_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v___x_1156_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
else
{
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1171_; 
v_a_1161_ = lean_ctor_get(v___y_1151_, 0);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___y_1151_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1163_ = v___y_1151_;
v_isShared_1164_ = v_isSharedCheck_1171_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___y_1151_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1171_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1165_; uint8_t v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1169_; 
v___x_1165_ = lean_unsigned_to_nat(0u);
v___x_1166_ = 0;
v___x_1167_ = lean_task_map(v_f_1150_, v_a_1161_, v___x_1165_, v___x_1166_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set(v___x_1163_, 0, v___x_1167_);
v___x_1169_ = v___x_1163_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___x_1167_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instFunctor___lam__1(lean_object* v___f_1172_, lean_object* v_00_u03b1_1173_, lean_object* v_00_u03b2_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1177_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_1177_, 0, lean_box(0));
lean_closure_set(v___x_1177_, 1, lean_box(0));
lean_closure_set(v___x_1177_, 2, v___y_1175_);
v___x_1178_ = lean_apply_4(v___f_1172_, lean_box(0), lean_box(0), v___x_1177_, v___y_1176_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__0(lean_object* v_00_u03b1_1186_, lean_object* v___y_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___y_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__1(lean_object* v_x_1189_, lean_object* v_y_1190_){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = lean_box(0);
v___x_1192_ = lean_apply_1(v_x_1189_, v___x_1191_);
if (lean_ptr_tag(v___x_1192_) == 0)
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1201_; 
v_a_1193_ = lean_ctor_get(v___x_1192_, 0);
v_isSharedCheck_1201_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1201_ == 0)
{
v___x_1195_ = v___x_1192_;
v_isShared_1196_ = v_isSharedCheck_1201_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1192_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1201_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1197_; lean_object* v___x_1199_; 
v___x_1197_ = lean_apply_1(v_y_1190_, v_a_1193_);
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 0, v___x_1197_);
v___x_1199_ = v___x_1195_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v___x_1197_);
v___x_1199_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
return v___x_1199_;
}
}
}
else
{
lean_object* v_a_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1212_; 
v_a_1202_ = lean_ctor_get(v___x_1192_, 0);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1204_ = v___x_1192_;
v_isShared_1205_ = v_isSharedCheck_1212_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_a_1202_);
lean_dec(v___x_1192_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1212_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v___x_1206_; uint8_t v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1206_ = lean_unsigned_to_nat(0u);
v___x_1207_ = 0;
v___x_1208_ = lean_task_map(v_y_1190_, v_a_1202_, v___x_1206_, v___x_1207_);
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 0, v___x_1208_);
v___x_1210_ = v___x_1204_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1208_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__2(lean_object* v___f_1213_, lean_object* v_x_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_apply_1(v___f_1213_, v_x_1214_);
if (lean_ptr_tag(v___x_1215_) == 0)
{
lean_object* v_a_1216_; lean_object* v___x_1217_; 
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1216_);
lean_dec_ref_known(v___x_1215_, 1);
v___x_1217_ = lean_task_pure(v_a_1216_);
return v___x_1217_;
}
else
{
lean_object* v_a_1218_; 
v_a_1218_ = lean_ctor_get(v___x_1215_, 0);
lean_inc_ref(v_a_1218_);
lean_dec_ref_known(v___x_1215_, 1);
return v_a_1218_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__3(lean_object* v_00_u03b1_1219_, lean_object* v_00_u03b2_1220_, lean_object* v_f_1221_, lean_object* v_x_1222_){
_start:
{
lean_object* v___f_1223_; 
lean_inc_ref(v_x_1222_);
v___f_1223_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__1), 2, 1);
lean_closure_set(v___f_1223_, 0, v_x_1222_);
if (lean_ptr_tag(v_f_1221_) == 0)
{
lean_object* v_a_1224_; lean_object* v___x_1225_; 
lean_dec_ref(v___f_1223_);
v_a_1224_ = lean_ctor_get(v_f_1221_, 0);
lean_inc(v_a_1224_);
lean_dec_ref_known(v_f_1221_, 1);
v___x_1225_ = l_Std_Async_MaybeTask_instMonad___lam__1(v_x_1222_, v_a_1224_);
return v___x_1225_;
}
else
{
lean_object* v_a_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1237_; 
lean_dec_ref(v_x_1222_);
v_a_1226_ = lean_ctor_get(v_f_1221_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_f_1221_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1228_ = v_f_1221_;
v_isShared_1229_ = v_isSharedCheck_1237_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_a_1226_);
lean_dec(v_f_1221_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1237_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___f_1230_; lean_object* v___x_1231_; uint8_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1235_; 
v___f_1230_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__2), 2, 1);
lean_closure_set(v___f_1230_, 0, v___f_1223_);
v___x_1231_ = lean_unsigned_to_nat(0u);
v___x_1232_ = 0;
v___x_1233_ = lean_task_bind(v_a_1226_, v___f_1230_, v___x_1231_, v___x_1232_);
if (v_isShared_1229_ == 0)
{
lean_ctor_set(v___x_1228_, 0, v___x_1233_);
v___x_1235_ = v___x_1228_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1233_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__5(lean_object* v_00_u03b1_1238_, lean_object* v_00_u03b2_1239_, lean_object* v_t_1240_, lean_object* v_f_1241_){
_start:
{
if (lean_ptr_tag(v_t_1240_) == 0)
{
lean_object* v_a_1242_; lean_object* v___x_1243_; 
v_a_1242_ = lean_ctor_get(v_t_1240_, 0);
lean_inc(v_a_1242_);
lean_dec_ref_known(v_t_1240_, 1);
v___x_1243_ = lean_apply_1(v_f_1241_, v_a_1242_);
return v___x_1243_;
}
else
{
lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1255_; 
v_a_1244_ = lean_ctor_get(v_t_1240_, 0);
v_isSharedCheck_1255_ = !lean_is_exclusive(v_t_1240_);
if (v_isSharedCheck_1255_ == 0)
{
v___x_1246_ = v_t_1240_;
v_isShared_1247_ = v_isSharedCheck_1255_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_dec(v_t_1240_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1255_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___f_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1253_; 
v___f_1248_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_bind___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1248_, 0, v_f_1241_);
v___x_1249_ = lean_unsigned_to_nat(0u);
v___x_1250_ = 0;
v___x_1251_ = lean_task_bind(v_a_1244_, v___f_1248_, v___x_1249_, v___x_1250_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 0, v___x_1251_);
v___x_1253_ = v___x_1246_;
goto v_reusejp_1252_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v___x_1251_);
v___x_1253_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1252_;
}
v_reusejp_1252_:
{
return v___x_1253_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__4(lean_object* v_a_1256_, lean_object* v_x_1257_){
_start:
{
lean_object* v___x_1258_; 
v___x_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1258_, 0, v_a_1256_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__4___boxed(lean_object* v_a_1259_, lean_object* v_x_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Std_Async_MaybeTask_instMonad___lam__4(v_a_1259_, v_x_1260_);
lean_dec(v_x_1260_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__6(lean_object* v_y_1262_, lean_object* v___f_1263_, lean_object* v_a_1264_){
_start:
{
lean_object* v___f_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___f_1265_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__4___boxed), 2, 1);
lean_closure_set(v___f_1265_, 0, v_a_1264_);
v___x_1266_ = lean_box(0);
v___x_1267_ = lean_apply_1(v_y_1262_, v___x_1266_);
v___x_1268_ = lean_apply_4(v___f_1263_, lean_box(0), lean_box(0), v___x_1267_, v___f_1265_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__7(lean_object* v___f_1269_, lean_object* v_00_u03b1_1270_, lean_object* v_00_u03b2_1271_, lean_object* v_x_1272_, lean_object* v_y_1273_){
_start:
{
lean_object* v___f_1274_; lean_object* v___x_1275_; 
lean_inc_ref(v___f_1269_);
v___f_1274_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__6), 3, 2);
lean_closure_set(v___f_1274_, 0, v_y_1273_);
lean_closure_set(v___f_1274_, 1, v___f_1269_);
v___x_1275_ = lean_apply_4(v___f_1269_, lean_box(0), lean_box(0), v_x_1272_, v___f_1274_);
return v___x_1275_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__8(lean_object* v_y_1276_, lean_object* v_x_1277_){
_start:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; 
v___x_1278_ = lean_box(0);
v___x_1279_ = lean_apply_1(v_y_1276_, v___x_1278_);
return v___x_1279_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__8___boxed(lean_object* v_y_1280_, lean_object* v_x_1281_){
_start:
{
lean_object* v_res_1282_; 
v_res_1282_ = l_Std_Async_MaybeTask_instMonad___lam__8(v_y_1280_, v_x_1281_);
lean_dec(v_x_1281_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__9(lean_object* v___f_1283_, lean_object* v_x_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_apply_1(v___f_1283_, v_x_1284_);
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; lean_object* v___x_1287_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_a_1286_);
lean_dec_ref_known(v___x_1285_, 1);
v___x_1287_ = lean_task_pure(v_a_1286_);
return v___x_1287_;
}
else
{
lean_object* v_a_1288_; 
v_a_1288_ = lean_ctor_get(v___x_1285_, 0);
lean_inc_ref(v_a_1288_);
lean_dec_ref_known(v___x_1285_, 1);
return v_a_1288_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_MaybeTask_instMonad___lam__10(lean_object* v_00_u03b1_1289_, lean_object* v_00_u03b2_1290_, lean_object* v_x_1291_, lean_object* v_y_1292_){
_start:
{
lean_object* v___f_1293_; 
lean_inc_ref(v_y_1292_);
v___f_1293_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__8___boxed), 2, 1);
lean_closure_set(v___f_1293_, 0, v_y_1292_);
if (lean_ptr_tag(v_x_1291_) == 0)
{
lean_object* v_a_1294_; lean_object* v___x_1295_; 
lean_dec_ref(v___f_1293_);
v_a_1294_ = lean_ctor_get(v_x_1291_, 0);
lean_inc(v_a_1294_);
lean_dec_ref_known(v_x_1291_, 1);
v___x_1295_ = l_Std_Async_MaybeTask_instMonad___lam__8(v_y_1292_, v_a_1294_);
lean_dec(v_a_1294_);
return v___x_1295_;
}
else
{
lean_object* v_a_1296_; lean_object* v___x_1298_; uint8_t v_isShared_1299_; uint8_t v_isSharedCheck_1307_; 
lean_dec_ref(v_y_1292_);
v_a_1296_ = lean_ctor_get(v_x_1291_, 0);
v_isSharedCheck_1307_ = !lean_is_exclusive(v_x_1291_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1298_ = v_x_1291_;
v_isShared_1299_ = v_isSharedCheck_1307_;
goto v_resetjp_1297_;
}
else
{
lean_inc(v_a_1296_);
lean_dec(v_x_1291_);
v___x_1298_ = lean_box(0);
v_isShared_1299_ = v_isSharedCheck_1307_;
goto v_resetjp_1297_;
}
v_resetjp_1297_:
{
lean_object* v___f_1300_; lean_object* v___x_1301_; uint8_t v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1305_; 
v___f_1300_ = lean_alloc_closure((void*)(l_Std_Async_MaybeTask_instMonad___lam__9), 2, 1);
lean_closure_set(v___f_1300_, 0, v___f_1293_);
v___x_1301_ = lean_unsigned_to_nat(0u);
v___x_1302_ = 0;
v___x_1303_ = lean_task_bind(v_a_1296_, v___f_1300_, v___x_1301_, v___x_1302_);
if (v_isShared_1299_ == 0)
{
lean_ctor_set(v___x_1298_, 0, v___x_1303_);
v___x_1305_ = v___x_1298_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___redArg(lean_object* v_x_1324_){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = lean_apply_1(v_x_1324_, lean_box(0));
return v___x_1326_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___redArg___boxed(lean_object* v_x_1327_, lean_object* v_a_1328_){
_start:
{
lean_object* v_res_1329_; 
v_res_1329_ = l_Std_Async_BaseAsync_mk___redArg(v_x_1327_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk(lean_object* v_00_u03b1_1330_, lean_object* v_x_1331_){
_start:
{
lean_object* v___x_1333_; 
v___x_1333_ = lean_apply_1(v_x_1331_, lean_box(0));
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_mk___boxed(lean_object* v_00_u03b1_1334_, lean_object* v_x_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Std_Async_BaseAsync_mk(v_00_u03b1_1334_, v_x_1335_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___redArg(lean_object* v_x_1338_){
_start:
{
lean_object* v___x_1340_; 
v___x_1340_ = lean_apply_1(v_x_1338_, lean_box(0));
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___redArg___boxed(lean_object* v_x_1341_, lean_object* v_a_1342_){
_start:
{
lean_object* v_res_1343_; 
v_res_1343_ = l_Std_Async_BaseAsync_toRawBaseIO___redArg(v_x_1341_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO(lean_object* v_00_u03b1_1344_, lean_object* v_x_1345_){
_start:
{
lean_object* v___x_1347_; 
v___x_1347_ = lean_apply_1(v_x_1345_, lean_box(0));
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toRawBaseIO___boxed(lean_object* v_00_u03b1_1348_, lean_object* v_x_1349_, lean_object* v_a_1350_){
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l_Std_Async_BaseAsync_toRawBaseIO(v_00_u03b1_1348_, v_x_1349_);
return v_res_1351_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___redArg(lean_object* v_x_1352_){
_start:
{
lean_object* v___x_1354_; 
v___x_1354_ = lean_apply_1(v_x_1352_, lean_box(0));
if (lean_ptr_tag(v___x_1354_) == 0)
{
lean_object* v_a_1355_; lean_object* v___x_1356_; 
v_a_1355_ = lean_ctor_get(v___x_1354_, 0);
lean_inc(v_a_1355_);
lean_dec_ref_known(v___x_1354_, 1);
v___x_1356_ = lean_task_pure(v_a_1355_);
return v___x_1356_;
}
else
{
lean_object* v_a_1357_; 
v_a_1357_ = lean_ctor_get(v___x_1354_, 0);
lean_inc_ref(v_a_1357_);
lean_dec_ref_known(v___x_1354_, 1);
return v_a_1357_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___redArg___boxed(lean_object* v_x_1358_, lean_object* v_a_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_Std_Async_BaseAsync_toBaseIO___redArg(v_x_1358_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO(lean_object* v_00_u03b1_1361_, lean_object* v_x_1362_){
_start:
{
lean_object* v___x_1364_; 
v___x_1364_ = lean_apply_1(v_x_1362_, lean_box(0));
if (lean_ptr_tag(v___x_1364_) == 0)
{
lean_object* v_a_1365_; lean_object* v___x_1366_; 
v_a_1365_ = lean_ctor_get(v___x_1364_, 0);
lean_inc(v_a_1365_);
lean_dec_ref_known(v___x_1364_, 1);
v___x_1366_ = lean_task_pure(v_a_1365_);
return v___x_1366_;
}
else
{
lean_object* v_a_1367_; 
v_a_1367_ = lean_ctor_get(v___x_1364_, 0);
lean_inc_ref(v_a_1367_);
lean_dec_ref_known(v___x_1364_, 1);
return v_a_1367_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_toBaseIO___boxed(lean_object* v_00_u03b1_1368_, lean_object* v_x_1369_, lean_object* v_a_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l_Std_Async_BaseAsync_toBaseIO(v_00_u03b1_1368_, v_x_1369_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___redArg(lean_object* v_x_1372_){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1374_, 0, v_x_1372_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___redArg___boxed(lean_object* v_x_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Std_Async_BaseAsync_ofTask___redArg(v_x_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask(lean_object* v_00_u03b1_1378_, lean_object* v_x_1379_){
_start:
{
lean_object* v___x_1381_; 
v___x_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1381_, 0, v_x_1379_);
return v___x_1381_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofTask___boxed(lean_object* v_00_u03b1_1382_, lean_object* v_x_1383_, lean_object* v_a_1384_){
_start:
{
lean_object* v_res_1385_; 
v_res_1385_ = l_Std_Async_BaseAsync_ofTask(v_00_u03b1_1382_, v_x_1383_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___redArg(lean_object* v_a_1386_){
_start:
{
lean_object* v___x_1388_; 
v___x_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1388_, 0, v_a_1386_);
return v___x_1388_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___redArg___boxed(lean_object* v_a_1389_, lean_object* v_a_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_Std_Async_BaseAsync_pure___redArg(v_a_1389_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure(lean_object* v_00_u03b1_1392_, lean_object* v_a_1393_){
_start:
{
lean_object* v___x_1395_; 
v___x_1395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1395_, 0, v_a_1393_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_pure___boxed(lean_object* v_00_u03b1_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l_Std_Async_BaseAsync_pure(v_00_u03b1_1396_, v_a_1397_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___redArg(lean_object* v_f_1400_, lean_object* v_self_1401_, lean_object* v_prio_1402_, uint8_t v_sync_1403_){
_start:
{
lean_object* v___x_1405_; 
v___x_1405_ = lean_apply_1(v_self_1401_, lean_box(0));
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1414_; 
lean_dec(v_prio_1402_);
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1408_ = v___x_1405_;
v_isShared_1409_ = v_isSharedCheck_1414_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1405_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1414_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1410_; lean_object* v___x_1412_; 
v___x_1410_ = lean_apply_1(v_f_1400_, v_a_1406_);
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 0, v___x_1410_);
v___x_1412_ = v___x_1408_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1410_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
else
{
lean_object* v_a_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1423_; 
v_a_1415_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1423_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1423_ == 0)
{
v___x_1417_ = v___x_1405_;
v_isShared_1418_ = v_isSharedCheck_1423_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_a_1415_);
lean_dec(v___x_1405_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1423_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1419_; lean_object* v___x_1421_; 
v___x_1419_ = lean_task_map(v_f_1400_, v_a_1415_, v_prio_1402_, v_sync_1403_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 0, v___x_1419_);
v___x_1421_ = v___x_1417_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v___x_1419_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___redArg___boxed(lean_object* v_f_1424_, lean_object* v_self_1425_, lean_object* v_prio_1426_, lean_object* v_sync_1427_, lean_object* v_a_1428_){
_start:
{
uint8_t v_sync_boxed_1429_; lean_object* v_res_1430_; 
v_sync_boxed_1429_ = lean_unbox(v_sync_1427_);
v_res_1430_ = l_Std_Async_BaseAsync_map___redArg(v_f_1424_, v_self_1425_, v_prio_1426_, v_sync_boxed_1429_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map(lean_object* v_00_u03b1_1431_, lean_object* v_00_u03b2_1432_, lean_object* v_f_1433_, lean_object* v_self_1434_, lean_object* v_prio_1435_, uint8_t v_sync_1436_){
_start:
{
lean_object* v___x_1438_; 
v___x_1438_ = lean_apply_1(v_self_1434_, lean_box(0));
if (lean_ptr_tag(v___x_1438_) == 0)
{
lean_object* v_a_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1447_; 
lean_dec(v_prio_1435_);
v_a_1439_ = lean_ctor_get(v___x_1438_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___x_1438_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1441_ = v___x_1438_;
v_isShared_1442_ = v_isSharedCheck_1447_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_a_1439_);
lean_dec(v___x_1438_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1447_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v___x_1443_; lean_object* v___x_1445_; 
v___x_1443_ = lean_apply_1(v_f_1433_, v_a_1439_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v___x_1443_);
v___x_1445_ = v___x_1441_;
goto v_reusejp_1444_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___x_1443_);
v___x_1445_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1444_;
}
v_reusejp_1444_:
{
return v___x_1445_;
}
}
}
else
{
lean_object* v_a_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1456_; 
v_a_1448_ = lean_ctor_get(v___x_1438_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1438_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1450_ = v___x_1438_;
v_isShared_1451_ = v_isSharedCheck_1456_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_a_1448_);
lean_dec(v___x_1438_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1456_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1452_; lean_object* v___x_1454_; 
v___x_1452_ = lean_task_map(v_f_1433_, v_a_1448_, v_prio_1435_, v_sync_1436_);
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 0, v___x_1452_);
v___x_1454_ = v___x_1450_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_map___boxed(lean_object* v_00_u03b1_1457_, lean_object* v_00_u03b2_1458_, lean_object* v_f_1459_, lean_object* v_self_1460_, lean_object* v_prio_1461_, lean_object* v_sync_1462_, lean_object* v_a_1463_){
_start:
{
uint8_t v_sync_boxed_1464_; lean_object* v_res_1465_; 
v_sync_boxed_1464_ = lean_unbox(v_sync_1462_);
v_res_1465_ = l_Std_Async_BaseAsync_map(v_00_u03b1_1457_, v_00_u03b2_1458_, v_f_1459_, v_self_1460_, v_prio_1461_, v_sync_boxed_1464_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0(lean_object* v_f_1466_, lean_object* v_a_1467_){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_apply_2(v_f_1466_, v_a_1467_, lean_box(0));
if (lean_ptr_tag(v___x_1469_) == 0)
{
lean_object* v_a_1470_; lean_object* v___x_1471_; 
v_a_1470_ = lean_ctor_get(v___x_1469_, 0);
lean_inc(v_a_1470_);
lean_dec_ref_known(v___x_1469_, 1);
v___x_1471_ = lean_task_pure(v_a_1470_);
return v___x_1471_;
}
else
{
lean_object* v_a_1472_; 
v_a_1472_ = lean_ctor_get(v___x_1469_, 0);
lean_inc_ref(v_a_1472_);
lean_dec_ref_known(v___x_1469_, 1);
return v_a_1472_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0___boxed(lean_object* v_f_1473_, lean_object* v_a_1474_, lean_object* v___y_1475_){
_start:
{
lean_object* v_res_1476_; 
v_res_1476_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0(v_f_1473_, v_a_1474_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(lean_object* v_prio_1477_, uint8_t v_sync_1478_, lean_object* v_t_1479_, lean_object* v_f_1480_){
_start:
{
if (lean_ptr_tag(v_t_1479_) == 0)
{
lean_object* v_a_1482_; lean_object* v___x_1483_; 
lean_dec(v_prio_1477_);
v_a_1482_ = lean_ctor_get(v_t_1479_, 0);
lean_inc(v_a_1482_);
lean_dec_ref_known(v_t_1479_, 1);
v___x_1483_ = lean_apply_2(v_f_1480_, v_a_1482_, lean_box(0));
return v___x_1483_;
}
else
{
lean_object* v_a_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1493_; 
v_a_1484_ = lean_ctor_get(v_t_1479_, 0);
v_isSharedCheck_1493_ = !lean_is_exclusive(v_t_1479_);
if (v_isSharedCheck_1493_ == 0)
{
v___x_1486_ = v_t_1479_;
v_isShared_1487_ = v_isSharedCheck_1493_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_a_1484_);
lean_dec(v_t_1479_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1493_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v___f_1488_; lean_object* v___x_1489_; lean_object* v___x_1491_; 
v___f_1488_ = lean_alloc_closure((void*)(l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1488_, 0, v_f_1480_);
v___x_1489_ = lean_io_bind_task(v_a_1484_, v___f_1488_, v_prio_1477_, v_sync_1478_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v___x_1489_);
v___x_1491_ = v___x_1486_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v___x_1489_);
v___x_1491_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
return v___x_1491_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg___boxed(lean_object* v_prio_1494_, lean_object* v_sync_1495_, lean_object* v_t_1496_, lean_object* v_f_1497_, lean_object* v_a_1498_){
_start:
{
uint8_t v_sync_boxed_1499_; lean_object* v_res_1500_; 
v_sync_boxed_1499_ = lean_unbox(v_sync_1495_);
v_res_1500_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1494_, v_sync_boxed_1499_, v_t_1496_, v_f_1497_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(lean_object* v_00_u03b1_1501_, lean_object* v_00_u03b2_1502_, lean_object* v_prio_1503_, uint8_t v_sync_1504_, lean_object* v_t_1505_, lean_object* v_f_1506_){
_start:
{
lean_object* v___x_1508_; 
v___x_1508_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1503_, v_sync_1504_, v_t_1505_, v_f_1506_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___boxed(lean_object* v_00_u03b1_1509_, lean_object* v_00_u03b2_1510_, lean_object* v_prio_1511_, lean_object* v_sync_1512_, lean_object* v_t_1513_, lean_object* v_f_1514_, lean_object* v_a_1515_){
_start:
{
uint8_t v_sync_boxed_1516_; lean_object* v_res_1517_; 
v_sync_boxed_1516_ = lean_unbox(v_sync_1512_);
v_res_1517_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask(v_00_u03b1_1509_, v_00_u03b2_1510_, v_prio_1511_, v_sync_boxed_1516_, v_t_1513_, v_f_1514_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___redArg(lean_object* v_self_1518_, lean_object* v_f_1519_, lean_object* v_prio_1520_, uint8_t v_sync_1521_){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = lean_apply_1(v_self_1518_, lean_box(0));
v___x_1524_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1520_, v_sync_1521_, v___x_1523_, v_f_1519_);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___redArg___boxed(lean_object* v_self_1525_, lean_object* v_f_1526_, lean_object* v_prio_1527_, lean_object* v_sync_1528_, lean_object* v_a_1529_){
_start:
{
uint8_t v_sync_boxed_1530_; lean_object* v_res_1531_; 
v_sync_boxed_1530_ = lean_unbox(v_sync_1528_);
v_res_1531_ = l_Std_Async_BaseAsync_bind___redArg(v_self_1525_, v_f_1526_, v_prio_1527_, v_sync_boxed_1530_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind(lean_object* v_00_u03b1_1532_, lean_object* v_00_u03b2_1533_, lean_object* v_self_1534_, lean_object* v_f_1535_, lean_object* v_prio_1536_, uint8_t v_sync_1537_){
_start:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1539_ = lean_apply_1(v_self_1534_, lean_box(0));
v___x_1540_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_1536_, v_sync_1537_, v___x_1539_, v_f_1535_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_bind___boxed(lean_object* v_00_u03b1_1541_, lean_object* v_00_u03b2_1542_, lean_object* v_self_1543_, lean_object* v_f_1544_, lean_object* v_prio_1545_, lean_object* v_sync_1546_, lean_object* v_a_1547_){
_start:
{
uint8_t v_sync_boxed_1548_; lean_object* v_res_1549_; 
v_sync_boxed_1548_ = lean_unbox(v_sync_1546_);
v_res_1549_ = l_Std_Async_BaseAsync_bind(v_00_u03b1_1541_, v_00_u03b2_1542_, v_self_1543_, v_f_1544_, v_prio_1545_, v_sync_boxed_1548_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___redArg(lean_object* v_x_1550_){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = lean_apply_1(v_x_1550_, lean_box(0));
v___x_1553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___redArg___boxed(lean_object* v_x_1554_, lean_object* v_a_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l_Std_Async_BaseAsync_lift___redArg(v_x_1554_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift(lean_object* v_00_u03b1_1557_, lean_object* v_x_1558_){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = lean_apply_1(v_x_1558_, lean_box(0));
v___x_1561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1560_);
return v___x_1561_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_lift___boxed(lean_object* v_00_u03b1_1562_, lean_object* v_x_1563_, lean_object* v_a_1564_){
_start:
{
lean_object* v_res_1565_; 
v_res_1565_ = l_Std_Async_BaseAsync_lift(v_00_u03b1_1562_, v_x_1563_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___redArg(lean_object* v_self_1566_){
_start:
{
lean_object* v_val_1569_; lean_object* v___x_1571_; 
v___x_1571_ = lean_apply_1(v_self_1566_, lean_box(0));
if (lean_ptr_tag(v___x_1571_) == 0)
{
lean_object* v_a_1572_; lean_object* v___x_1573_; 
v_a_1572_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_a_1572_);
lean_dec_ref_known(v___x_1571_, 1);
v___x_1573_ = lean_task_pure(v_a_1572_);
v_val_1569_ = v___x_1573_;
goto v___jp_1568_;
}
else
{
lean_object* v_a_1574_; 
v_a_1574_ = lean_ctor_get(v___x_1571_, 0);
lean_inc_ref(v_a_1574_);
lean_dec_ref_known(v___x_1571_, 1);
v_val_1569_ = v_a_1574_;
goto v___jp_1568_;
}
v___jp_1568_:
{
lean_object* v___x_1570_; 
v___x_1570_ = lean_task_get_own(v_val_1569_);
return v___x_1570_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___redArg___boxed(lean_object* v_self_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v_res_1577_; 
v_res_1577_ = l_Std_Async_BaseAsync_wait___redArg(v_self_1575_);
return v_res_1577_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait(lean_object* v_00_u03b1_1578_, lean_object* v_self_1579_){
_start:
{
lean_object* v_val_1582_; lean_object* v___x_1584_; 
v___x_1584_ = lean_apply_1(v_self_1579_, lean_box(0));
if (lean_ptr_tag(v___x_1584_) == 0)
{
lean_object* v_a_1585_; lean_object* v___x_1586_; 
v_a_1585_ = lean_ctor_get(v___x_1584_, 0);
lean_inc(v_a_1585_);
lean_dec_ref_known(v___x_1584_, 1);
v___x_1586_ = lean_task_pure(v_a_1585_);
v_val_1582_ = v___x_1586_;
goto v___jp_1581_;
}
else
{
lean_object* v_a_1587_; 
v_a_1587_ = lean_ctor_get(v___x_1584_, 0);
lean_inc_ref(v_a_1587_);
lean_dec_ref_known(v___x_1584_, 1);
v_val_1582_ = v_a_1587_;
goto v___jp_1581_;
}
v___jp_1581_:
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_task_get_own(v_val_1582_);
return v___x_1583_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_wait___boxed(lean_object* v_00_u03b1_1588_, lean_object* v_self_1589_, lean_object* v_a_1590_){
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l_Std_Async_BaseAsync_wait(v_00_u03b1_1588_, v_self_1589_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___redArg(lean_object* v_x_1592_, lean_object* v_prio_1593_){
_start:
{
lean_object* v___f_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; uint8_t v___x_1599_; lean_object* v___x_1600_; 
v___f_1595_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1596_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1596_, 0, lean_box(0));
lean_closure_set(v___x_1596_, 1, v_x_1592_);
v___x_1597_ = lean_io_as_task(v___x_1596_, v_prio_1593_);
v___x_1598_ = lean_unsigned_to_nat(0u);
v___x_1599_ = 1;
v___x_1600_ = lean_task_bind(v___x_1597_, v___f_1595_, v___x_1598_, v___x_1599_);
return v___x_1600_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___redArg___boxed(lean_object* v_x_1601_, lean_object* v_prio_1602_, lean_object* v_a_1603_){
_start:
{
lean_object* v_res_1604_; 
v_res_1604_ = l_Std_Async_BaseAsync_asTask___redArg(v_x_1601_, v_prio_1602_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask(lean_object* v_00_u03b1_1605_, lean_object* v_x_1606_, lean_object* v_prio_1607_){
_start:
{
lean_object* v___f_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; uint8_t v___x_1613_; lean_object* v___x_1614_; 
v___f_1609_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1610_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1610_, 0, lean_box(0));
lean_closure_set(v___x_1610_, 1, v_x_1606_);
v___x_1611_ = lean_io_as_task(v___x_1610_, v_prio_1607_);
v___x_1612_ = lean_unsigned_to_nat(0u);
v___x_1613_ = 1;
v___x_1614_ = lean_task_bind(v___x_1611_, v___f_1609_, v___x_1612_, v___x_1613_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_asTask___boxed(lean_object* v_00_u03b1_1615_, lean_object* v_x_1616_, lean_object* v_prio_1617_, lean_object* v_a_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l_Std_Async_BaseAsync_asTask(v_00_u03b1_1615_, v_x_1616_, v_prio_1617_);
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___redArg(lean_object* v_t_1620_){
_start:
{
lean_object* v___x_1622_; 
v___x_1622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1622_, 0, v_t_1620_);
return v___x_1622_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___redArg___boxed(lean_object* v_t_1623_, lean_object* v_a_1624_){
_start:
{
lean_object* v_res_1625_; 
v_res_1625_ = l_Std_Async_BaseAsync_await___redArg(v_t_1623_);
return v_res_1625_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await(lean_object* v_00_u03b1_1626_, lean_object* v_t_1627_){
_start:
{
lean_object* v___x_1629_; 
v___x_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1629_, 0, v_t_1627_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_await___boxed(lean_object* v_00_u03b1_1630_, lean_object* v_t_1631_, lean_object* v_a_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Std_Async_BaseAsync_await(v_00_u03b1_1630_, v_t_1631_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___redArg(lean_object* v_self_1634_, lean_object* v_prio_1635_){
_start:
{
lean_object* v___f_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v___f_1637_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1638_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1638_, 0, lean_box(0));
lean_closure_set(v___x_1638_, 1, v_self_1634_);
v___x_1639_ = lean_io_as_task(v___x_1638_, v_prio_1635_);
v___x_1640_ = lean_unsigned_to_nat(0u);
v___x_1641_ = 1;
v___x_1642_ = lean_task_bind(v___x_1639_, v___f_1637_, v___x_1640_, v___x_1641_);
v___x_1643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1642_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___redArg___boxed(lean_object* v_self_1644_, lean_object* v_prio_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v_res_1647_; 
v_res_1647_ = l_Std_Async_BaseAsync_async___redArg(v_self_1644_, v_prio_1645_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async(lean_object* v_00_u03b1_1648_, lean_object* v_self_1649_, lean_object* v_prio_1650_){
_start:
{
lean_object* v___f_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; uint8_t v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v___f_1652_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___x_1653_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1653_, 0, lean_box(0));
lean_closure_set(v___x_1653_, 1, v_self_1649_);
v___x_1654_ = lean_io_as_task(v___x_1653_, v_prio_1650_);
v___x_1655_ = lean_unsigned_to_nat(0u);
v___x_1656_ = 1;
v___x_1657_ = lean_task_bind(v___x_1654_, v___f_1652_, v___x_1655_, v___x_1656_);
v___x_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_async___boxed(lean_object* v_00_u03b1_1659_, lean_object* v_self_1660_, lean_object* v_prio_1661_, lean_object* v_a_1662_){
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_Std_Async_BaseAsync_async(v_00_u03b1_1659_, v_self_1660_, v_prio_1661_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__0(lean_object* v_00_u03b1_1664_, lean_object* v_00_u03b2_1665_, lean_object* v_f_1666_, lean_object* v_self_1667_){
_start:
{
lean_object* v___x_1669_; uint8_t v___x_1670_; lean_object* v___x_1671_; 
v___x_1669_ = lean_unsigned_to_nat(0u);
v___x_1670_ = 0;
v___x_1671_ = lean_apply_1(v_self_1667_, lean_box(0));
if (lean_ptr_tag(v___x_1671_) == 0)
{
lean_object* v_a_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1680_; 
v_a_1672_ = lean_ctor_get(v___x_1671_, 0);
v_isSharedCheck_1680_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1680_ == 0)
{
v___x_1674_ = v___x_1671_;
v_isShared_1675_ = v_isSharedCheck_1680_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_a_1672_);
lean_dec(v___x_1671_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1680_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
lean_object* v___x_1676_; lean_object* v___x_1678_; 
v___x_1676_ = lean_apply_1(v_f_1666_, v_a_1672_);
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 0, v___x_1676_);
v___x_1678_ = v___x_1674_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v___x_1676_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
else
{
lean_object* v_a_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1689_; 
v_a_1681_ = lean_ctor_get(v___x_1671_, 0);
v_isSharedCheck_1689_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1683_ = v___x_1671_;
v_isShared_1684_ = v_isSharedCheck_1689_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_a_1681_);
lean_dec(v___x_1671_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1689_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___x_1685_; lean_object* v___x_1687_; 
v___x_1685_ = lean_task_map(v_f_1666_, v_a_1681_, v___x_1669_, v___x_1670_);
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 0, v___x_1685_);
v___x_1687_ = v___x_1683_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v___x_1685_);
v___x_1687_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
return v___x_1687_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__0___boxed(lean_object* v_00_u03b1_1690_, lean_object* v_00_u03b2_1691_, lean_object* v_f_1692_, lean_object* v_self_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Std_Async_BaseAsync_instFunctor___lam__0(v_00_u03b1_1690_, v_00_u03b2_1691_, v_f_1692_, v_self_1693_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__1(lean_object* v___f_1696_, lean_object* v_00_u03b1_1697_, lean_object* v_00_u03b2_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1702_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_1702_, 0, lean_box(0));
lean_closure_set(v___x_1702_, 1, lean_box(0));
lean_closure_set(v___x_1702_, 2, v___y_1699_);
v___x_1703_ = lean_apply_5(v___f_1696_, lean_box(0), lean_box(0), v___x_1702_, v___y_1700_, lean_box(0));
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instFunctor___lam__1___boxed(lean_object* v___f_1704_, lean_object* v_00_u03b1_1705_, lean_object* v_00_u03b2_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_){
_start:
{
lean_object* v_res_1710_; 
v_res_1710_ = l_Std_Async_BaseAsync_instFunctor___lam__1(v___f_1704_, v_00_u03b1_1705_, v_00_u03b2_1706_, v___y_1707_, v___y_1708_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__0(lean_object* v_x_1718_, lean_object* v_y_1719_){
_start:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; uint8_t v___x_1723_; lean_object* v___x_1724_; 
v___x_1721_ = lean_box(0);
v___x_1722_ = lean_unsigned_to_nat(0u);
v___x_1723_ = 0;
v___x_1724_ = lean_apply_2(v_x_1718_, v___x_1721_, lean_box(0));
if (lean_ptr_tag(v___x_1724_) == 0)
{
lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1733_; 
v_a_1725_ = lean_ctor_get(v___x_1724_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v___x_1724_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1727_ = v___x_1724_;
v_isShared_1728_ = v_isSharedCheck_1733_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_dec(v___x_1724_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1733_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1729_; lean_object* v___x_1731_; 
v___x_1729_ = lean_apply_1(v_y_1719_, v_a_1725_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 0, v___x_1729_);
v___x_1731_ = v___x_1727_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
else
{
lean_object* v_a_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1742_; 
v_a_1734_ = lean_ctor_get(v___x_1724_, 0);
v_isSharedCheck_1742_ = !lean_is_exclusive(v___x_1724_);
if (v_isSharedCheck_1742_ == 0)
{
v___x_1736_ = v___x_1724_;
v_isShared_1737_ = v_isSharedCheck_1742_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_a_1734_);
lean_dec(v___x_1724_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1742_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1738_; lean_object* v___x_1740_; 
v___x_1738_ = lean_task_map(v_y_1719_, v_a_1734_, v___x_1722_, v___x_1723_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 0, v___x_1738_);
v___x_1740_ = v___x_1736_;
goto v_reusejp_1739_;
}
else
{
lean_object* v_reuseFailAlloc_1741_; 
v_reuseFailAlloc_1741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1741_, 0, v___x_1738_);
v___x_1740_ = v_reuseFailAlloc_1741_;
goto v_reusejp_1739_;
}
v_reusejp_1739_:
{
return v___x_1740_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__0___boxed(lean_object* v_x_1743_, lean_object* v_y_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v_res_1746_; 
v_res_1746_ = l_Std_Async_BaseAsync_instMonad___lam__0(v_x_1743_, v_y_1744_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__1(lean_object* v_00_u03b1_1747_, lean_object* v_00_u03b2_1748_, lean_object* v_f_1749_, lean_object* v_x_1750_){
_start:
{
lean_object* v___f_1752_; lean_object* v___x_1753_; uint8_t v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___f_1752_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1752_, 0, v_x_1750_);
v___x_1753_ = lean_unsigned_to_nat(0u);
v___x_1754_ = 0;
v___x_1755_ = lean_apply_1(v_f_1749_, lean_box(0));
v___x_1756_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1753_, v___x_1754_, v___x_1755_, v___f_1752_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__1___boxed(lean_object* v_00_u03b1_1757_, lean_object* v_00_u03b2_1758_, lean_object* v_f_1759_, lean_object* v_x_1760_, lean_object* v___y_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l_Std_Async_BaseAsync_instMonad___lam__1(v_00_u03b1_1757_, v_00_u03b2_1758_, v_f_1759_, v_x_1760_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__2(lean_object* v_00_u03b1_1763_, lean_object* v_00_u03b2_1764_, lean_object* v_self_1765_, lean_object* v_f_1766_){
_start:
{
lean_object* v___x_1768_; uint8_t v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1768_ = lean_unsigned_to_nat(0u);
v___x_1769_ = 0;
v___x_1770_ = lean_apply_1(v_self_1765_, lean_box(0));
v___x_1771_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1768_, v___x_1769_, v___x_1770_, v_f_1766_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__2___boxed(lean_object* v_00_u03b1_1772_, lean_object* v_00_u03b2_1773_, lean_object* v_self_1774_, lean_object* v_f_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l_Std_Async_BaseAsync_instMonad___lam__2(v_00_u03b1_1772_, v_00_u03b2_1773_, v_self_1774_, v_f_1775_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__3(lean_object* v_a_1778_, lean_object* v_x_1779_){
_start:
{
lean_object* v___x_1781_; 
v___x_1781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1781_, 0, v_a_1778_);
return v___x_1781_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__3___boxed(lean_object* v_a_1782_, lean_object* v_x_1783_, lean_object* v___y_1784_){
_start:
{
lean_object* v_res_1785_; 
v_res_1785_ = l_Std_Async_BaseAsync_instMonad___lam__3(v_a_1782_, v_x_1783_);
lean_dec(v_x_1783_);
return v_res_1785_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__4(lean_object* v_y_1786_, lean_object* v___f_1787_, lean_object* v_a_1788_){
_start:
{
lean_object* v___f_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___f_1790_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1790_, 0, v_a_1788_);
v___x_1791_ = lean_box(0);
v___x_1792_ = lean_apply_1(v_y_1786_, v___x_1791_);
v___x_1793_ = lean_apply_5(v___f_1787_, lean_box(0), lean_box(0), v___x_1792_, v___f_1790_, lean_box(0));
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__4___boxed(lean_object* v_y_1794_, lean_object* v___f_1795_, lean_object* v_a_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l_Std_Async_BaseAsync_instMonad___lam__4(v_y_1794_, v___f_1795_, v_a_1796_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__5(lean_object* v___f_1799_, lean_object* v_00_u03b1_1800_, lean_object* v_00_u03b2_1801_, lean_object* v_x_1802_, lean_object* v_y_1803_){
_start:
{
lean_object* v___f_1805_; lean_object* v___x_1806_; 
lean_inc_ref(v___f_1799_);
v___f_1805_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__4___boxed), 4, 2);
lean_closure_set(v___f_1805_, 0, v_y_1803_);
lean_closure_set(v___f_1805_, 1, v___f_1799_);
v___x_1806_ = lean_apply_5(v___f_1799_, lean_box(0), lean_box(0), v_x_1802_, v___f_1805_, lean_box(0));
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__5___boxed(lean_object* v___f_1807_, lean_object* v_00_u03b1_1808_, lean_object* v_00_u03b2_1809_, lean_object* v_x_1810_, lean_object* v_y_1811_, lean_object* v___y_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l_Std_Async_BaseAsync_instMonad___lam__5(v___f_1807_, v_00_u03b1_1808_, v_00_u03b2_1809_, v_x_1810_, v_y_1811_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__6(lean_object* v_y_1814_, lean_object* v_x_1815_){
_start:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1817_ = lean_box(0);
v___x_1818_ = lean_apply_2(v_y_1814_, v___x_1817_, lean_box(0));
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__6___boxed(lean_object* v_y_1819_, lean_object* v_x_1820_, lean_object* v___y_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Std_Async_BaseAsync_instMonad___lam__6(v_y_1819_, v_x_1820_);
lean_dec(v_x_1820_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__7(lean_object* v_00_u03b1_1823_, lean_object* v_00_u03b2_1824_, lean_object* v_x_1825_, lean_object* v_y_1826_){
_start:
{
lean_object* v___f_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___f_1828_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonad___lam__6___boxed), 3, 1);
lean_closure_set(v___f_1828_, 0, v_y_1826_);
v___x_1829_ = lean_unsigned_to_nat(0u);
v___x_1830_ = 0;
v___x_1831_ = lean_apply_1(v_x_1825_, lean_box(0));
v___x_1832_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1829_, v___x_1830_, v___x_1831_, v___f_1828_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonad___lam__7___boxed(lean_object* v_00_u03b1_1833_, lean_object* v_00_u03b2_1834_, lean_object* v_x_1835_, lean_object* v_y_1836_, lean_object* v___y_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l_Std_Async_BaseAsync_instMonad___lam__7(v_00_u03b1_1833_, v_00_u03b2_1834_, v_x_1835_, v_y_1836_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1(lean_object* v___f_1859_, lean_object* v_00_u03b1_1860_, lean_object* v_t_1861_, lean_object* v_prio_1862_){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; uint8_t v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
v___x_1864_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_1864_, 0, lean_box(0));
lean_closure_set(v___x_1864_, 1, v_t_1861_);
v___x_1865_ = lean_io_as_task(v___x_1864_, v_prio_1862_);
v___x_1866_ = lean_unsigned_to_nat(0u);
v___x_1867_ = 1;
v___x_1868_ = lean_task_bind(v___x_1865_, v___f_1859_, v___x_1866_, v___x_1867_);
v___x_1869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1868_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1___boxed(lean_object* v___f_1870_, lean_object* v_00_u03b1_1871_, lean_object* v_t_1872_, lean_object* v_prio_1873_, lean_object* v___y_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l_Std_Async_BaseAsync_instMonadAsyncTask___lam__1(v___f_1870_, v_00_u03b1_1871_, v_t_1872_, v_prio_1873_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instInhabited___redArg(lean_object* v_inst_1879_){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1880_, 0, v_inst_1879_);
v___x_1881_ = lean_alloc_closure((void*)(l_instMonadBaseIO___aux__5___boxed), 3, 2);
lean_closure_set(v___x_1881_, 0, lean_box(0));
lean_closure_set(v___x_1881_, 1, v___x_1880_);
v___x_1882_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_mk___boxed), 3, 2);
lean_closure_set(v___x_1882_, 0, lean_box(0));
lean_closure_set(v___x_1882_, 1, v___x_1881_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instInhabited(lean_object* v_00_u03b1_1883_, lean_object* v_inst_1884_){
_start:
{
lean_object* v___x_1885_; 
v___x_1885_ = l_Std_Async_BaseAsync_instInhabited___redArg(v_inst_1884_);
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__0(lean_object* v_res_1886_, lean_object* v_snd_1887_){
_start:
{
lean_object* v___x_1888_; 
v___x_1888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1888_, 0, v_res_1886_);
lean_ctor_set(v___x_1888_, 1, v_snd_1887_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__1(lean_object* v_f_1889_, lean_object* v_res_1890_){
_start:
{
lean_object* v___f_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; uint8_t v___x_1895_; lean_object* v___x_1896_; 
lean_inc_n(v_res_1890_, 2);
v___f_1892_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonadFinally___lam__0), 2, 1);
lean_closure_set(v___f_1892_, 0, v_res_1890_);
v___x_1893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1893_, 0, v_res_1890_);
v___x_1894_ = lean_unsigned_to_nat(0u);
v___x_1895_ = 0;
v___x_1896_ = lean_apply_2(v_f_1889_, v___x_1893_, lean_box(0));
if (lean_ptr_tag(v___x_1896_) == 0)
{
lean_object* v_a_1897_; lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1905_; 
lean_dec_ref(v___f_1892_);
v_a_1897_ = lean_ctor_get(v___x_1896_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1896_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1899_ = v___x_1896_;
v_isShared_1900_ = v_isSharedCheck_1905_;
goto v_resetjp_1898_;
}
else
{
lean_inc(v_a_1897_);
lean_dec(v___x_1896_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1905_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v___x_1901_; lean_object* v___x_1903_; 
v___x_1901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1901_, 0, v_res_1890_);
lean_ctor_set(v___x_1901_, 1, v_a_1897_);
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 0, v___x_1901_);
v___x_1903_ = v___x_1899_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v___x_1901_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
}
else
{
lean_object* v_a_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1914_; 
lean_dec(v_res_1890_);
v_a_1906_ = lean_ctor_get(v___x_1896_, 0);
v_isSharedCheck_1914_ = !lean_is_exclusive(v___x_1896_);
if (v_isSharedCheck_1914_ == 0)
{
v___x_1908_ = v___x_1896_;
v_isShared_1909_ = v_isSharedCheck_1914_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_a_1906_);
lean_dec(v___x_1896_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1914_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1910_; lean_object* v___x_1912_; 
v___x_1910_ = lean_task_map(v___f_1892_, v_a_1906_, v___x_1894_, v___x_1895_);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 0, v___x_1910_);
v___x_1912_ = v___x_1908_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v___x_1910_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__1___boxed(lean_object* v_f_1915_, lean_object* v_res_1916_, lean_object* v___y_1917_){
_start:
{
lean_object* v_res_1918_; 
v_res_1918_ = l_Std_Async_BaseAsync_instMonadFinally___lam__1(v_f_1915_, v_res_1916_);
return v_res_1918_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__2(lean_object* v_00_u03b1_1919_, lean_object* v_00_u03b2_1920_, lean_object* v_x_1921_, lean_object* v_f_1922_){
_start:
{
lean_object* v___f_1924_; lean_object* v___x_1925_; uint8_t v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___f_1924_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_instMonadFinally___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1924_, 0, v_f_1922_);
v___x_1925_ = lean_unsigned_to_nat(0u);
v___x_1926_ = 0;
v___x_1927_ = lean_apply_1(v_x_1921_, lean_box(0));
v___x_1928_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1925_, v___x_1926_, v___x_1927_, v___f_1924_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_instMonadFinally___lam__2___boxed(lean_object* v_00_u03b1_1929_, lean_object* v_00_u03b2_1930_, lean_object* v_x_1931_, lean_object* v_f_1932_, lean_object* v___y_1933_){
_start:
{
lean_object* v_res_1934_; 
v_res_1934_ = l_Std_Async_BaseAsync_instMonadFinally___lam__2(v_00_u03b1_1929_, v_00_u03b2_1930_, v_x_1931_, v_f_1932_);
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___redArg(lean_object* v_except_1937_){
_start:
{
lean_object* v_a_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1946_; 
v_a_1939_ = lean_ctor_get(v_except_1937_, 0);
v_isSharedCheck_1946_ = !lean_is_exclusive(v_except_1937_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1941_ = v_except_1937_;
v_isShared_1942_ = v_isSharedCheck_1946_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_a_1939_);
lean_dec(v_except_1937_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1946_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v___x_1944_; 
if (v_isShared_1942_ == 0)
{
lean_ctor_set_tag(v___x_1941_, 0);
v___x_1944_ = v___x_1941_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_a_1939_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___redArg___boxed(lean_object* v_except_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v_res_1949_; 
v_res_1949_ = l_Std_Async_BaseAsync_ofExcept___redArg(v_except_1947_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept(lean_object* v_00_u03b1_1950_, lean_object* v_except_1951_){
_start:
{
lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1960_; 
v_a_1953_ = lean_ctor_get(v_except_1951_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v_except_1951_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1955_ = v_except_1951_;
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v_except_1951_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1958_; 
if (v_isShared_1956_ == 0)
{
lean_ctor_set_tag(v___x_1955_, 0);
v___x_1958_ = v___x_1955_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_a_1953_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_ofExcept___boxed(lean_object* v_00_u03b1_1961_, lean_object* v_except_1962_, lean_object* v_a_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l_Std_Async_BaseAsync_ofExcept(v_00_u03b1_1961_, v_except_1962_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__1(lean_object* v_resultX_1965_, lean_object* v_resultY_1966_){
_start:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v_resultX_1965_);
lean_ctor_set(v___x_1968_, 1, v_resultY_1966_);
v___x_1969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1968_);
return v___x_1969_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__1___boxed(lean_object* v_resultX_1970_, lean_object* v_resultY_1971_, lean_object* v___y_1972_){
_start:
{
lean_object* v_res_1973_; 
v_res_1973_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__1(v_resultX_1970_, v_resultY_1971_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__0(lean_object* v_taskY_1974_, lean_object* v_resultX_1975_){
_start:
{
lean_object* v___f_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___f_1977_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1977_, 0, v_resultX_1975_);
v___x_1978_ = lean_unsigned_to_nat(0u);
v___x_1979_ = 0;
v___x_1980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1980_, 0, v_taskY_1974_);
v___x_1981_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1978_, v___x_1979_, v___x_1980_, v___f_1977_);
return v___x_1981_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__0___boxed(lean_object* v_taskY_1982_, lean_object* v_resultX_1983_, lean_object* v___y_1984_){
_start:
{
lean_object* v_res_1985_; 
v_res_1985_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__0(v_taskY_1982_, v_resultX_1983_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__2(lean_object* v_taskX_1986_, lean_object* v_taskY_1987_){
_start:
{
lean_object* v___f_1989_; lean_object* v___x_1990_; uint8_t v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v___f_1989_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1989_, 0, v_taskY_1987_);
v___x_1990_ = lean_unsigned_to_nat(0u);
v___x_1991_ = 0;
v___x_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1992_, 0, v_taskX_1986_);
v___x_1993_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_1990_, v___x_1991_, v___x_1992_, v___f_1989_);
return v___x_1993_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__2___boxed(lean_object* v_taskX_1994_, lean_object* v_taskY_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v_res_1997_; 
v_res_1997_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__2(v_taskX_1994_, v_taskY_1995_);
return v_res_1997_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__3(lean_object* v_y_1998_, lean_object* v_prio_1999_, lean_object* v___f_2000_, lean_object* v_taskX_2001_){
_start:
{
lean_object* v___f_2003_; lean_object* v___x_2004_; uint8_t v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; uint8_t v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___f_2003_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_2003_, 0, v_taskX_2001_);
v___x_2004_ = lean_unsigned_to_nat(0u);
v___x_2005_ = 0;
v___x_2006_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2006_, 0, lean_box(0));
lean_closure_set(v___x_2006_, 1, v_y_1998_);
v___x_2007_ = lean_io_as_task(v___x_2006_, v_prio_1999_);
v___x_2008_ = 1;
v___x_2009_ = lean_task_bind(v___x_2007_, v___f_2000_, v___x_2004_, v___x_2008_);
v___x_2010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2010_, 0, v___x_2009_);
v___x_2011_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2004_, v___x_2005_, v___x_2010_, v___f_2003_);
return v___x_2011_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___lam__3___boxed(lean_object* v_y_2012_, lean_object* v_prio_2013_, lean_object* v___f_2014_, lean_object* v_taskX_2015_, lean_object* v___y_2016_){
_start:
{
lean_object* v_res_2017_; 
v_res_2017_ = l_Std_Async_BaseAsync_concurrently___redArg___lam__3(v_y_2012_, v_prio_2013_, v___f_2014_, v_taskX_2015_);
return v_res_2017_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg(lean_object* v_x_2018_, lean_object* v_y_2019_, lean_object* v_prio_2020_){
_start:
{
lean_object* v___f_2022_; lean_object* v___f_2023_; lean_object* v___x_2024_; uint8_t v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; uint8_t v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___f_2022_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
lean_inc(v_prio_2020_);
v___f_2023_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_2023_, 0, v_y_2019_);
lean_closure_set(v___f_2023_, 1, v_prio_2020_);
lean_closure_set(v___f_2023_, 2, v___f_2022_);
v___x_2024_ = lean_unsigned_to_nat(0u);
v___x_2025_ = 0;
v___x_2026_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2026_, 0, lean_box(0));
lean_closure_set(v___x_2026_, 1, v_x_2018_);
v___x_2027_ = lean_io_as_task(v___x_2026_, v_prio_2020_);
v___x_2028_ = 1;
v___x_2029_ = lean_task_bind(v___x_2027_, v___f_2022_, v___x_2024_, v___x_2028_);
v___x_2030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2029_);
v___x_2031_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2024_, v___x_2025_, v___x_2030_, v___f_2023_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___redArg___boxed(lean_object* v_x_2032_, lean_object* v_y_2033_, lean_object* v_prio_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v_res_2036_; 
v_res_2036_ = l_Std_Async_BaseAsync_concurrently___redArg(v_x_2032_, v_y_2033_, v_prio_2034_);
return v_res_2036_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently(lean_object* v_00_u03b1_2037_, lean_object* v_00_u03b2_2038_, lean_object* v_x_2039_, lean_object* v_y_2040_, lean_object* v_prio_2041_){
_start:
{
lean_object* v___f_2043_; lean_object* v___f_2044_; lean_object* v___x_2045_; uint8_t v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; uint8_t v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___f_2043_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
lean_inc(v_prio_2041_);
v___f_2044_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_2044_, 0, v_y_2040_);
lean_closure_set(v___f_2044_, 1, v_prio_2041_);
lean_closure_set(v___f_2044_, 2, v___f_2043_);
v___x_2045_ = lean_unsigned_to_nat(0u);
v___x_2046_ = 0;
v___x_2047_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2047_, 0, lean_box(0));
lean_closure_set(v___x_2047_, 1, v_x_2039_);
v___x_2048_ = lean_io_as_task(v___x_2047_, v_prio_2041_);
v___x_2049_ = 1;
v___x_2050_ = lean_task_bind(v___x_2048_, v___f_2043_, v___x_2045_, v___x_2049_);
v___x_2051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2050_);
v___x_2052_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2045_, v___x_2046_, v___x_2051_, v___f_2044_);
return v___x_2052_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrently___boxed(lean_object* v_00_u03b1_2053_, lean_object* v_00_u03b2_2054_, lean_object* v_x_2055_, lean_object* v_y_2056_, lean_object* v_prio_2057_, lean_object* v_a_2058_){
_start:
{
lean_object* v_res_2059_; 
v_res_2059_ = l_Std_Async_BaseAsync_concurrently(v_00_u03b1_2053_, v_00_u03b2_2054_, v_x_2055_, v_y_2056_, v_prio_2057_);
return v_res_2059_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__2(lean_object* v_promise_2060_, lean_object* v_value_2061_){
_start:
{
lean_object* v___x_2063_; 
v___x_2063_ = lean_io_promise_resolve(v_value_2061_, v_promise_2060_);
return v___x_2063_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__2___boxed(lean_object* v_promise_2064_, lean_object* v_value_2065_, lean_object* v___y_2066_){
_start:
{
lean_object* v_res_2067_; 
v_res_2067_ = l_Std_Async_BaseAsync_race___redArg___lam__2(v_promise_2064_, v_value_2065_);
lean_dec(v_promise_2064_);
return v_res_2067_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__0(lean_object* v_promise_2068_, lean_object* v_____r_2069_){
_start:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; 
v___x_2071_ = l_IO_Promise_result_x21___redArg(v_promise_2068_);
v___x_2072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2071_);
return v___x_2072_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__0___boxed(lean_object* v_promise_2073_, lean_object* v_____r_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v_res_2076_; 
v_res_2076_ = l_Std_Async_BaseAsync_race___redArg___lam__0(v_promise_2073_, v_____r_2074_);
lean_dec(v_promise_2073_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__1(lean_object* v_task_u2082_2077_, lean_object* v___x_2078_, lean_object* v___x_2079_, uint8_t v___x_2080_, lean_object* v___f_2081_, lean_object* v_____r_2082_){
_start:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; 
lean_inc(v___x_2079_);
v___x_2084_ = l_BaseIO_chainTask___redArg(v_task_u2082_2077_, v___x_2078_, v___x_2079_, v___x_2080_);
v___x_2085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2085_, 0, v___x_2084_);
v___x_2086_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2079_, v___x_2080_, v___x_2085_, v___f_2081_);
return v___x_2086_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__1___boxed(lean_object* v_task_u2082_2087_, lean_object* v___x_2088_, lean_object* v___x_2089_, lean_object* v___x_2090_, lean_object* v___f_2091_, lean_object* v_____r_2092_, lean_object* v___y_2093_){
_start:
{
uint8_t v___x_551__boxed_2094_; lean_object* v_res_2095_; 
v___x_551__boxed_2094_ = lean_unbox(v___x_2090_);
v_res_2095_ = l_Std_Async_BaseAsync_race___redArg___lam__1(v_task_u2082_2087_, v___x_2088_, v___x_2089_, v___x_551__boxed_2094_, v___f_2091_, v_____r_2092_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__3(lean_object* v___f_2096_, lean_object* v___f_2097_, lean_object* v___f_2098_, lean_object* v_task_u2081_2099_, lean_object* v_task_u2082_2100_){
_start:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; uint8_t v___x_2105_; lean_object* v___x_2106_; lean_object* v___f_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2102_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_2102_, 0, lean_box(0));
lean_closure_set(v___x_2102_, 1, lean_box(0));
lean_closure_set(v___x_2102_, 2, v___f_2096_);
lean_closure_set(v___x_2102_, 3, lean_box(0));
v___x_2103_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2103_, 0, lean_box(0));
lean_closure_set(v___x_2103_, 1, lean_box(0));
lean_closure_set(v___x_2103_, 2, lean_box(0));
lean_closure_set(v___x_2103_, 3, v___x_2102_);
lean_closure_set(v___x_2103_, 4, v___f_2097_);
v___x_2104_ = lean_unsigned_to_nat(0u);
v___x_2105_ = 0;
v___x_2106_ = lean_box(v___x_2105_);
lean_inc_ref(v___x_2103_);
v___f_2107_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__1___boxed), 7, 5);
lean_closure_set(v___f_2107_, 0, v_task_u2082_2100_);
lean_closure_set(v___f_2107_, 1, v___x_2103_);
lean_closure_set(v___f_2107_, 2, v___x_2104_);
lean_closure_set(v___f_2107_, 3, v___x_2106_);
lean_closure_set(v___f_2107_, 4, v___f_2098_);
v___x_2108_ = l_BaseIO_chainTask___redArg(v_task_u2081_2099_, v___x_2103_, v___x_2104_, v___x_2105_);
v___x_2109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
v___x_2110_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2104_, v___x_2105_, v___x_2109_, v___f_2107_);
return v___x_2110_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__3___boxed(lean_object* v___f_2111_, lean_object* v___f_2112_, lean_object* v___f_2113_, lean_object* v_task_u2081_2114_, lean_object* v_task_u2082_2115_, lean_object* v___y_2116_){
_start:
{
lean_object* v_res_2117_; 
v_res_2117_ = l_Std_Async_BaseAsync_race___redArg___lam__3(v___f_2111_, v___f_2112_, v___f_2113_, v_task_u2081_2114_, v_task_u2082_2115_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__4(lean_object* v___f_2118_, lean_object* v___f_2119_, lean_object* v___f_2120_, lean_object* v_y_2121_, lean_object* v_prio_2122_, lean_object* v___f_2123_, lean_object* v_task_u2081_2124_){
_start:
{
lean_object* v___f_2126_; lean_object* v___x_2127_; uint8_t v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; uint8_t v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
v___f_2126_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__3___boxed), 6, 4);
lean_closure_set(v___f_2126_, 0, v___f_2118_);
lean_closure_set(v___f_2126_, 1, v___f_2119_);
lean_closure_set(v___f_2126_, 2, v___f_2120_);
lean_closure_set(v___f_2126_, 3, v_task_u2081_2124_);
v___x_2127_ = lean_unsigned_to_nat(0u);
v___x_2128_ = 0;
v___x_2129_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2129_, 0, lean_box(0));
lean_closure_set(v___x_2129_, 1, v_y_2121_);
v___x_2130_ = lean_io_as_task(v___x_2129_, v_prio_2122_);
v___x_2131_ = 1;
v___x_2132_ = lean_task_bind(v___x_2130_, v___f_2123_, v___x_2127_, v___x_2131_);
v___x_2133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2132_);
v___x_2134_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2127_, v___x_2128_, v___x_2133_, v___f_2126_);
return v___x_2134_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__4___boxed(lean_object* v___f_2135_, lean_object* v___f_2136_, lean_object* v___f_2137_, lean_object* v_y_2138_, lean_object* v_prio_2139_, lean_object* v___f_2140_, lean_object* v_task_u2081_2141_, lean_object* v___y_2142_){
_start:
{
lean_object* v_res_2143_; 
v_res_2143_ = l_Std_Async_BaseAsync_race___redArg___lam__4(v___f_2135_, v___f_2136_, v___f_2137_, v_y_2138_, v_prio_2139_, v___f_2140_, v_task_u2081_2141_);
return v_res_2143_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__5(lean_object* v___f_2144_, lean_object* v_y_2145_, lean_object* v_prio_2146_, lean_object* v___f_2147_, lean_object* v_x_2148_, lean_object* v___f_2149_, lean_object* v_promise_2150_){
_start:
{
lean_object* v___f_2152_; lean_object* v___f_2153_; lean_object* v___f_2154_; lean_object* v___x_2155_; uint8_t v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; 
lean_inc(v_promise_2150_);
v___f_2152_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_2152_, 0, v_promise_2150_);
v___f_2153_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2153_, 0, v_promise_2150_);
lean_inc(v_prio_2146_);
v___f_2154_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__4___boxed), 8, 6);
lean_closure_set(v___f_2154_, 0, v___f_2144_);
lean_closure_set(v___f_2154_, 1, v___f_2152_);
lean_closure_set(v___f_2154_, 2, v___f_2153_);
lean_closure_set(v___f_2154_, 3, v_y_2145_);
lean_closure_set(v___f_2154_, 4, v_prio_2146_);
lean_closure_set(v___f_2154_, 5, v___f_2147_);
v___x_2155_ = lean_unsigned_to_nat(0u);
v___x_2156_ = 0;
v___x_2157_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2157_, 0, lean_box(0));
lean_closure_set(v___x_2157_, 1, v_x_2148_);
v___x_2158_ = lean_io_as_task(v___x_2157_, v_prio_2146_);
v___x_2159_ = 1;
v___x_2160_ = lean_task_bind(v___x_2158_, v___f_2149_, v___x_2155_, v___x_2159_);
v___x_2161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2160_);
v___x_2162_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2155_, v___x_2156_, v___x_2161_, v___f_2154_);
return v___x_2162_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___lam__5___boxed(lean_object* v___f_2163_, lean_object* v_y_2164_, lean_object* v_prio_2165_, lean_object* v___f_2166_, lean_object* v_x_2167_, lean_object* v___f_2168_, lean_object* v_promise_2169_, lean_object* v___y_2170_){
_start:
{
lean_object* v_res_2171_; 
v_res_2171_ = l_Std_Async_BaseAsync_race___redArg___lam__5(v___f_2163_, v_y_2164_, v_prio_2165_, v___f_2166_, v_x_2167_, v___f_2168_, v_promise_2169_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg(lean_object* v_x_2173_, lean_object* v_y_2174_, lean_object* v_prio_2175_){
_start:
{
lean_object* v___f_2177_; lean_object* v___f_2178_; lean_object* v___f_2179_; lean_object* v___x_2180_; uint8_t v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___f_2177_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2178_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2179_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__5___boxed), 8, 6);
lean_closure_set(v___f_2179_, 0, v___f_2178_);
lean_closure_set(v___f_2179_, 1, v_y_2174_);
lean_closure_set(v___f_2179_, 2, v_prio_2175_);
lean_closure_set(v___f_2179_, 3, v___f_2177_);
lean_closure_set(v___f_2179_, 4, v_x_2173_);
lean_closure_set(v___f_2179_, 5, v___f_2177_);
v___x_2180_ = lean_unsigned_to_nat(0u);
v___x_2181_ = 0;
v___x_2182_ = lean_io_promise_new();
v___x_2183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2183_, 0, v___x_2182_);
v___x_2184_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2180_, v___x_2181_, v___x_2183_, v___f_2179_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___redArg___boxed(lean_object* v_x_2185_, lean_object* v_y_2186_, lean_object* v_prio_2187_, lean_object* v_a_2188_){
_start:
{
lean_object* v_res_2189_; 
v_res_2189_ = l_Std_Async_BaseAsync_race___redArg(v_x_2185_, v_y_2186_, v_prio_2187_);
return v_res_2189_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race(lean_object* v_00_u03b1_2190_, lean_object* v_inst_2191_, lean_object* v_x_2192_, lean_object* v_y_2193_, lean_object* v_prio_2194_){
_start:
{
lean_object* v___f_2196_; lean_object* v___f_2197_; lean_object* v___f_2198_; lean_object* v___x_2199_; uint8_t v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___f_2196_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2197_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2198_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__5___boxed), 8, 6);
lean_closure_set(v___f_2198_, 0, v___f_2197_);
lean_closure_set(v___f_2198_, 1, v_y_2193_);
lean_closure_set(v___f_2198_, 2, v_prio_2194_);
lean_closure_set(v___f_2198_, 3, v___f_2196_);
lean_closure_set(v___f_2198_, 4, v_x_2192_);
lean_closure_set(v___f_2198_, 5, v___f_2196_);
v___x_2199_ = lean_unsigned_to_nat(0u);
v___x_2200_ = 0;
v___x_2201_ = lean_io_promise_new();
v___x_2202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2201_);
v___x_2203_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2199_, v___x_2200_, v___x_2202_, v___f_2198_);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_race___boxed(lean_object* v_00_u03b1_2204_, lean_object* v_inst_2205_, lean_object* v_x_2206_, lean_object* v_y_2207_, lean_object* v_prio_2208_, lean_object* v_a_2209_){
_start:
{
lean_object* v_res_2210_; 
v_res_2210_ = l_Std_Async_BaseAsync_race(v_00_u03b1_2204_, v_inst_2205_, v_x_2206_, v_y_2207_, v_prio_2208_);
lean_dec(v_inst_2205_);
return v_res_2210_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1(lean_object* v_prio_2211_, lean_object* v___f_2212_, lean_object* v_x_2213_){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; uint8_t v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; 
v___x_2215_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2215_, 0, lean_box(0));
lean_closure_set(v___x_2215_, 1, v_x_2213_);
v___x_2216_ = lean_io_as_task(v___x_2215_, v_prio_2211_);
v___x_2217_ = lean_unsigned_to_nat(0u);
v___x_2218_ = 1;
v___x_2219_ = lean_task_bind(v___x_2216_, v___f_2212_, v___x_2217_, v___x_2218_);
v___x_2220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2220_, 0, v___x_2219_);
return v___x_2220_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object* v_prio_2221_, lean_object* v___f_2222_, lean_object* v_x_2223_, lean_object* v___y_2224_){
_start:
{
lean_object* v_res_2225_; 
v_res_2225_ = l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1(v_prio_2221_, v___f_2222_, v_x_2223_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0(lean_object* v___x_2227_, lean_object* v_tasks_2228_){
_start:
{
lean_object* v___x_2230_; size_t v_sz_2231_; size_t v___x_2232_; lean_object* v___x_146__overap_2233_; lean_object* v___x_2234_; 
v___x_2230_ = ((lean_object*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___closed__0));
v_sz_2231_ = lean_array_size(v_tasks_2228_);
v___x_2232_ = ((size_t)0ULL);
v___x_146__overap_2233_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2227_, v___x_2230_, v_sz_2231_, v___x_2232_, v_tasks_2228_);
v___x_2234_ = lean_apply_1(v___x_146__overap_2233_, lean_box(0));
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object* v___x_2235_, lean_object* v_tasks_2236_, lean_object* v___y_2237_){
_start:
{
lean_object* v_res_2238_; 
v_res_2238_ = l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__0(v___x_2235_, v_tasks_2236_);
return v_res_2238_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg(lean_object* v_xs_2241_, lean_object* v_prio_2242_){
_start:
{
lean_object* v___f_2244_; lean_object* v___f_2245_; lean_object* v___x_2246_; lean_object* v___f_2247_; lean_object* v___x_2248_; uint8_t v___x_2249_; size_t v_sz_2250_; size_t v___x_2251_; lean_object* v___x_94__overap_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___f_2244_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2245_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2245_, 0, v_prio_2242_);
lean_closure_set(v___f_2245_, 1, v___f_2244_);
v___x_2246_ = ((lean_object*)(l_Std_Async_BaseAsync_instMonad));
v___f_2247_ = ((lean_object*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___closed__0));
v___x_2248_ = lean_unsigned_to_nat(0u);
v___x_2249_ = 0;
v_sz_2250_ = lean_array_size(v_xs_2241_);
v___x_2251_ = ((size_t)0ULL);
v___x_94__overap_2252_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2246_, v___f_2245_, v_sz_2250_, v___x_2251_, v_xs_2241_);
v___x_2253_ = lean_apply_1(v___x_94__overap_2252_, lean_box(0));
v___x_2254_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2248_, v___x_2249_, v___x_2253_, v___f_2247_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___redArg___boxed(lean_object* v_xs_2255_, lean_object* v_prio_2256_, lean_object* v_a_2257_){
_start:
{
lean_object* v_res_2258_; 
v_res_2258_ = l_Std_Async_BaseAsync_concurrentlyAll___redArg(v_xs_2255_, v_prio_2256_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll(lean_object* v_00_u03b1_2259_, lean_object* v_xs_2260_, lean_object* v_prio_2261_){
_start:
{
lean_object* v___f_2263_; lean_object* v___f_2264_; lean_object* v___x_2265_; lean_object* v___f_2266_; lean_object* v___x_2267_; uint8_t v___x_2268_; size_t v_sz_2269_; size_t v___x_2270_; lean_object* v___x_123__overap_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; 
v___f_2263_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2264_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2264_, 0, v_prio_2261_);
lean_closure_set(v___f_2264_, 1, v___f_2263_);
v___x_2265_ = ((lean_object*)(l_Std_Async_BaseAsync_instMonad));
v___f_2266_ = ((lean_object*)(l_Std_Async_BaseAsync_concurrentlyAll___redArg___closed__0));
v___x_2267_ = lean_unsigned_to_nat(0u);
v___x_2268_ = 0;
v_sz_2269_ = lean_array_size(v_xs_2260_);
v___x_2270_ = ((size_t)0ULL);
v___x_123__overap_2271_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2265_, v___f_2264_, v_sz_2269_, v___x_2270_, v_xs_2260_);
v___x_2272_ = lean_apply_1(v___x_123__overap_2271_, lean_box(0));
v___x_2273_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2267_, v___x_2268_, v___x_2272_, v___f_2266_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_concurrentlyAll___boxed(lean_object* v_00_u03b1_2274_, lean_object* v_xs_2275_, lean_object* v_prio_2276_, lean_object* v_a_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l_Std_Async_BaseAsync_concurrentlyAll(v_00_u03b1_2274_, v_xs_2275_, v_prio_2276_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__0(lean_object* v_____do__lift_2279_){
_start:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2281_, 0, v_____do__lift_2279_);
v___x_2282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__0___boxed(lean_object* v_____do__lift_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v_res_2285_; 
v_res_2285_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__0(v_____do__lift_2283_);
return v_res_2285_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2(lean_object* v_promise_2293_, lean_object* v___f_2294_, uint8_t v_____do__lift_2295_){
_start:
{
if (v_____do__lift_2295_ == 0)
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___x_2297_ = l_IO_Promise_result_x21___redArg(v_promise_2293_);
v___x_2298_ = lean_unsigned_to_nat(0u);
v___x_2299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2297_);
v___x_2300_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2298_, v_____do__lift_2295_, v___x_2299_, v___f_2294_);
return v___x_2300_;
}
else
{
lean_object* v___x_2301_; 
lean_dec_ref(v___f_2294_);
v___x_2301_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__2___closed__3));
return v___x_2301_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__2___boxed(lean_object* v_promise_2302_, lean_object* v___f_2303_, lean_object* v_____do__lift_2304_, lean_object* v___y_2305_){
_start:
{
uint8_t v_____do__lift_788__boxed_2306_; lean_object* v_res_2307_; 
v_____do__lift_788__boxed_2306_ = lean_unbox(v_____do__lift_2304_);
v_res_2307_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__2(v_promise_2302_, v___f_2303_, v_____do__lift_788__boxed_2306_);
lean_dec(v_promise_2302_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__3(lean_object* v___f_2308_, lean_object* v___f_2309_, uint8_t v___x_2310_, lean_object* v_task_u2081_2311_){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2313_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_2313_, 0, lean_box(0));
lean_closure_set(v___x_2313_, 1, lean_box(0));
lean_closure_set(v___x_2313_, 2, v___f_2308_);
lean_closure_set(v___x_2313_, 3, lean_box(0));
v___x_2314_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_2314_, 0, lean_box(0));
lean_closure_set(v___x_2314_, 1, lean_box(0));
lean_closure_set(v___x_2314_, 2, lean_box(0));
lean_closure_set(v___x_2314_, 3, v___x_2313_);
lean_closure_set(v___x_2314_, 4, v___f_2309_);
v___x_2315_ = lean_unsigned_to_nat(0u);
v___x_2316_ = l_BaseIO_chainTask___redArg(v_task_u2081_2311_, v___x_2314_, v___x_2315_, v___x_2310_);
v___x_2317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2316_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__3___boxed(lean_object* v___f_2318_, lean_object* v___f_2319_, lean_object* v___x_2320_, lean_object* v_task_u2081_2321_, lean_object* v___y_2322_){
_start:
{
uint8_t v___x_815__boxed_2323_; lean_object* v_res_2324_; 
v___x_815__boxed_2323_ = lean_unbox(v___x_2320_);
v_res_2324_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__3(v___f_2318_, v___f_2319_, v___x_815__boxed_2323_, v_task_u2081_2321_);
return v_res_2324_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__1(lean_object* v_x_2325_, lean_object* v_prio_2326_, lean_object* v___f_2327_, uint8_t v___x_2328_, lean_object* v___f_2329_, lean_object* v_____r_2330_){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; uint8_t v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2332_ = lean_unsigned_to_nat(0u);
v___x_2333_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2333_, 0, lean_box(0));
lean_closure_set(v___x_2333_, 1, v_x_2325_);
v___x_2334_ = lean_io_as_task(v___x_2333_, v_prio_2326_);
v___x_2335_ = 1;
v___x_2336_ = lean_task_bind(v___x_2334_, v___f_2327_, v___x_2332_, v___x_2335_);
v___x_2337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2336_);
v___x_2338_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2332_, v___x_2328_, v___x_2337_, v___f_2329_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__1___boxed(lean_object* v_x_2339_, lean_object* v_prio_2340_, lean_object* v___f_2341_, lean_object* v___x_2342_, lean_object* v___f_2343_, lean_object* v_____r_2344_, lean_object* v___y_2345_){
_start:
{
uint8_t v___x_836__boxed_2346_; lean_object* v_res_2347_; 
v___x_836__boxed_2346_ = lean_unbox(v___x_2342_);
v_res_2347_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__1(v_x_2339_, v_prio_2340_, v___f_2341_, v___x_836__boxed_2346_, v___f_2343_, v_____r_2344_);
return v_res_2347_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__4(lean_object* v___f_2350_, lean_object* v___f_2351_, lean_object* v_prio_2352_, lean_object* v___f_2353_, lean_object* v_isEmpty_2354_, lean_object* v_x_2355_){
_start:
{
uint8_t v___x_2357_; lean_object* v___x_2358_; lean_object* v___f_2359_; lean_object* v___x_2360_; lean_object* v___f_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2357_ = 0;
v___x_2358_ = lean_box(v___x_2357_);
v___f_2359_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_2359_, 0, v___f_2350_);
lean_closure_set(v___f_2359_, 1, v___f_2351_);
lean_closure_set(v___f_2359_, 2, v___x_2358_);
v___x_2360_ = lean_box(v___x_2357_);
v___f_2361_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__1___boxed), 7, 5);
lean_closure_set(v___f_2361_, 0, v_x_2355_);
lean_closure_set(v___f_2361_, 1, v_prio_2352_);
lean_closure_set(v___f_2361_, 2, v___f_2353_);
lean_closure_set(v___f_2361_, 3, v___x_2360_);
lean_closure_set(v___f_2361_, 4, v___f_2359_);
v___x_2362_ = lean_unsigned_to_nat(0u);
v___x_2363_ = lean_box(v___x_2357_);
v___x_2364_ = lean_st_ref_swap(v_isEmpty_2354_, v___x_2363_);
lean_dec(v___x_2364_);
v___x_2365_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__4___closed__0));
v___x_2366_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2362_, v___x_2357_, v___x_2365_, v___f_2361_);
return v___x_2366_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__4___boxed(lean_object* v___f_2367_, lean_object* v___f_2368_, lean_object* v_prio_2369_, lean_object* v___f_2370_, lean_object* v_isEmpty_2371_, lean_object* v_x_2372_, lean_object* v___y_2373_){
_start:
{
lean_object* v_res_2374_; 
v_res_2374_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__4(v___f_2367_, v___f_2368_, v_prio_2369_, v___f_2370_, v_isEmpty_2371_, v_x_2372_);
lean_dec(v_isEmpty_2371_);
return v_res_2374_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__5(lean_object* v_isEmpty_2375_, lean_object* v___f_2376_, lean_object* v_____r_2377_){
_start:
{
lean_object* v___x_2379_; uint8_t v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v___x_2379_ = lean_unsigned_to_nat(0u);
v___x_2380_ = 0;
v___x_2381_ = lean_st_ref_get(v_isEmpty_2375_);
v___x_2382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2382_, 0, v___x_2381_);
v___x_2383_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2379_, v___x_2380_, v___x_2382_, v___f_2376_);
return v___x_2383_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__5___boxed(lean_object* v_isEmpty_2384_, lean_object* v___f_2385_, lean_object* v_____r_2386_, lean_object* v___y_2387_){
_start:
{
lean_object* v_res_2388_; 
v_res_2388_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__5(v_isEmpty_2384_, v___f_2385_, v_____r_2386_);
lean_dec(v_isEmpty_2384_);
return v_res_2388_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__6(lean_object* v___f_2389_, lean_object* v___f_2390_, lean_object* v_prio_2391_, lean_object* v___f_2392_, lean_object* v___f_2393_, lean_object* v_inst_2394_, lean_object* v_xs_2395_, lean_object* v_isEmpty_2396_){
_start:
{
lean_object* v___f_2398_; lean_object* v___f_2399_; lean_object* v___x_2400_; uint8_t v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
lean_inc(v_isEmpty_2396_);
v___f_2398_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_2398_, 0, v___f_2389_);
lean_closure_set(v___f_2398_, 1, v___f_2390_);
lean_closure_set(v___f_2398_, 2, v_prio_2391_);
lean_closure_set(v___f_2398_, 3, v___f_2392_);
lean_closure_set(v___f_2398_, 4, v_isEmpty_2396_);
v___f_2399_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__5___boxed), 4, 2);
lean_closure_set(v___f_2399_, 0, v_isEmpty_2396_);
lean_closure_set(v___f_2399_, 1, v___f_2393_);
v___x_2400_ = lean_unsigned_to_nat(0u);
v___x_2401_ = 0;
v___x_2402_ = lean_apply_3(v_inst_2394_, v_xs_2395_, v___f_2398_, lean_box(0));
v___x_2403_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2400_, v___x_2401_, v___x_2402_, v___f_2399_);
return v___x_2403_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__6___boxed(lean_object* v___f_2404_, lean_object* v___f_2405_, lean_object* v_prio_2406_, lean_object* v___f_2407_, lean_object* v___f_2408_, lean_object* v_inst_2409_, lean_object* v_xs_2410_, lean_object* v_isEmpty_2411_, lean_object* v___y_2412_){
_start:
{
lean_object* v_res_2413_; 
v_res_2413_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__6(v___f_2404_, v___f_2405_, v_prio_2406_, v___f_2407_, v___f_2408_, v_inst_2409_, v_xs_2410_, v_isEmpty_2411_);
return v_res_2413_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__7(lean_object* v___f_2414_, lean_object* v___f_2415_, lean_object* v_prio_2416_, lean_object* v___f_2417_, lean_object* v_inst_2418_, lean_object* v_xs_2419_, lean_object* v_promise_2420_){
_start:
{
lean_object* v___f_2422_; lean_object* v___f_2423_; lean_object* v___f_2424_; uint8_t v___x_2425_; lean_object* v___x_2426_; uint8_t v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
lean_inc(v_promise_2420_);
v___f_2422_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_2422_, 0, v_promise_2420_);
lean_closure_set(v___f_2422_, 1, v___f_2414_);
v___f_2423_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_race___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_2423_, 0, v_promise_2420_);
v___f_2424_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__6___boxed), 9, 7);
lean_closure_set(v___f_2424_, 0, v___f_2415_);
lean_closure_set(v___f_2424_, 1, v___f_2423_);
lean_closure_set(v___f_2424_, 2, v_prio_2416_);
lean_closure_set(v___f_2424_, 3, v___f_2417_);
lean_closure_set(v___f_2424_, 4, v___f_2422_);
lean_closure_set(v___f_2424_, 5, v_inst_2418_);
lean_closure_set(v___f_2424_, 6, v_xs_2419_);
v___x_2425_ = 1;
v___x_2426_ = lean_unsigned_to_nat(0u);
v___x_2427_ = 0;
v___x_2428_ = lean_box(v___x_2425_);
v___x_2429_ = lean_st_mk_ref(v___x_2428_);
v___x_2430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
v___x_2431_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2426_, v___x_2427_, v___x_2430_, v___f_2424_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___lam__7___boxed(lean_object* v___f_2432_, lean_object* v___f_2433_, lean_object* v_prio_2434_, lean_object* v___f_2435_, lean_object* v_inst_2436_, lean_object* v_xs_2437_, lean_object* v_promise_2438_, lean_object* v___y_2439_){
_start:
{
lean_object* v_res_2440_; 
v_res_2440_ = l_Std_Async_BaseAsync_raceAll___redArg___lam__7(v___f_2432_, v___f_2433_, v_prio_2434_, v___f_2435_, v_inst_2436_, v_xs_2437_, v_promise_2438_);
return v_res_2440_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg(lean_object* v_inst_2442_, lean_object* v_xs_2443_, lean_object* v_prio_2444_){
_start:
{
lean_object* v___f_2446_; lean_object* v___f_2447_; lean_object* v___f_2448_; lean_object* v___f_2449_; lean_object* v___x_2450_; uint8_t v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___f_2446_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___closed__0));
v___f_2447_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2448_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2449_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__7___boxed), 8, 6);
lean_closure_set(v___f_2449_, 0, v___f_2446_);
lean_closure_set(v___f_2449_, 1, v___f_2448_);
lean_closure_set(v___f_2449_, 2, v_prio_2444_);
lean_closure_set(v___f_2449_, 3, v___f_2447_);
lean_closure_set(v___f_2449_, 4, v_inst_2442_);
lean_closure_set(v___f_2449_, 5, v_xs_2443_);
v___x_2450_ = lean_unsigned_to_nat(0u);
v___x_2451_ = 0;
v___x_2452_ = lean_io_promise_new();
v___x_2453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2453_, 0, v___x_2452_);
v___x_2454_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2450_, v___x_2451_, v___x_2453_, v___f_2449_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___redArg___boxed(lean_object* v_inst_2455_, lean_object* v_xs_2456_, lean_object* v_prio_2457_, lean_object* v_a_2458_){
_start:
{
lean_object* v_res_2459_; 
v_res_2459_ = l_Std_Async_BaseAsync_raceAll___redArg(v_inst_2455_, v_xs_2456_, v_prio_2457_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll(lean_object* v_00_u03b1_2460_, lean_object* v_c_2461_, lean_object* v_inst_2462_, lean_object* v_inst_2463_, lean_object* v_xs_2464_, lean_object* v_prio_2465_){
_start:
{
lean_object* v___f_2467_; lean_object* v___f_2468_; lean_object* v___f_2469_; lean_object* v___f_2470_; lean_object* v___x_2471_; uint8_t v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___f_2467_ = ((lean_object*)(l_Std_Async_BaseAsync_raceAll___redArg___closed__0));
v___f_2468_ = ((lean_object*)(l_Std_Async_MaybeTask_joinTask___redArg___closed__0));
v___f_2469_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_2470_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_raceAll___redArg___lam__7___boxed), 8, 6);
lean_closure_set(v___f_2470_, 0, v___f_2467_);
lean_closure_set(v___f_2470_, 1, v___f_2469_);
lean_closure_set(v___f_2470_, 2, v_prio_2465_);
lean_closure_set(v___f_2470_, 3, v___f_2468_);
lean_closure_set(v___f_2470_, 4, v_inst_2463_);
lean_closure_set(v___f_2470_, 5, v_xs_2464_);
v___x_2471_ = lean_unsigned_to_nat(0u);
v___x_2472_ = 0;
v___x_2473_ = lean_io_promise_new();
v___x_2474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2473_);
v___x_2475_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2471_, v___x_2472_, v___x_2474_, v___f_2470_);
return v___x_2475_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_BaseAsync_raceAll___boxed(lean_object* v_00_u03b1_2476_, lean_object* v_c_2477_, lean_object* v_inst_2478_, lean_object* v_inst_2479_, lean_object* v_xs_2480_, lean_object* v_prio_2481_, lean_object* v_a_2482_){
_start:
{
lean_object* v_res_2483_; 
v_res_2483_ = l_Std_Async_BaseAsync_raceAll(v_00_u03b1_2476_, v_c_2477_, v_inst_2478_, v_inst_2479_, v_xs_2480_, v_prio_2481_);
lean_dec(v_inst_2478_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___redArg(lean_object* v_x_2484_){
_start:
{
lean_object* v___x_2486_; 
v___x_2486_ = lean_apply_1(v_x_2484_, lean_box(0));
if (lean_ptr_tag(v___x_2486_) == 0)
{
lean_object* v_a_2487_; lean_object* v___x_2488_; 
v_a_2487_ = lean_ctor_get(v___x_2486_, 0);
lean_inc(v_a_2487_);
lean_dec_ref_known(v___x_2486_, 1);
v___x_2488_ = lean_task_pure(v_a_2487_);
return v___x_2488_;
}
else
{
lean_object* v_a_2489_; 
v_a_2489_ = lean_ctor_get(v___x_2486_, 0);
lean_inc_ref(v_a_2489_);
lean_dec_ref_known(v___x_2486_, 1);
return v_a_2489_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___redArg___boxed(lean_object* v_x_2490_, lean_object* v_a_2491_){
_start:
{
lean_object* v_res_2492_; 
v_res_2492_ = l_Std_Async_EAsync_toBaseIO___redArg(v_x_2490_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO(lean_object* v_00_u03b5_2493_, lean_object* v_00_u03b1_2494_, lean_object* v_x_2495_){
_start:
{
lean_object* v___x_2497_; 
v___x_2497_ = lean_apply_1(v_x_2495_, lean_box(0));
if (lean_ptr_tag(v___x_2497_) == 0)
{
lean_object* v_a_2498_; lean_object* v___x_2499_; 
v_a_2498_ = lean_ctor_get(v___x_2497_, 0);
lean_inc(v_a_2498_);
lean_dec_ref_known(v___x_2497_, 1);
v___x_2499_ = lean_task_pure(v_a_2498_);
return v___x_2499_;
}
else
{
lean_object* v_a_2500_; 
v_a_2500_ = lean_ctor_get(v___x_2497_, 0);
lean_inc_ref(v_a_2500_);
lean_dec_ref_known(v___x_2497_, 1);
return v_a_2500_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toBaseIO___boxed(lean_object* v_00_u03b5_2501_, lean_object* v_00_u03b1_2502_, lean_object* v_x_2503_, lean_object* v_a_2504_){
_start:
{
lean_object* v_res_2505_; 
v_res_2505_ = l_Std_Async_EAsync_toBaseIO(v_00_u03b5_2501_, v_00_u03b1_2502_, v_x_2503_);
return v_res_2505_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___redArg(lean_object* v_x_2506_){
_start:
{
lean_object* v___x_2508_; 
v___x_2508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2508_, 0, v_x_2506_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___redArg___boxed(lean_object* v_x_2509_, lean_object* v_a_2510_){
_start:
{
lean_object* v_res_2511_; 
v_res_2511_ = l_Std_Async_EAsync_ofTask___redArg(v_x_2509_);
return v_res_2511_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask(lean_object* v_00_u03b5_2512_, lean_object* v_00_u03b1_2513_, lean_object* v_x_2514_){
_start:
{
lean_object* v___x_2516_; 
v___x_2516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2516_, 0, v_x_2514_);
return v___x_2516_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofTask___boxed(lean_object* v_00_u03b5_2517_, lean_object* v_00_u03b1_2518_, lean_object* v_x_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l_Std_Async_EAsync_ofTask(v_00_u03b5_2517_, v_00_u03b1_2518_, v_x_2519_);
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___redArg(lean_object* v_x_2522_){
_start:
{
lean_object* v___x_2524_; 
v___x_2524_ = lean_apply_1(v_x_2522_, lean_box(0));
if (lean_ptr_tag(v___x_2524_) == 0)
{
lean_object* v_a_2525_; lean_object* v___x_2527_; uint8_t v_isShared_2528_; uint8_t v_isSharedCheck_2533_; 
v_a_2525_ = lean_ctor_get(v___x_2524_, 0);
v_isSharedCheck_2533_ = !lean_is_exclusive(v___x_2524_);
if (v_isSharedCheck_2533_ == 0)
{
v___x_2527_ = v___x_2524_;
v_isShared_2528_ = v_isSharedCheck_2533_;
goto v_resetjp_2526_;
}
else
{
lean_inc(v_a_2525_);
lean_dec(v___x_2524_);
v___x_2527_ = lean_box(0);
v_isShared_2528_ = v_isSharedCheck_2533_;
goto v_resetjp_2526_;
}
v_resetjp_2526_:
{
lean_object* v___x_2529_; lean_object* v___x_2531_; 
v___x_2529_ = lean_task_pure(v_a_2525_);
if (v_isShared_2528_ == 0)
{
lean_ctor_set(v___x_2527_, 0, v___x_2529_);
v___x_2531_ = v___x_2527_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___x_2529_);
v___x_2531_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
return v___x_2531_;
}
}
}
else
{
lean_object* v_a_2534_; lean_object* v___x_2536_; uint8_t v_isShared_2537_; uint8_t v_isSharedCheck_2541_; 
v_a_2534_ = lean_ctor_get(v___x_2524_, 0);
v_isSharedCheck_2541_ = !lean_is_exclusive(v___x_2524_);
if (v_isSharedCheck_2541_ == 0)
{
v___x_2536_ = v___x_2524_;
v_isShared_2537_ = v_isSharedCheck_2541_;
goto v_resetjp_2535_;
}
else
{
lean_inc(v_a_2534_);
lean_dec(v___x_2524_);
v___x_2536_ = lean_box(0);
v_isShared_2537_ = v_isSharedCheck_2541_;
goto v_resetjp_2535_;
}
v_resetjp_2535_:
{
lean_object* v___x_2539_; 
if (v_isShared_2537_ == 0)
{
lean_ctor_set_tag(v___x_2536_, 0);
v___x_2539_ = v___x_2536_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v_a_2534_);
v___x_2539_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
return v___x_2539_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___redArg___boxed(lean_object* v_x_2542_, lean_object* v_a_2543_){
_start:
{
lean_object* v_res_2544_; 
v_res_2544_ = l_Std_Async_EAsync_toEIO___redArg(v_x_2542_);
return v_res_2544_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO(lean_object* v_00_u03b5_2545_, lean_object* v_00_u03b1_2546_, lean_object* v_x_2547_){
_start:
{
lean_object* v___x_2549_; 
v___x_2549_ = lean_apply_1(v_x_2547_, lean_box(0));
if (lean_ptr_tag(v___x_2549_) == 0)
{
lean_object* v_a_2550_; lean_object* v___x_2552_; uint8_t v_isShared_2553_; uint8_t v_isSharedCheck_2558_; 
v_a_2550_ = lean_ctor_get(v___x_2549_, 0);
v_isSharedCheck_2558_ = !lean_is_exclusive(v___x_2549_);
if (v_isSharedCheck_2558_ == 0)
{
v___x_2552_ = v___x_2549_;
v_isShared_2553_ = v_isSharedCheck_2558_;
goto v_resetjp_2551_;
}
else
{
lean_inc(v_a_2550_);
lean_dec(v___x_2549_);
v___x_2552_ = lean_box(0);
v_isShared_2553_ = v_isSharedCheck_2558_;
goto v_resetjp_2551_;
}
v_resetjp_2551_:
{
lean_object* v___x_2554_; lean_object* v___x_2556_; 
v___x_2554_ = lean_task_pure(v_a_2550_);
if (v_isShared_2553_ == 0)
{
lean_ctor_set(v___x_2552_, 0, v___x_2554_);
v___x_2556_ = v___x_2552_;
goto v_reusejp_2555_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v___x_2554_);
v___x_2556_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2555_;
}
v_reusejp_2555_:
{
return v___x_2556_;
}
}
}
else
{
lean_object* v_a_2559_; lean_object* v___x_2561_; uint8_t v_isShared_2562_; uint8_t v_isSharedCheck_2566_; 
v_a_2559_ = lean_ctor_get(v___x_2549_, 0);
v_isSharedCheck_2566_ = !lean_is_exclusive(v___x_2549_);
if (v_isSharedCheck_2566_ == 0)
{
v___x_2561_ = v___x_2549_;
v_isShared_2562_ = v_isSharedCheck_2566_;
goto v_resetjp_2560_;
}
else
{
lean_inc(v_a_2559_);
lean_dec(v___x_2549_);
v___x_2561_ = lean_box(0);
v_isShared_2562_ = v_isSharedCheck_2566_;
goto v_resetjp_2560_;
}
v_resetjp_2560_:
{
lean_object* v___x_2564_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set_tag(v___x_2561_, 0);
v___x_2564_ = v___x_2561_;
goto v_reusejp_2563_;
}
else
{
lean_object* v_reuseFailAlloc_2565_; 
v_reuseFailAlloc_2565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2565_, 0, v_a_2559_);
v___x_2564_ = v_reuseFailAlloc_2565_;
goto v_reusejp_2563_;
}
v_reusejp_2563_:
{
return v___x_2564_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_toEIO___boxed(lean_object* v_00_u03b5_2567_, lean_object* v_00_u03b1_2568_, lean_object* v_x_2569_, lean_object* v_a_2570_){
_start:
{
lean_object* v_res_2571_; 
v_res_2571_ = l_Std_Async_EAsync_toEIO(v_00_u03b5_2567_, v_00_u03b1_2568_, v_x_2569_);
return v_res_2571_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___redArg(lean_object* v_x_2572_){
_start:
{
lean_object* v___x_2574_; 
v___x_2574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2574_, 0, v_x_2572_);
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___redArg___boxed(lean_object* v_x_2575_, lean_object* v_a_2576_){
_start:
{
lean_object* v_res_2577_; 
v_res_2577_ = l_Std_Async_EAsync_ofETask___redArg(v_x_2575_);
return v_res_2577_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask(lean_object* v_00_u03b5_2578_, lean_object* v_00_u03b1_2579_, lean_object* v_x_2580_){
_start:
{
lean_object* v___x_2582_; 
v___x_2582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2582_, 0, v_x_2580_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofETask___boxed(lean_object* v_00_u03b5_2583_, lean_object* v_00_u03b1_2584_, lean_object* v_x_2585_, lean_object* v_a_2586_){
_start:
{
lean_object* v_res_2587_; 
v_res_2587_ = l_Std_Async_EAsync_ofETask(v_00_u03b5_2583_, v_00_u03b1_2584_, v_x_2585_);
return v_res_2587_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___redArg(lean_object* v_a_2588_){
_start:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; 
v___x_2590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2590_, 0, v_a_2588_);
v___x_2591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2591_, 0, v___x_2590_);
return v___x_2591_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___redArg___boxed(lean_object* v_a_2592_, lean_object* v_a_2593_){
_start:
{
lean_object* v_res_2594_; 
v_res_2594_ = l_Std_Async_EAsync_pure___redArg(v_a_2592_);
return v_res_2594_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure(lean_object* v_00_u03b1_2595_, lean_object* v_00_u03b5_2596_, lean_object* v_a_2597_){
_start:
{
lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2599_, 0, v_a_2597_);
v___x_2600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2600_, 0, v___x_2599_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_pure___boxed(lean_object* v_00_u03b1_2601_, lean_object* v_00_u03b5_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_){
_start:
{
lean_object* v_res_2605_; 
v_res_2605_ = l_Std_Async_EAsync_pure(v_00_u03b1_2601_, v_00_u03b5_2602_, v_a_2603_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___redArg(lean_object* v_f_2606_, lean_object* v_self_2607_){
_start:
{
lean_object* v___x_2609_; lean_object* v___x_2610_; uint8_t v___x_2611_; lean_object* v___x_2612_; lean_object* v___y_2614_; 
lean_inc(v_f_2606_);
v___x_2609_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_2609_, 0, lean_box(0));
lean_closure_set(v___x_2609_, 1, lean_box(0));
lean_closure_set(v___x_2609_, 2, lean_box(0));
lean_closure_set(v___x_2609_, 3, v_f_2606_);
v___x_2610_ = lean_unsigned_to_nat(0u);
v___x_2611_ = 0;
v___x_2612_ = lean_apply_1(v_self_2607_, lean_box(0));
if (lean_ptr_tag(v___x_2612_) == 0)
{
lean_object* v_a_2616_; 
lean_dec_ref(v___x_2609_);
v_a_2616_ = lean_ctor_get(v___x_2612_, 0);
lean_inc(v_a_2616_);
lean_dec_ref_known(v___x_2612_, 1);
if (lean_obj_tag(v_a_2616_) == 0)
{
lean_object* v_a_2617_; lean_object* v___x_2619_; uint8_t v_isShared_2620_; uint8_t v_isSharedCheck_2624_; 
lean_dec(v_f_2606_);
v_a_2617_ = lean_ctor_get(v_a_2616_, 0);
v_isSharedCheck_2624_ = !lean_is_exclusive(v_a_2616_);
if (v_isSharedCheck_2624_ == 0)
{
v___x_2619_ = v_a_2616_;
v_isShared_2620_ = v_isSharedCheck_2624_;
goto v_resetjp_2618_;
}
else
{
lean_inc(v_a_2617_);
lean_dec(v_a_2616_);
v___x_2619_ = lean_box(0);
v_isShared_2620_ = v_isSharedCheck_2624_;
goto v_resetjp_2618_;
}
v_resetjp_2618_:
{
lean_object* v___x_2622_; 
if (v_isShared_2620_ == 0)
{
v___x_2622_ = v___x_2619_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v_a_2617_);
v___x_2622_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
v___y_2614_ = v___x_2622_;
goto v___jp_2613_;
}
}
}
else
{
lean_object* v_a_2625_; lean_object* v___x_2627_; uint8_t v_isShared_2628_; uint8_t v_isSharedCheck_2633_; 
v_a_2625_ = lean_ctor_get(v_a_2616_, 0);
v_isSharedCheck_2633_ = !lean_is_exclusive(v_a_2616_);
if (v_isSharedCheck_2633_ == 0)
{
v___x_2627_ = v_a_2616_;
v_isShared_2628_ = v_isSharedCheck_2633_;
goto v_resetjp_2626_;
}
else
{
lean_inc(v_a_2625_);
lean_dec(v_a_2616_);
v___x_2627_ = lean_box(0);
v_isShared_2628_ = v_isSharedCheck_2633_;
goto v_resetjp_2626_;
}
v_resetjp_2626_:
{
lean_object* v___x_2629_; lean_object* v___x_2631_; 
v___x_2629_ = lean_apply_1(v_f_2606_, v_a_2625_);
if (v_isShared_2628_ == 0)
{
lean_ctor_set(v___x_2627_, 0, v___x_2629_);
v___x_2631_ = v___x_2627_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v___x_2629_);
v___x_2631_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
v___y_2614_ = v___x_2631_;
goto v___jp_2613_;
}
}
}
}
else
{
lean_object* v_a_2634_; lean_object* v___x_2636_; uint8_t v_isShared_2637_; uint8_t v_isSharedCheck_2642_; 
lean_dec(v_f_2606_);
v_a_2634_ = lean_ctor_get(v___x_2612_, 0);
v_isSharedCheck_2642_ = !lean_is_exclusive(v___x_2612_);
if (v_isSharedCheck_2642_ == 0)
{
v___x_2636_ = v___x_2612_;
v_isShared_2637_ = v_isSharedCheck_2642_;
goto v_resetjp_2635_;
}
else
{
lean_inc(v_a_2634_);
lean_dec(v___x_2612_);
v___x_2636_ = lean_box(0);
v_isShared_2637_ = v_isSharedCheck_2642_;
goto v_resetjp_2635_;
}
v_resetjp_2635_:
{
lean_object* v___x_2638_; lean_object* v___x_2640_; 
v___x_2638_ = lean_task_map(v___x_2609_, v_a_2634_, v___x_2610_, v___x_2611_);
if (v_isShared_2637_ == 0)
{
lean_ctor_set(v___x_2636_, 0, v___x_2638_);
v___x_2640_ = v___x_2636_;
goto v_reusejp_2639_;
}
else
{
lean_object* v_reuseFailAlloc_2641_; 
v_reuseFailAlloc_2641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2641_, 0, v___x_2638_);
v___x_2640_ = v_reuseFailAlloc_2641_;
goto v_reusejp_2639_;
}
v_reusejp_2639_:
{
return v___x_2640_;
}
}
}
v___jp_2613_:
{
lean_object* v___x_2615_; 
v___x_2615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2615_, 0, v___y_2614_);
return v___x_2615_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___redArg___boxed(lean_object* v_f_2643_, lean_object* v_self_2644_, lean_object* v_a_2645_){
_start:
{
lean_object* v_res_2646_; 
v_res_2646_ = l_Std_Async_EAsync_map___redArg(v_f_2643_, v_self_2644_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map(lean_object* v_00_u03b1_2647_, lean_object* v_00_u03b2_2648_, lean_object* v_00_u03b5_2649_, lean_object* v_f_2650_, lean_object* v_self_2651_){
_start:
{
lean_object* v___x_2653_; lean_object* v___x_2654_; uint8_t v___x_2655_; lean_object* v___x_2656_; lean_object* v___y_2658_; 
lean_inc(v_f_2650_);
v___x_2653_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_2653_, 0, lean_box(0));
lean_closure_set(v___x_2653_, 1, lean_box(0));
lean_closure_set(v___x_2653_, 2, lean_box(0));
lean_closure_set(v___x_2653_, 3, v_f_2650_);
v___x_2654_ = lean_unsigned_to_nat(0u);
v___x_2655_ = 0;
v___x_2656_ = lean_apply_1(v_self_2651_, lean_box(0));
if (lean_ptr_tag(v___x_2656_) == 0)
{
lean_object* v_a_2660_; 
lean_dec_ref(v___x_2653_);
v_a_2660_ = lean_ctor_get(v___x_2656_, 0);
lean_inc(v_a_2660_);
lean_dec_ref_known(v___x_2656_, 1);
if (lean_obj_tag(v_a_2660_) == 0)
{
lean_object* v_a_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2668_; 
lean_dec(v_f_2650_);
v_a_2661_ = lean_ctor_get(v_a_2660_, 0);
v_isSharedCheck_2668_ = !lean_is_exclusive(v_a_2660_);
if (v_isSharedCheck_2668_ == 0)
{
v___x_2663_ = v_a_2660_;
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_a_2661_);
lean_dec(v_a_2660_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2668_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2666_; 
if (v_isShared_2664_ == 0)
{
v___x_2666_ = v___x_2663_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v_a_2661_);
v___x_2666_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
v___y_2658_ = v___x_2666_;
goto v___jp_2657_;
}
}
}
else
{
lean_object* v_a_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2677_; 
v_a_2669_ = lean_ctor_get(v_a_2660_, 0);
v_isSharedCheck_2677_ = !lean_is_exclusive(v_a_2660_);
if (v_isSharedCheck_2677_ == 0)
{
v___x_2671_ = v_a_2660_;
v_isShared_2672_ = v_isSharedCheck_2677_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_a_2669_);
lean_dec(v_a_2660_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2677_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___x_2673_; lean_object* v___x_2675_; 
v___x_2673_ = lean_apply_1(v_f_2650_, v_a_2669_);
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 0, v___x_2673_);
v___x_2675_ = v___x_2671_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v___x_2673_);
v___x_2675_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
v___y_2658_ = v___x_2675_;
goto v___jp_2657_;
}
}
}
}
else
{
lean_object* v_a_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2686_; 
lean_dec(v_f_2650_);
v_a_2678_ = lean_ctor_get(v___x_2656_, 0);
v_isSharedCheck_2686_ = !lean_is_exclusive(v___x_2656_);
if (v_isSharedCheck_2686_ == 0)
{
v___x_2680_ = v___x_2656_;
v_isShared_2681_ = v_isSharedCheck_2686_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_a_2678_);
lean_dec(v___x_2656_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2686_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v___x_2682_; lean_object* v___x_2684_; 
v___x_2682_ = lean_task_map(v___x_2653_, v_a_2678_, v___x_2654_, v___x_2655_);
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 0, v___x_2682_);
v___x_2684_ = v___x_2680_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2682_);
v___x_2684_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
return v___x_2684_;
}
}
}
v___jp_2657_:
{
lean_object* v___x_2659_; 
v___x_2659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2659_, 0, v___y_2658_);
return v___x_2659_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_map___boxed(lean_object* v_00_u03b1_2687_, lean_object* v_00_u03b2_2688_, lean_object* v_00_u03b5_2689_, lean_object* v_f_2690_, lean_object* v_self_2691_, lean_object* v_a_2692_){
_start:
{
lean_object* v_res_2693_; 
v_res_2693_ = l_Std_Async_EAsync_map(v_00_u03b1_2687_, v_00_u03b2_2688_, v_00_u03b5_2689_, v_f_2690_, v_self_2691_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___lam__0(lean_object* v_f_2694_, lean_object* v_x_2695_){
_start:
{
if (lean_ptr_tag(v_x_2695_) == 0)
{
lean_object* v_a_2697_; lean_object* v___x_2699_; uint8_t v_isShared_2700_; uint8_t v_isSharedCheck_2705_; 
lean_dec_ref(v_f_2694_);
v_a_2697_ = lean_ctor_get(v_x_2695_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v_x_2695_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2699_ = v_x_2695_;
v_isShared_2700_ = v_isSharedCheck_2705_;
goto v_resetjp_2698_;
}
else
{
lean_inc(v_a_2697_);
lean_dec(v_x_2695_);
v___x_2699_ = lean_box(0);
v_isShared_2700_ = v_isSharedCheck_2705_;
goto v_resetjp_2698_;
}
v_resetjp_2698_:
{
lean_object* v___x_2702_; 
if (v_isShared_2700_ == 0)
{
v___x_2702_ = v___x_2699_;
goto v_reusejp_2701_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_a_2697_);
v___x_2702_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2701_;
}
v_reusejp_2701_:
{
lean_object* v___x_2703_; 
v___x_2703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2703_, 0, v___x_2702_);
return v___x_2703_;
}
}
}
else
{
lean_object* v_a_2706_; lean_object* v___x_2707_; 
v_a_2706_ = lean_ctor_get(v_x_2695_, 0);
lean_inc(v_a_2706_);
lean_dec_ref_known(v_x_2695_, 1);
v___x_2707_ = lean_apply_2(v_f_2694_, v_a_2706_, lean_box(0));
return v___x_2707_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___lam__0___boxed(lean_object* v_f_2708_, lean_object* v_x_2709_, lean_object* v___y_2710_){
_start:
{
lean_object* v_res_2711_; 
v_res_2711_ = l_Std_Async_EAsync_bind___redArg___lam__0(v_f_2708_, v_x_2709_);
return v_res_2711_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg(lean_object* v_self_2712_, lean_object* v_f_2713_){
_start:
{
lean_object* v___f_2715_; lean_object* v___x_2716_; uint8_t v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___f_2715_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2715_, 0, v_f_2713_);
v___x_2716_ = lean_unsigned_to_nat(0u);
v___x_2717_ = 0;
v___x_2718_ = lean_apply_1(v_self_2712_, lean_box(0));
v___x_2719_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2716_, v___x_2717_, v___x_2718_, v___f_2715_);
return v___x_2719_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___redArg___boxed(lean_object* v_self_2720_, lean_object* v_f_2721_, lean_object* v_a_2722_){
_start:
{
lean_object* v_res_2723_; 
v_res_2723_ = l_Std_Async_EAsync_bind___redArg(v_self_2720_, v_f_2721_);
return v_res_2723_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind(lean_object* v_00_u03b5_2724_, lean_object* v_00_u03b1_2725_, lean_object* v_00_u03b2_2726_, lean_object* v_self_2727_, lean_object* v_f_2728_){
_start:
{
lean_object* v___f_2730_; lean_object* v___x_2731_; uint8_t v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___f_2730_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_bind___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2730_, 0, v_f_2728_);
v___x_2731_ = lean_unsigned_to_nat(0u);
v___x_2732_ = 0;
v___x_2733_ = lean_apply_1(v_self_2727_, lean_box(0));
v___x_2734_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_2731_, v___x_2732_, v___x_2733_, v___f_2730_);
return v___x_2734_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_bind___boxed(lean_object* v_00_u03b5_2735_, lean_object* v_00_u03b1_2736_, lean_object* v_00_u03b2_2737_, lean_object* v_self_2738_, lean_object* v_f_2739_, lean_object* v_a_2740_){
_start:
{
lean_object* v_res_2741_; 
v_res_2741_ = l_Std_Async_EAsync_bind(v_00_u03b5_2735_, v_00_u03b1_2736_, v_00_u03b2_2737_, v_self_2738_, v_f_2739_);
return v_res_2741_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___redArg(lean_object* v_x_2742_){
_start:
{
lean_object* v_val_2745_; lean_object* v___x_2747_; 
v___x_2747_ = lean_apply_1(v_x_2742_, lean_box(0));
if (lean_ptr_tag(v___x_2747_) == 0)
{
lean_object* v_a_2748_; lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2755_; 
v_a_2748_ = lean_ctor_get(v___x_2747_, 0);
v_isSharedCheck_2755_ = !lean_is_exclusive(v___x_2747_);
if (v_isSharedCheck_2755_ == 0)
{
v___x_2750_ = v___x_2747_;
v_isShared_2751_ = v_isSharedCheck_2755_;
goto v_resetjp_2749_;
}
else
{
lean_inc(v_a_2748_);
lean_dec(v___x_2747_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2755_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v___x_2753_; 
if (v_isShared_2751_ == 0)
{
lean_ctor_set_tag(v___x_2750_, 1);
v___x_2753_ = v___x_2750_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2754_; 
v_reuseFailAlloc_2754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2754_, 0, v_a_2748_);
v___x_2753_ = v_reuseFailAlloc_2754_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
v_val_2745_ = v___x_2753_;
goto v___jp_2744_;
}
}
}
else
{
lean_object* v_a_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2763_; 
v_a_2756_ = lean_ctor_get(v___x_2747_, 0);
v_isSharedCheck_2763_ = !lean_is_exclusive(v___x_2747_);
if (v_isSharedCheck_2763_ == 0)
{
v___x_2758_ = v___x_2747_;
v_isShared_2759_ = v_isSharedCheck_2763_;
goto v_resetjp_2757_;
}
else
{
lean_inc(v_a_2756_);
lean_dec(v___x_2747_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2763_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v___x_2761_; 
if (v_isShared_2759_ == 0)
{
lean_ctor_set_tag(v___x_2758_, 0);
v___x_2761_ = v___x_2758_;
goto v_reusejp_2760_;
}
else
{
lean_object* v_reuseFailAlloc_2762_; 
v_reuseFailAlloc_2762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2762_, 0, v_a_2756_);
v___x_2761_ = v_reuseFailAlloc_2762_;
goto v_reusejp_2760_;
}
v_reusejp_2760_:
{
v_val_2745_ = v___x_2761_;
goto v___jp_2744_;
}
}
}
v___jp_2744_:
{
lean_object* v___x_2746_; 
v___x_2746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2746_, 0, v_val_2745_);
return v___x_2746_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___redArg___boxed(lean_object* v_x_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v_res_2766_; 
v_res_2766_ = l_Std_Async_EAsync_lift___redArg(v_x_2764_);
return v_res_2766_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift(lean_object* v_00_u03b5_2767_, lean_object* v_00_u03b1_2768_, lean_object* v_x_2769_){
_start:
{
lean_object* v_val_2772_; lean_object* v___x_2774_; 
v___x_2774_ = lean_apply_1(v_x_2769_, lean_box(0));
if (lean_ptr_tag(v___x_2774_) == 0)
{
lean_object* v_a_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2782_; 
v_a_2775_ = lean_ctor_get(v___x_2774_, 0);
v_isSharedCheck_2782_ = !lean_is_exclusive(v___x_2774_);
if (v_isSharedCheck_2782_ == 0)
{
v___x_2777_ = v___x_2774_;
v_isShared_2778_ = v_isSharedCheck_2782_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_a_2775_);
lean_dec(v___x_2774_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2782_;
goto v_resetjp_2776_;
}
v_resetjp_2776_:
{
lean_object* v___x_2780_; 
if (v_isShared_2778_ == 0)
{
lean_ctor_set_tag(v___x_2777_, 1);
v___x_2780_ = v___x_2777_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v_a_2775_);
v___x_2780_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
v_val_2772_ = v___x_2780_;
goto v___jp_2771_;
}
}
}
else
{
lean_object* v_a_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2790_; 
v_a_2783_ = lean_ctor_get(v___x_2774_, 0);
v_isSharedCheck_2790_ = !lean_is_exclusive(v___x_2774_);
if (v_isSharedCheck_2790_ == 0)
{
v___x_2785_ = v___x_2774_;
v_isShared_2786_ = v_isSharedCheck_2790_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_a_2783_);
lean_dec(v___x_2774_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2790_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v___x_2788_; 
if (v_isShared_2786_ == 0)
{
lean_ctor_set_tag(v___x_2785_, 0);
v___x_2788_ = v___x_2785_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v_a_2783_);
v___x_2788_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
v_val_2772_ = v___x_2788_;
goto v___jp_2771_;
}
}
}
v___jp_2771_:
{
lean_object* v___x_2773_; 
v___x_2773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2773_, 0, v_val_2772_);
return v___x_2773_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_lift___boxed(lean_object* v_00_u03b5_2791_, lean_object* v_00_u03b1_2792_, lean_object* v_x_2793_, lean_object* v_a_2794_){
_start:
{
lean_object* v_res_2795_; 
v_res_2795_ = l_Std_Async_EAsync_lift(v_00_u03b5_2791_, v_00_u03b1_2792_, v_x_2793_);
return v_res_2795_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___redArg(lean_object* v_self_2796_){
_start:
{
lean_object* v_val_2799_; lean_object* v___x_2817_; 
v___x_2817_ = lean_apply_1(v_self_2796_, lean_box(0));
if (lean_ptr_tag(v___x_2817_) == 0)
{
lean_object* v_a_2818_; lean_object* v___x_2819_; 
v_a_2818_ = lean_ctor_get(v___x_2817_, 0);
lean_inc(v_a_2818_);
lean_dec_ref_known(v___x_2817_, 1);
v___x_2819_ = lean_task_pure(v_a_2818_);
v_val_2799_ = v___x_2819_;
goto v___jp_2798_;
}
else
{
lean_object* v_a_2820_; 
v_a_2820_ = lean_ctor_get(v___x_2817_, 0);
lean_inc_ref(v_a_2820_);
lean_dec_ref_known(v___x_2817_, 1);
v_val_2799_ = v_a_2820_;
goto v___jp_2798_;
}
v___jp_2798_:
{
lean_object* v___x_2800_; 
v___x_2800_ = lean_task_get_own(v_val_2799_);
if (lean_obj_tag(v___x_2800_) == 0)
{
lean_object* v_a_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2808_; 
v_a_2801_ = lean_ctor_get(v___x_2800_, 0);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___x_2800_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2803_ = v___x_2800_;
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_a_2801_);
lean_dec(v___x_2800_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
lean_object* v___x_2806_; 
if (v_isShared_2804_ == 0)
{
lean_ctor_set_tag(v___x_2803_, 1);
v___x_2806_ = v___x_2803_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v_a_2801_);
v___x_2806_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
return v___x_2806_;
}
}
}
else
{
lean_object* v_a_2809_; lean_object* v___x_2811_; uint8_t v_isShared_2812_; uint8_t v_isSharedCheck_2816_; 
v_a_2809_ = lean_ctor_get(v___x_2800_, 0);
v_isSharedCheck_2816_ = !lean_is_exclusive(v___x_2800_);
if (v_isSharedCheck_2816_ == 0)
{
v___x_2811_ = v___x_2800_;
v_isShared_2812_ = v_isSharedCheck_2816_;
goto v_resetjp_2810_;
}
else
{
lean_inc(v_a_2809_);
lean_dec(v___x_2800_);
v___x_2811_ = lean_box(0);
v_isShared_2812_ = v_isSharedCheck_2816_;
goto v_resetjp_2810_;
}
v_resetjp_2810_:
{
lean_object* v___x_2814_; 
if (v_isShared_2812_ == 0)
{
lean_ctor_set_tag(v___x_2811_, 0);
v___x_2814_ = v___x_2811_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2815_; 
v_reuseFailAlloc_2815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2815_, 0, v_a_2809_);
v___x_2814_ = v_reuseFailAlloc_2815_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
return v___x_2814_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___redArg___boxed(lean_object* v_self_2821_, lean_object* v_a_2822_){
_start:
{
lean_object* v_res_2823_; 
v_res_2823_ = l_Std_Async_EAsync_wait___redArg(v_self_2821_);
return v_res_2823_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait(lean_object* v_00_u03b5_2824_, lean_object* v_00_u03b1_2825_, lean_object* v_self_2826_){
_start:
{
lean_object* v_val_2829_; lean_object* v___x_2847_; 
v___x_2847_ = lean_apply_1(v_self_2826_, lean_box(0));
if (lean_ptr_tag(v___x_2847_) == 0)
{
lean_object* v_a_2848_; lean_object* v___x_2849_; 
v_a_2848_ = lean_ctor_get(v___x_2847_, 0);
lean_inc(v_a_2848_);
lean_dec_ref_known(v___x_2847_, 1);
v___x_2849_ = lean_task_pure(v_a_2848_);
v_val_2829_ = v___x_2849_;
goto v___jp_2828_;
}
else
{
lean_object* v_a_2850_; 
v_a_2850_ = lean_ctor_get(v___x_2847_, 0);
lean_inc_ref(v_a_2850_);
lean_dec_ref_known(v___x_2847_, 1);
v_val_2829_ = v_a_2850_;
goto v___jp_2828_;
}
v___jp_2828_:
{
lean_object* v___x_2830_; 
v___x_2830_ = lean_task_get_own(v_val_2829_);
if (lean_obj_tag(v___x_2830_) == 0)
{
lean_object* v_a_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2838_; 
v_a_2831_ = lean_ctor_get(v___x_2830_, 0);
v_isSharedCheck_2838_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2838_ == 0)
{
v___x_2833_ = v___x_2830_;
v_isShared_2834_ = v_isSharedCheck_2838_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_a_2831_);
lean_dec(v___x_2830_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2838_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v___x_2836_; 
if (v_isShared_2834_ == 0)
{
lean_ctor_set_tag(v___x_2833_, 1);
v___x_2836_ = v___x_2833_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v_a_2831_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
}
else
{
lean_object* v_a_2839_; lean_object* v___x_2841_; uint8_t v_isShared_2842_; uint8_t v_isSharedCheck_2846_; 
v_a_2839_ = lean_ctor_get(v___x_2830_, 0);
v_isSharedCheck_2846_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2846_ == 0)
{
v___x_2841_ = v___x_2830_;
v_isShared_2842_ = v_isSharedCheck_2846_;
goto v_resetjp_2840_;
}
else
{
lean_inc(v_a_2839_);
lean_dec(v___x_2830_);
v___x_2841_ = lean_box(0);
v_isShared_2842_ = v_isSharedCheck_2846_;
goto v_resetjp_2840_;
}
v_resetjp_2840_:
{
lean_object* v___x_2844_; 
if (v_isShared_2842_ == 0)
{
lean_ctor_set_tag(v___x_2841_, 0);
v___x_2844_ = v___x_2841_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v_a_2839_);
v___x_2844_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
return v___x_2844_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_wait___boxed(lean_object* v_00_u03b5_2851_, lean_object* v_00_u03b1_2852_, lean_object* v_self_2853_, lean_object* v_a_2854_){
_start:
{
lean_object* v_res_2855_; 
v_res_2855_ = l_Std_Async_EAsync_wait(v_00_u03b5_2851_, v_00_u03b1_2852_, v_self_2853_);
return v_res_2855_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___lam__0(lean_object* v_x_2856_){
_start:
{
if (lean_ptr_tag(v_x_2856_) == 0)
{
lean_object* v_a_2857_; lean_object* v___x_2858_; 
v_a_2857_ = lean_ctor_get(v_x_2856_, 0);
lean_inc(v_a_2857_);
lean_dec_ref_known(v_x_2856_, 1);
v___x_2858_ = lean_task_pure(v_a_2857_);
return v___x_2858_;
}
else
{
lean_object* v_a_2859_; 
v_a_2859_ = lean_ctor_get(v_x_2856_, 0);
lean_inc_ref(v_a_2859_);
lean_dec_ref_known(v_x_2856_, 1);
return v_a_2859_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg(lean_object* v_x_2861_, lean_object* v_prio_2862_){
_start:
{
lean_object* v___f_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; uint8_t v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___f_2864_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2865_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2865_, 0, lean_box(0));
lean_closure_set(v___x_2865_, 1, v_x_2861_);
v___x_2866_ = lean_io_as_task(v___x_2865_, v_prio_2862_);
v___x_2867_ = lean_unsigned_to_nat(0u);
v___x_2868_ = 1;
v___x_2869_ = lean_task_bind(v___x_2866_, v___f_2864_, v___x_2867_, v___x_2868_);
v___x_2870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2870_, 0, v___x_2869_);
return v___x_2870_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___redArg___boxed(lean_object* v_x_2871_, lean_object* v_prio_2872_, lean_object* v_a_2873_){
_start:
{
lean_object* v_res_2874_; 
v_res_2874_ = l_Std_Async_EAsync_asTask___redArg(v_x_2871_, v_prio_2872_);
return v_res_2874_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask(lean_object* v_00_u03b5_2875_, lean_object* v_00_u03b1_2876_, lean_object* v_x_2877_, lean_object* v_prio_2878_){
_start:
{
lean_object* v___f_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; uint8_t v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; 
v___f_2880_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2881_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2881_, 0, lean_box(0));
lean_closure_set(v___x_2881_, 1, v_x_2877_);
v___x_2882_ = lean_io_as_task(v___x_2881_, v_prio_2878_);
v___x_2883_ = lean_unsigned_to_nat(0u);
v___x_2884_ = 1;
v___x_2885_ = lean_task_bind(v___x_2882_, v___f_2880_, v___x_2883_, v___x_2884_);
v___x_2886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2886_, 0, v___x_2885_);
return v___x_2886_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_asTask___boxed(lean_object* v_00_u03b5_2887_, lean_object* v_00_u03b1_2888_, lean_object* v_x_2889_, lean_object* v_prio_2890_, lean_object* v_a_2891_){
_start:
{
lean_object* v_res_2892_; 
v_res_2892_ = l_Std_Async_EAsync_asTask(v_00_u03b5_2887_, v_00_u03b1_2888_, v_x_2889_, v_prio_2890_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___redArg(lean_object* v_x_2893_, lean_object* v_prio_2894_){
_start:
{
lean_object* v___f_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; uint8_t v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___f_2896_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2897_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2897_, 0, lean_box(0));
lean_closure_set(v___x_2897_, 1, v_x_2893_);
v___x_2898_ = lean_io_as_task(v___x_2897_, v_prio_2894_);
v___x_2899_ = lean_unsigned_to_nat(0u);
v___x_2900_ = 1;
v___x_2901_ = lean_task_bind(v___x_2898_, v___f_2896_, v___x_2899_, v___x_2900_);
v___x_2902_ = lean_task_get_own(v___x_2901_);
if (lean_obj_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; lean_object* v___x_2905_; uint8_t v_isShared_2906_; uint8_t v_isSharedCheck_2910_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2910_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2910_ == 0)
{
v___x_2905_ = v___x_2902_;
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
else
{
lean_inc(v_a_2903_);
lean_dec(v___x_2902_);
v___x_2905_ = lean_box(0);
v_isShared_2906_ = v_isSharedCheck_2910_;
goto v_resetjp_2904_;
}
v_resetjp_2904_:
{
lean_object* v___x_2908_; 
if (v_isShared_2906_ == 0)
{
lean_ctor_set_tag(v___x_2905_, 1);
v___x_2908_ = v___x_2905_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_a_2903_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
}
else
{
lean_object* v_a_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2918_; 
v_a_2911_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2918_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2918_ == 0)
{
v___x_2913_ = v___x_2902_;
v_isShared_2914_ = v_isSharedCheck_2918_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_a_2911_);
lean_dec(v___x_2902_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2918_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v___x_2916_; 
if (v_isShared_2914_ == 0)
{
lean_ctor_set_tag(v___x_2913_, 0);
v___x_2916_ = v___x_2913_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v_a_2911_);
v___x_2916_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
return v___x_2916_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___redArg___boxed(lean_object* v_x_2919_, lean_object* v_prio_2920_, lean_object* v_a_2921_){
_start:
{
lean_object* v_res_2922_; 
v_res_2922_ = l_Std_Async_EAsync_block___redArg(v_x_2919_, v_prio_2920_);
return v_res_2922_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block(lean_object* v_00_u03b5_2923_, lean_object* v_00_u03b1_2924_, lean_object* v_x_2925_, lean_object* v_prio_2926_){
_start:
{
lean_object* v___f_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; uint8_t v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; 
v___f_2928_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_2929_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_2929_, 0, lean_box(0));
lean_closure_set(v___x_2929_, 1, v_x_2925_);
v___x_2930_ = lean_io_as_task(v___x_2929_, v_prio_2926_);
v___x_2931_ = lean_unsigned_to_nat(0u);
v___x_2932_ = 1;
v___x_2933_ = lean_task_bind(v___x_2930_, v___f_2928_, v___x_2931_, v___x_2932_);
v___x_2934_ = lean_task_get_own(v___x_2933_);
if (lean_obj_tag(v___x_2934_) == 0)
{
lean_object* v_a_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2942_; 
v_a_2935_ = lean_ctor_get(v___x_2934_, 0);
v_isSharedCheck_2942_ = !lean_is_exclusive(v___x_2934_);
if (v_isSharedCheck_2942_ == 0)
{
v___x_2937_ = v___x_2934_;
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_a_2935_);
lean_dec(v___x_2934_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2940_; 
if (v_isShared_2938_ == 0)
{
lean_ctor_set_tag(v___x_2937_, 1);
v___x_2940_ = v___x_2937_;
goto v_reusejp_2939_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v_a_2935_);
v___x_2940_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2939_;
}
v_reusejp_2939_:
{
return v___x_2940_;
}
}
}
else
{
lean_object* v_a_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2950_; 
v_a_2943_ = lean_ctor_get(v___x_2934_, 0);
v_isSharedCheck_2950_ = !lean_is_exclusive(v___x_2934_);
if (v_isSharedCheck_2950_ == 0)
{
v___x_2945_ = v___x_2934_;
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_a_2943_);
lean_dec(v___x_2934_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2948_; 
if (v_isShared_2946_ == 0)
{
lean_ctor_set_tag(v___x_2945_, 0);
v___x_2948_ = v___x_2945_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v_a_2943_);
v___x_2948_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
return v___x_2948_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_block___boxed(lean_object* v_00_u03b5_2951_, lean_object* v_00_u03b1_2952_, lean_object* v_x_2953_, lean_object* v_prio_2954_, lean_object* v_a_2955_){
_start:
{
lean_object* v_res_2956_; 
v_res_2956_ = l_Std_Async_EAsync_block(v_00_u03b5_2951_, v_00_u03b1_2952_, v_x_2953_, v_prio_2954_);
return v_res_2956_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___redArg(lean_object* v_e_2957_){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2959_, 0, v_e_2957_);
v___x_2960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2959_);
return v___x_2960_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___redArg___boxed(lean_object* v_e_2961_, lean_object* v_a_2962_){
_start:
{
lean_object* v_res_2963_; 
v_res_2963_ = l_Std_Async_EAsync_throw___redArg(v_e_2961_);
return v_res_2963_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw(lean_object* v_00_u03b5_2964_, lean_object* v_00_u03b1_2965_, lean_object* v_e_2966_){
_start:
{
lean_object* v___x_2968_; lean_object* v___x_2969_; 
v___x_2968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2968_, 0, v_e_2966_);
v___x_2969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_throw___boxed(lean_object* v_00_u03b5_2970_, lean_object* v_00_u03b1_2971_, lean_object* v_e_2972_, lean_object* v_a_2973_){
_start:
{
lean_object* v_res_2974_; 
v_res_2974_ = l_Std_Async_EAsync_throw(v_00_u03b5_2970_, v_00_u03b1_2971_, v_e_2972_);
return v_res_2974_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___lam__0(lean_object* v_f_2975_, lean_object* v_x_2976_){
_start:
{
if (lean_ptr_tag(v_x_2976_) == 0)
{
lean_object* v_a_2978_; lean_object* v___x_2979_; 
v_a_2978_ = lean_ctor_get(v_x_2976_, 0);
lean_inc(v_a_2978_);
lean_dec_ref_known(v_x_2976_, 1);
v___x_2979_ = lean_apply_2(v_f_2975_, v_a_2978_, lean_box(0));
return v___x_2979_;
}
else
{
lean_object* v___x_2980_; 
lean_dec_ref(v_f_2975_);
v___x_2980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2980_, 0, v_x_2976_);
return v___x_2980_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed(lean_object* v_f_2981_, lean_object* v_x_2982_, lean_object* v___y_2983_){
_start:
{
lean_object* v_res_2984_; 
v_res_2984_ = l_Std_Async_EAsync_tryCatch___redArg___lam__0(v_f_2981_, v_x_2982_);
return v_res_2984_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg(lean_object* v_x_2985_, lean_object* v_f_2986_, lean_object* v_prio_2987_, uint8_t v_sync_2988_){
_start:
{
lean_object* v___f_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; 
v___f_2990_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2990_, 0, v_f_2986_);
v___x_2991_ = lean_apply_1(v_x_2985_, lean_box(0));
v___x_2992_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_2987_, v_sync_2988_, v___x_2991_, v___f_2990_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___redArg___boxed(lean_object* v_x_2993_, lean_object* v_f_2994_, lean_object* v_prio_2995_, lean_object* v_sync_2996_, lean_object* v_a_2997_){
_start:
{
uint8_t v_sync_boxed_2998_; lean_object* v_res_2999_; 
v_sync_boxed_2998_ = lean_unbox(v_sync_2996_);
v_res_2999_ = l_Std_Async_EAsync_tryCatch___redArg(v_x_2993_, v_f_2994_, v_prio_2995_, v_sync_boxed_2998_);
return v_res_2999_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch(lean_object* v_00_u03b5_3000_, lean_object* v_00_u03b1_3001_, lean_object* v_x_3002_, lean_object* v_f_3003_, lean_object* v_prio_3004_, uint8_t v_sync_3005_){
_start:
{
lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; 
v___f_3007_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3007_, 0, v_f_3003_);
v___x_3008_ = lean_apply_1(v_x_3002_, lean_box(0));
v___x_3009_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_3004_, v_sync_3005_, v___x_3008_, v___f_3007_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryCatch___boxed(lean_object* v_00_u03b5_3010_, lean_object* v_00_u03b1_3011_, lean_object* v_x_3012_, lean_object* v_f_3013_, lean_object* v_prio_3014_, lean_object* v_sync_3015_, lean_object* v_a_3016_){
_start:
{
uint8_t v_sync_boxed_3017_; lean_object* v_res_3018_; 
v_sync_boxed_3017_ = lean_unbox(v_sync_3015_);
v_res_3018_ = l_Std_Async_EAsync_tryCatch(v_00_u03b5_3010_, v_00_u03b1_3011_, v_x_3012_, v_f_3013_, v_prio_3014_, v_sync_boxed_3017_);
return v_res_3018_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0(lean_object* v_a_3019_, lean_object* v_____do__lift_3020_){
_start:
{
if (lean_ptr_tag(v_____do__lift_3020_) == 0)
{
lean_object* v_a_3022_; lean_object* v___x_3024_; uint8_t v_isShared_3025_; uint8_t v_isSharedCheck_3030_; 
lean_dec(v_a_3019_);
v_a_3022_ = lean_ctor_get(v_____do__lift_3020_, 0);
v_isSharedCheck_3030_ = !lean_is_exclusive(v_____do__lift_3020_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_3024_ = v_____do__lift_3020_;
v_isShared_3025_ = v_isSharedCheck_3030_;
goto v_resetjp_3023_;
}
else
{
lean_inc(v_a_3022_);
lean_dec(v_____do__lift_3020_);
v___x_3024_ = lean_box(0);
v_isShared_3025_ = v_isSharedCheck_3030_;
goto v_resetjp_3023_;
}
v_resetjp_3023_:
{
lean_object* v___x_3027_; 
if (v_isShared_3025_ == 0)
{
v___x_3027_ = v___x_3024_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v_a_3022_);
v___x_3027_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
lean_object* v___x_3028_; 
v___x_3028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3028_, 0, v___x_3027_);
return v___x_3028_;
}
}
}
else
{
lean_object* v___x_3032_; uint8_t v_isShared_3033_; uint8_t v_isSharedCheck_3038_; 
v_isSharedCheck_3038_ = !lean_is_exclusive(v_____do__lift_3020_);
if (v_isSharedCheck_3038_ == 0)
{
lean_object* v_unused_3039_; 
v_unused_3039_ = lean_ctor_get(v_____do__lift_3020_, 0);
lean_dec(v_unused_3039_);
v___x_3032_ = v_____do__lift_3020_;
v_isShared_3033_ = v_isSharedCheck_3038_;
goto v_resetjp_3031_;
}
else
{
lean_dec(v_____do__lift_3020_);
v___x_3032_ = lean_box(0);
v_isShared_3033_ = v_isSharedCheck_3038_;
goto v_resetjp_3031_;
}
v_resetjp_3031_:
{
lean_object* v___x_3035_; 
if (v_isShared_3033_ == 0)
{
lean_ctor_set_tag(v___x_3032_, 0);
lean_ctor_set(v___x_3032_, 0, v_a_3019_);
v___x_3035_ = v___x_3032_;
goto v_reusejp_3034_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v_a_3019_);
v___x_3035_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3034_;
}
v_reusejp_3034_:
{
lean_object* v___x_3036_; 
v___x_3036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3035_);
return v___x_3036_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0___boxed(lean_object* v_a_3040_, lean_object* v_____do__lift_3041_, lean_object* v___y_3042_){
_start:
{
lean_object* v_res_3043_; 
v_res_3043_ = l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0(v_a_3040_, v_____do__lift_3041_);
return v_res_3043_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1(lean_object* v_a_3044_, lean_object* v_____do__lift_3045_){
_start:
{
if (lean_ptr_tag(v_____do__lift_3045_) == 0)
{
lean_object* v_a_3047_; lean_object* v___x_3049_; uint8_t v_isShared_3050_; uint8_t v_isSharedCheck_3055_; 
lean_dec(v_a_3044_);
v_a_3047_ = lean_ctor_get(v_____do__lift_3045_, 0);
v_isSharedCheck_3055_ = !lean_is_exclusive(v_____do__lift_3045_);
if (v_isSharedCheck_3055_ == 0)
{
v___x_3049_ = v_____do__lift_3045_;
v_isShared_3050_ = v_isSharedCheck_3055_;
goto v_resetjp_3048_;
}
else
{
lean_inc(v_a_3047_);
lean_dec(v_____do__lift_3045_);
v___x_3049_ = lean_box(0);
v_isShared_3050_ = v_isSharedCheck_3055_;
goto v_resetjp_3048_;
}
v_resetjp_3048_:
{
lean_object* v___x_3052_; 
if (v_isShared_3050_ == 0)
{
v___x_3052_ = v___x_3049_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3054_; 
v_reuseFailAlloc_3054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3054_, 0, v_a_3047_);
v___x_3052_ = v_reuseFailAlloc_3054_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
lean_object* v___x_3053_; 
v___x_3053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3053_, 0, v___x_3052_);
return v___x_3053_;
}
}
}
else
{
lean_object* v_a_3056_; lean_object* v___x_3058_; uint8_t v_isShared_3059_; uint8_t v_isSharedCheck_3065_; 
v_a_3056_ = lean_ctor_get(v_____do__lift_3045_, 0);
v_isSharedCheck_3065_ = !lean_is_exclusive(v_____do__lift_3045_);
if (v_isSharedCheck_3065_ == 0)
{
v___x_3058_ = v_____do__lift_3045_;
v_isShared_3059_ = v_isSharedCheck_3065_;
goto v_resetjp_3057_;
}
else
{
lean_inc(v_a_3056_);
lean_dec(v_____do__lift_3045_);
v___x_3058_ = lean_box(0);
v_isShared_3059_ = v_isSharedCheck_3065_;
goto v_resetjp_3057_;
}
v_resetjp_3057_:
{
lean_object* v___x_3060_; lean_object* v___x_3062_; 
v___x_3060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3060_, 0, v_a_3044_);
lean_ctor_set(v___x_3060_, 1, v_a_3056_);
if (v_isShared_3059_ == 0)
{
lean_ctor_set(v___x_3058_, 0, v___x_3060_);
v___x_3062_ = v___x_3058_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3064_; 
v_reuseFailAlloc_3064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3064_, 0, v___x_3060_);
v___x_3062_ = v_reuseFailAlloc_3064_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
lean_object* v___x_3063_; 
v___x_3063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3062_);
return v___x_3063_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1___boxed(lean_object* v_a_3066_, lean_object* v_____do__lift_3067_, lean_object* v___y_3068_){
_start:
{
lean_object* v_res_3069_; 
v_res_3069_ = l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1(v_a_3066_, v_____do__lift_3067_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2(lean_object* v_f_3070_, lean_object* v_x_3071_){
_start:
{
if (lean_ptr_tag(v_x_3071_) == 0)
{
lean_object* v_a_3073_; lean_object* v___f_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; uint8_t v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; 
v_a_3073_ = lean_ctor_get(v_x_3071_, 0);
lean_inc(v_a_3073_);
lean_dec_ref_known(v_x_3071_, 1);
v___f_3074_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryFinally_x27___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3074_, 0, v_a_3073_);
v___x_3075_ = lean_box(0);
v___x_3076_ = lean_unsigned_to_nat(0u);
v___x_3077_ = 0;
v___x_3078_ = lean_apply_2(v_f_3070_, v___x_3075_, lean_box(0));
v___x_3079_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3076_, v___x_3077_, v___x_3078_, v___f_3074_);
return v___x_3079_;
}
else
{
lean_object* v_a_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3092_; 
v_a_3080_ = lean_ctor_get(v_x_3071_, 0);
v_isSharedCheck_3092_ = !lean_is_exclusive(v_x_3071_);
if (v_isSharedCheck_3092_ == 0)
{
v___x_3082_ = v_x_3071_;
v_isShared_3083_ = v_isSharedCheck_3092_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_a_3080_);
lean_dec(v_x_3071_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3092_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___f_3084_; lean_object* v___x_3086_; 
lean_inc(v_a_3080_);
v___f_3084_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryFinally_x27___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3084_, 0, v_a_3080_);
if (v_isShared_3083_ == 0)
{
v___x_3086_ = v___x_3082_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_a_3080_);
v___x_3086_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
lean_object* v___x_3087_; uint8_t v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; 
v___x_3087_ = lean_unsigned_to_nat(0u);
v___x_3088_ = 0;
v___x_3089_ = lean_apply_2(v_f_3070_, v___x_3086_, lean_box(0));
v___x_3090_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3087_, v___x_3088_, v___x_3089_, v___f_3084_);
return v___x_3090_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2___boxed(lean_object* v_f_3093_, lean_object* v_x_3094_, lean_object* v___y_3095_){
_start:
{
lean_object* v_res_3096_; 
v_res_3096_ = l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2(v_f_3093_, v_x_3094_);
return v_res_3096_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg(lean_object* v_x_3097_, lean_object* v_f_3098_, lean_object* v_prio_3099_, uint8_t v_sync_3100_){
_start:
{
lean_object* v___f_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___f_3102_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryFinally_x27___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_3102_, 0, v_f_3098_);
v___x_3103_ = lean_apply_1(v_x_3097_, lean_box(0));
v___x_3104_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v_prio_3099_, v_sync_3100_, v___x_3103_, v___f_3102_);
return v___x_3104_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___redArg___boxed(lean_object* v_x_3105_, lean_object* v_f_3106_, lean_object* v_prio_3107_, lean_object* v_sync_3108_, lean_object* v_a_3109_){
_start:
{
uint8_t v_sync_boxed_3110_; lean_object* v_res_3111_; 
v_sync_boxed_3110_ = lean_unbox(v_sync_3108_);
v_res_3111_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v_x_3105_, v_f_3106_, v_prio_3107_, v_sync_boxed_3110_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27(lean_object* v_00_u03b5_3112_, lean_object* v_00_u03b1_3113_, lean_object* v_00_u03b2_3114_, lean_object* v_x_3115_, lean_object* v_f_3116_, lean_object* v_prio_3117_, uint8_t v_sync_3118_){
_start:
{
lean_object* v___x_3120_; 
v___x_3120_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v_x_3115_, v_f_3116_, v_prio_3117_, v_sync_3118_);
return v___x_3120_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_tryFinally_x27___boxed(lean_object* v_00_u03b5_3121_, lean_object* v_00_u03b1_3122_, lean_object* v_00_u03b2_3123_, lean_object* v_x_3124_, lean_object* v_f_3125_, lean_object* v_prio_3126_, lean_object* v_sync_3127_, lean_object* v_a_3128_){
_start:
{
uint8_t v_sync_boxed_3129_; lean_object* v_res_3130_; 
v_sync_boxed_3129_ = lean_unbox(v_sync_3127_);
v_res_3130_ = l_Std_Async_EAsync_tryFinally_x27(v_00_u03b5_3121_, v_00_u03b1_3122_, v_00_u03b2_3123_, v_x_3124_, v_f_3125_, v_prio_3126_, v_sync_boxed_3129_);
return v_res_3130_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___redArg(lean_object* v_x_3131_){
_start:
{
lean_object* v___x_3133_; 
v___x_3133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3133_, 0, v_x_3131_);
return v___x_3133_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___redArg___boxed(lean_object* v_x_3134_, lean_object* v_a_3135_){
_start:
{
lean_object* v_res_3136_; 
v_res_3136_ = l_Std_Async_EAsync_await___redArg(v_x_3134_);
return v_res_3136_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await(lean_object* v_00_u03b5_3137_, lean_object* v_00_u03b1_3138_, lean_object* v_x_3139_){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3141_, 0, v_x_3139_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_await___boxed(lean_object* v_00_u03b5_3142_, lean_object* v_00_u03b1_3143_, lean_object* v_x_3144_, lean_object* v_a_3145_){
_start:
{
lean_object* v_res_3146_; 
v_res_3146_ = l_Std_Async_EAsync_await(v_00_u03b5_3142_, v_00_u03b1_3143_, v_x_3144_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___redArg(lean_object* v_self_3147_, lean_object* v_prio_3148_){
_start:
{
lean_object* v___f_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; uint8_t v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___f_3150_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_3151_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3151_, 0, lean_box(0));
lean_closure_set(v___x_3151_, 1, v_self_3147_);
v___x_3152_ = lean_io_as_task(v___x_3151_, v_prio_3148_);
v___x_3153_ = lean_unsigned_to_nat(0u);
v___x_3154_ = 1;
v___x_3155_ = lean_task_bind(v___x_3152_, v___f_3150_, v___x_3153_, v___x_3154_);
v___x_3156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3156_, 0, v___x_3155_);
v___x_3157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___redArg___boxed(lean_object* v_self_3158_, lean_object* v_prio_3159_, lean_object* v_a_3160_){
_start:
{
lean_object* v_res_3161_; 
v_res_3161_ = l_Std_Async_EAsync_async___redArg(v_self_3158_, v_prio_3159_);
return v_res_3161_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async(lean_object* v_00_u03b5_3162_, lean_object* v_00_u03b1_3163_, lean_object* v_self_3164_, lean_object* v_prio_3165_){
_start:
{
lean_object* v___f_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; uint8_t v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___f_3167_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___x_3168_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3168_, 0, lean_box(0));
lean_closure_set(v___x_3168_, 1, v_self_3164_);
v___x_3169_ = lean_io_as_task(v___x_3168_, v_prio_3165_);
v___x_3170_ = lean_unsigned_to_nat(0u);
v___x_3171_ = 1;
v___x_3172_ = lean_task_bind(v___x_3169_, v___f_3167_, v___x_3170_, v___x_3171_);
v___x_3173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3173_, 0, v___x_3172_);
v___x_3174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3174_, 0, v___x_3173_);
return v___x_3174_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_async___boxed(lean_object* v_00_u03b5_3175_, lean_object* v_00_u03b1_3176_, lean_object* v_self_3177_, lean_object* v_prio_3178_, lean_object* v_a_3179_){
_start:
{
lean_object* v_res_3180_; 
v_res_3180_ = l_Std_Async_EAsync_async(v_00_u03b5_3175_, v_00_u03b1_3176_, v_self_3177_, v_prio_3178_);
return v_res_3180_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__0(lean_object* v_00_u03b1_3181_, lean_object* v_00_u03b2_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_){
_start:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; uint8_t v___x_3188_; lean_object* v___x_3189_; lean_object* v___y_3191_; 
lean_inc(v___y_3183_);
v___x_3186_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_3186_, 0, lean_box(0));
lean_closure_set(v___x_3186_, 1, lean_box(0));
lean_closure_set(v___x_3186_, 2, lean_box(0));
lean_closure_set(v___x_3186_, 3, v___y_3183_);
v___x_3187_ = lean_unsigned_to_nat(0u);
v___x_3188_ = 0;
v___x_3189_ = lean_apply_1(v___y_3184_, lean_box(0));
if (lean_ptr_tag(v___x_3189_) == 0)
{
lean_object* v_a_3193_; 
lean_dec_ref(v___x_3186_);
v_a_3193_ = lean_ctor_get(v___x_3189_, 0);
lean_inc(v_a_3193_);
lean_dec_ref_known(v___x_3189_, 1);
if (lean_obj_tag(v_a_3193_) == 0)
{
lean_object* v_a_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3201_; 
lean_dec(v___y_3183_);
v_a_3194_ = lean_ctor_get(v_a_3193_, 0);
v_isSharedCheck_3201_ = !lean_is_exclusive(v_a_3193_);
if (v_isSharedCheck_3201_ == 0)
{
v___x_3196_ = v_a_3193_;
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_a_3194_);
lean_dec(v_a_3193_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v___x_3199_; 
if (v_isShared_3197_ == 0)
{
v___x_3199_ = v___x_3196_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_a_3194_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
v___y_3191_ = v___x_3199_;
goto v___jp_3190_;
}
}
}
else
{
lean_object* v_a_3202_; lean_object* v___x_3204_; uint8_t v_isShared_3205_; uint8_t v_isSharedCheck_3210_; 
v_a_3202_ = lean_ctor_get(v_a_3193_, 0);
v_isSharedCheck_3210_ = !lean_is_exclusive(v_a_3193_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3204_ = v_a_3193_;
v_isShared_3205_ = v_isSharedCheck_3210_;
goto v_resetjp_3203_;
}
else
{
lean_inc(v_a_3202_);
lean_dec(v_a_3193_);
v___x_3204_ = lean_box(0);
v_isShared_3205_ = v_isSharedCheck_3210_;
goto v_resetjp_3203_;
}
v_resetjp_3203_:
{
lean_object* v___x_3206_; lean_object* v___x_3208_; 
v___x_3206_ = lean_apply_1(v___y_3183_, v_a_3202_);
if (v_isShared_3205_ == 0)
{
lean_ctor_set(v___x_3204_, 0, v___x_3206_);
v___x_3208_ = v___x_3204_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v___x_3206_);
v___x_3208_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
v___y_3191_ = v___x_3208_;
goto v___jp_3190_;
}
}
}
}
else
{
lean_object* v_a_3211_; lean_object* v___x_3213_; uint8_t v_isShared_3214_; uint8_t v_isSharedCheck_3219_; 
lean_dec(v___y_3183_);
v_a_3211_ = lean_ctor_get(v___x_3189_, 0);
v_isSharedCheck_3219_ = !lean_is_exclusive(v___x_3189_);
if (v_isSharedCheck_3219_ == 0)
{
v___x_3213_ = v___x_3189_;
v_isShared_3214_ = v_isSharedCheck_3219_;
goto v_resetjp_3212_;
}
else
{
lean_inc(v_a_3211_);
lean_dec(v___x_3189_);
v___x_3213_ = lean_box(0);
v_isShared_3214_ = v_isSharedCheck_3219_;
goto v_resetjp_3212_;
}
v_resetjp_3212_:
{
lean_object* v___x_3215_; lean_object* v___x_3217_; 
v___x_3215_ = lean_task_map(v___x_3186_, v_a_3211_, v___x_3187_, v___x_3188_);
if (v_isShared_3214_ == 0)
{
lean_ctor_set(v___x_3213_, 0, v___x_3215_);
v___x_3217_ = v___x_3213_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v___x_3215_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
}
v___jp_3190_:
{
lean_object* v___x_3192_; 
v___x_3192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3192_, 0, v___y_3191_);
return v___x_3192_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__0___boxed(lean_object* v_00_u03b1_3220_, lean_object* v_00_u03b2_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_){
_start:
{
lean_object* v_res_3225_; 
v_res_3225_ = l_Std_Async_EAsync_instFunctor___redArg___lam__0(v_00_u03b1_3220_, v_00_u03b2_3221_, v___y_3222_, v___y_3223_);
return v_res_3225_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__1(lean_object* v___f_3226_, lean_object* v_00_u03b1_3227_, lean_object* v_00_u03b2_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_){
_start:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = lean_alloc_closure((void*)(l_Function_const___boxed), 4, 3);
lean_closure_set(v___x_3232_, 0, lean_box(0));
lean_closure_set(v___x_3232_, 1, lean_box(0));
lean_closure_set(v___x_3232_, 2, v___y_3229_);
v___x_3233_ = lean_apply_5(v___f_3226_, lean_box(0), lean_box(0), v___x_3232_, v___y_3230_, lean_box(0));
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___lam__1___boxed(lean_object* v___f_3234_, lean_object* v_00_u03b1_3235_, lean_object* v_00_u03b2_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_){
_start:
{
lean_object* v_res_3240_; 
v_res_3240_ = l_Std_Async_EAsync_instFunctor___redArg___lam__1(v___f_3234_, v_00_u03b1_3235_, v_00_u03b2_3236_, v___y_3237_, v___y_3238_);
return v_res_3240_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg(){
_start:
{
lean_object* v___x_3248_; 
v___x_3248_ = ((lean_object*)(l_Std_Async_EAsync_instFunctor___redArg___closed__2));
return v___x_3248_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor___redArg___boxed(lean_object* v___dummy_3249_){
_start:
{
lean_object* v_res_3250_; 
v_res_3250_ = l_Std_Async_EAsync_instFunctor___redArg();
return v_res_3250_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instFunctor___closed__0(void){
_start:
{
lean_object* v___x_3251_; 
v___x_3251_ = l_Std_Async_EAsync_instFunctor___redArg();
return v___x_3251_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instFunctor(lean_object* v_00_u03b5_3252_){
_start:
{
lean_object* v___x_3253_; 
v___x_3253_ = lean_obj_once(&l_Std_Async_EAsync_instFunctor___closed__0, &l_Std_Async_EAsync_instFunctor___closed__0_once, _init_l_Std_Async_EAsync_instFunctor___closed__0);
return v___x_3253_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__0(lean_object* v_00_u03b1_3254_, lean_object* v___y_3255_){
_start:
{
lean_object* v___x_3257_; lean_object* v___x_3258_; 
v___x_3257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3257_, 0, v___y_3255_);
v___x_3258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3258_, 0, v___x_3257_);
return v___x_3258_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__0___boxed(lean_object* v_00_u03b1_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_){
_start:
{
lean_object* v_res_3262_; 
v_res_3262_ = l_Std_Async_EAsync_instMonad___redArg___lam__0(v_00_u03b1_3259_, v___y_3260_);
return v_res_3262_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__1(lean_object* v_x_3263_, lean_object* v_x_3264_){
_start:
{
if (lean_ptr_tag(v_x_3264_) == 0)
{
lean_object* v_a_3266_; lean_object* v___x_3268_; uint8_t v_isShared_3269_; uint8_t v_isSharedCheck_3274_; 
lean_dec_ref(v_x_3263_);
v_a_3266_ = lean_ctor_get(v_x_3264_, 0);
v_isSharedCheck_3274_ = !lean_is_exclusive(v_x_3264_);
if (v_isSharedCheck_3274_ == 0)
{
v___x_3268_ = v_x_3264_;
v_isShared_3269_ = v_isSharedCheck_3274_;
goto v_resetjp_3267_;
}
else
{
lean_inc(v_a_3266_);
lean_dec(v_x_3264_);
v___x_3268_ = lean_box(0);
v_isShared_3269_ = v_isSharedCheck_3274_;
goto v_resetjp_3267_;
}
v_resetjp_3267_:
{
lean_object* v___x_3271_; 
if (v_isShared_3269_ == 0)
{
v___x_3271_ = v___x_3268_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v_a_3266_);
v___x_3271_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
lean_object* v___x_3272_; 
v___x_3272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3272_, 0, v___x_3271_);
return v___x_3272_;
}
}
}
else
{
lean_object* v_a_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; uint8_t v___x_3279_; lean_object* v___x_3280_; lean_object* v___y_3282_; 
v_a_3275_ = lean_ctor_get(v_x_3264_, 0);
lean_inc_n(v_a_3275_, 2);
lean_dec_ref_known(v_x_3264_, 1);
v___x_3276_ = lean_box(0);
v___x_3277_ = lean_alloc_closure((void*)(l_Except_map), 5, 4);
lean_closure_set(v___x_3277_, 0, lean_box(0));
lean_closure_set(v___x_3277_, 1, lean_box(0));
lean_closure_set(v___x_3277_, 2, lean_box(0));
lean_closure_set(v___x_3277_, 3, v_a_3275_);
v___x_3278_ = lean_unsigned_to_nat(0u);
v___x_3279_ = 0;
v___x_3280_ = lean_apply_2(v_x_3263_, v___x_3276_, lean_box(0));
if (lean_ptr_tag(v___x_3280_) == 0)
{
lean_object* v_a_3284_; 
lean_dec_ref(v___x_3277_);
v_a_3284_ = lean_ctor_get(v___x_3280_, 0);
lean_inc(v_a_3284_);
lean_dec_ref_known(v___x_3280_, 1);
if (lean_obj_tag(v_a_3284_) == 0)
{
lean_object* v_a_3285_; lean_object* v___x_3287_; uint8_t v_isShared_3288_; uint8_t v_isSharedCheck_3292_; 
lean_dec(v_a_3275_);
v_a_3285_ = lean_ctor_get(v_a_3284_, 0);
v_isSharedCheck_3292_ = !lean_is_exclusive(v_a_3284_);
if (v_isSharedCheck_3292_ == 0)
{
v___x_3287_ = v_a_3284_;
v_isShared_3288_ = v_isSharedCheck_3292_;
goto v_resetjp_3286_;
}
else
{
lean_inc(v_a_3285_);
lean_dec(v_a_3284_);
v___x_3287_ = lean_box(0);
v_isShared_3288_ = v_isSharedCheck_3292_;
goto v_resetjp_3286_;
}
v_resetjp_3286_:
{
lean_object* v___x_3290_; 
if (v_isShared_3288_ == 0)
{
v___x_3290_ = v___x_3287_;
goto v_reusejp_3289_;
}
else
{
lean_object* v_reuseFailAlloc_3291_; 
v_reuseFailAlloc_3291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3291_, 0, v_a_3285_);
v___x_3290_ = v_reuseFailAlloc_3291_;
goto v_reusejp_3289_;
}
v_reusejp_3289_:
{
v___y_3282_ = v___x_3290_;
goto v___jp_3281_;
}
}
}
else
{
lean_object* v_a_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3301_; 
v_a_3293_ = lean_ctor_get(v_a_3284_, 0);
v_isSharedCheck_3301_ = !lean_is_exclusive(v_a_3284_);
if (v_isSharedCheck_3301_ == 0)
{
v___x_3295_ = v_a_3284_;
v_isShared_3296_ = v_isSharedCheck_3301_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_a_3293_);
lean_dec(v_a_3284_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3301_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3297_; lean_object* v___x_3299_; 
v___x_3297_ = lean_apply_1(v_a_3275_, v_a_3293_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 0, v___x_3297_);
v___x_3299_ = v___x_3295_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3300_; 
v_reuseFailAlloc_3300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3300_, 0, v___x_3297_);
v___x_3299_ = v_reuseFailAlloc_3300_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
v___y_3282_ = v___x_3299_;
goto v___jp_3281_;
}
}
}
}
else
{
lean_object* v_a_3302_; lean_object* v___x_3304_; uint8_t v_isShared_3305_; uint8_t v_isSharedCheck_3310_; 
lean_dec(v_a_3275_);
v_a_3302_ = lean_ctor_get(v___x_3280_, 0);
v_isSharedCheck_3310_ = !lean_is_exclusive(v___x_3280_);
if (v_isSharedCheck_3310_ == 0)
{
v___x_3304_ = v___x_3280_;
v_isShared_3305_ = v_isSharedCheck_3310_;
goto v_resetjp_3303_;
}
else
{
lean_inc(v_a_3302_);
lean_dec(v___x_3280_);
v___x_3304_ = lean_box(0);
v_isShared_3305_ = v_isSharedCheck_3310_;
goto v_resetjp_3303_;
}
v_resetjp_3303_:
{
lean_object* v___x_3306_; lean_object* v___x_3308_; 
v___x_3306_ = lean_task_map(v___x_3277_, v_a_3302_, v___x_3278_, v___x_3279_);
if (v_isShared_3305_ == 0)
{
lean_ctor_set(v___x_3304_, 0, v___x_3306_);
v___x_3308_ = v___x_3304_;
goto v_reusejp_3307_;
}
else
{
lean_object* v_reuseFailAlloc_3309_; 
v_reuseFailAlloc_3309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3309_, 0, v___x_3306_);
v___x_3308_ = v_reuseFailAlloc_3309_;
goto v_reusejp_3307_;
}
v_reusejp_3307_:
{
return v___x_3308_;
}
}
}
v___jp_3281_:
{
lean_object* v___x_3283_; 
v___x_3283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3283_, 0, v___y_3282_);
return v___x_3283_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__1___boxed(lean_object* v_x_3311_, lean_object* v_x_3312_, lean_object* v___y_3313_){
_start:
{
lean_object* v_res_3314_; 
v_res_3314_ = l_Std_Async_EAsync_instMonad___redArg___lam__1(v_x_3311_, v_x_3312_);
return v_res_3314_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__2(lean_object* v_00_u03b1_3315_, lean_object* v_00_u03b2_3316_, lean_object* v_f_3317_, lean_object* v_x_3318_){
_start:
{
lean_object* v___f_3320_; lean_object* v___x_3321_; uint8_t v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; 
v___f_3320_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_3320_, 0, v_x_3318_);
v___x_3321_ = lean_unsigned_to_nat(0u);
v___x_3322_ = 0;
v___x_3323_ = lean_apply_1(v_f_3317_, lean_box(0));
v___x_3324_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3321_, v___x_3322_, v___x_3323_, v___f_3320_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__2___boxed(lean_object* v_00_u03b1_3325_, lean_object* v_00_u03b2_3326_, lean_object* v_f_3327_, lean_object* v_x_3328_, lean_object* v___y_3329_){
_start:
{
lean_object* v_res_3330_; 
v_res_3330_ = l_Std_Async_EAsync_instMonad___redArg___lam__2(v_00_u03b1_3325_, v_00_u03b2_3326_, v_f_3327_, v_x_3328_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__3(lean_object* v___f_3331_, lean_object* v_a_3332_, lean_object* v_x_3333_){
_start:
{
if (lean_ptr_tag(v_x_3333_) == 0)
{
lean_object* v_a_3335_; lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3343_; 
lean_dec(v_a_3332_);
lean_dec_ref(v___f_3331_);
v_a_3335_ = lean_ctor_get(v_x_3333_, 0);
v_isSharedCheck_3343_ = !lean_is_exclusive(v_x_3333_);
if (v_isSharedCheck_3343_ == 0)
{
v___x_3337_ = v_x_3333_;
v_isShared_3338_ = v_isSharedCheck_3343_;
goto v_resetjp_3336_;
}
else
{
lean_inc(v_a_3335_);
lean_dec(v_x_3333_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3343_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
lean_object* v___x_3340_; 
if (v_isShared_3338_ == 0)
{
v___x_3340_ = v___x_3337_;
goto v_reusejp_3339_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v_a_3335_);
v___x_3340_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3339_;
}
v_reusejp_3339_:
{
lean_object* v___x_3341_; 
v___x_3341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3341_, 0, v___x_3340_);
return v___x_3341_;
}
}
}
else
{
lean_object* v___x_3344_; 
lean_dec_ref_known(v_x_3333_, 1);
v___x_3344_ = lean_apply_3(v___f_3331_, lean_box(0), v_a_3332_, lean_box(0));
return v___x_3344_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__3___boxed(lean_object* v___f_3345_, lean_object* v_a_3346_, lean_object* v_x_3347_, lean_object* v___y_3348_){
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l_Std_Async_EAsync_instMonad___redArg___lam__3(v___f_3345_, v_a_3346_, v_x_3347_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__4(lean_object* v___f_3350_, lean_object* v_y_3351_, lean_object* v_x_3352_){
_start:
{
if (lean_ptr_tag(v_x_3352_) == 0)
{
lean_object* v___x_3354_; 
lean_dec_ref(v_y_3351_);
lean_dec_ref(v___f_3350_);
v___x_3354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3354_, 0, v_x_3352_);
return v___x_3354_;
}
else
{
lean_object* v_a_3355_; lean_object* v___f_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; uint8_t v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; 
v_a_3355_ = lean_ctor_get(v_x_3352_, 0);
lean_inc(v_a_3355_);
lean_dec_ref_known(v_x_3352_, 1);
v___f_3356_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__3___boxed), 4, 2);
lean_closure_set(v___f_3356_, 0, v___f_3350_);
lean_closure_set(v___f_3356_, 1, v_a_3355_);
v___x_3357_ = lean_box(0);
v___x_3358_ = lean_unsigned_to_nat(0u);
v___x_3359_ = 0;
v___x_3360_ = lean_apply_2(v_y_3351_, v___x_3357_, lean_box(0));
v___x_3361_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3358_, v___x_3359_, v___x_3360_, v___f_3356_);
return v___x_3361_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__4___boxed(lean_object* v___f_3362_, lean_object* v_y_3363_, lean_object* v_x_3364_, lean_object* v___y_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l_Std_Async_EAsync_instMonad___redArg___lam__4(v___f_3362_, v_y_3363_, v_x_3364_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__5(lean_object* v___f_3367_, lean_object* v_00_u03b1_3368_, lean_object* v_00_u03b2_3369_, lean_object* v_x_3370_, lean_object* v_y_3371_){
_start:
{
lean_object* v___f_3373_; lean_object* v___x_3374_; uint8_t v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___f_3373_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__4___boxed), 4, 2);
lean_closure_set(v___f_3373_, 0, v___f_3367_);
lean_closure_set(v___f_3373_, 1, v_y_3371_);
v___x_3374_ = lean_unsigned_to_nat(0u);
v___x_3375_ = 0;
v___x_3376_ = lean_apply_1(v_x_3370_, lean_box(0));
v___x_3377_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3374_, v___x_3375_, v___x_3376_, v___f_3373_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__5___boxed(lean_object* v___f_3378_, lean_object* v_00_u03b1_3379_, lean_object* v_00_u03b2_3380_, lean_object* v_x_3381_, lean_object* v_y_3382_, lean_object* v___y_3383_){
_start:
{
lean_object* v_res_3384_; 
v_res_3384_ = l_Std_Async_EAsync_instMonad___redArg___lam__5(v___f_3378_, v_00_u03b1_3379_, v_00_u03b2_3380_, v_x_3381_, v_y_3382_);
return v_res_3384_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__6(lean_object* v_y_3385_, lean_object* v_x_3386_){
_start:
{
if (lean_ptr_tag(v_x_3386_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3390_; uint8_t v_isShared_3391_; uint8_t v_isSharedCheck_3396_; 
lean_dec_ref(v_y_3385_);
v_a_3388_ = lean_ctor_get(v_x_3386_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v_x_3386_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3390_ = v_x_3386_;
v_isShared_3391_ = v_isSharedCheck_3396_;
goto v_resetjp_3389_;
}
else
{
lean_inc(v_a_3388_);
lean_dec(v_x_3386_);
v___x_3390_ = lean_box(0);
v_isShared_3391_ = v_isSharedCheck_3396_;
goto v_resetjp_3389_;
}
v_resetjp_3389_:
{
lean_object* v___x_3393_; 
if (v_isShared_3391_ == 0)
{
v___x_3393_ = v___x_3390_;
goto v_reusejp_3392_;
}
else
{
lean_object* v_reuseFailAlloc_3395_; 
v_reuseFailAlloc_3395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3395_, 0, v_a_3388_);
v___x_3393_ = v_reuseFailAlloc_3395_;
goto v_reusejp_3392_;
}
v_reusejp_3392_:
{
lean_object* v___x_3394_; 
v___x_3394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3393_);
return v___x_3394_;
}
}
}
else
{
lean_object* v___x_3397_; lean_object* v___x_3398_; 
lean_dec_ref_known(v_x_3386_, 1);
v___x_3397_ = lean_box(0);
v___x_3398_ = lean_apply_2(v_y_3385_, v___x_3397_, lean_box(0));
return v___x_3398_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__6___boxed(lean_object* v_y_3399_, lean_object* v_x_3400_, lean_object* v___y_3401_){
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l_Std_Async_EAsync_instMonad___redArg___lam__6(v_y_3399_, v_x_3400_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__7(lean_object* v_00_u03b1_3403_, lean_object* v_00_u03b2_3404_, lean_object* v_x_3405_, lean_object* v_y_3406_){
_start:
{
lean_object* v___f_3408_; lean_object* v___x_3409_; uint8_t v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; 
v___f_3408_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instMonad___redArg___lam__6___boxed), 3, 1);
lean_closure_set(v___f_3408_, 0, v_y_3406_);
v___x_3409_ = lean_unsigned_to_nat(0u);
v___x_3410_ = 0;
v___x_3411_ = lean_apply_1(v_x_3405_, lean_box(0));
v___x_3412_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3409_, v___x_3410_, v___x_3411_, v___f_3408_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___lam__7___boxed(lean_object* v_00_u03b1_3413_, lean_object* v_00_u03b2_3414_, lean_object* v_x_3415_, lean_object* v_y_3416_, lean_object* v___y_3417_){
_start:
{
lean_object* v_res_3418_; 
v_res_3418_ = l_Std_Async_EAsync_instMonad___redArg___lam__7(v_00_u03b1_3413_, v_00_u03b2_3414_, v_x_3415_, v_y_3416_);
return v_res_3418_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonad___redArg___closed__4(void){
_start:
{
lean_object* v___f_3424_; lean_object* v___f_3425_; lean_object* v___f_3426_; lean_object* v___f_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; 
v___f_3424_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__3));
v___f_3425_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__2));
v___f_3426_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__1));
v___f_3427_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__0));
v___x_3428_ = lean_obj_once(&l_Std_Async_EAsync_instFunctor___closed__0, &l_Std_Async_EAsync_instFunctor___closed__0_once, _init_l_Std_Async_EAsync_instFunctor___closed__0);
v___x_3429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3429_, 0, v___x_3428_);
lean_ctor_set(v___x_3429_, 1, v___f_3427_);
lean_ctor_set(v___x_3429_, 2, v___f_3426_);
lean_ctor_set(v___x_3429_, 3, v___f_3425_);
lean_ctor_set(v___x_3429_, 4, v___f_3424_);
return v___x_3429_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonad___redArg___closed__6(void){
_start:
{
lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3431_ = ((lean_object*)(l_Std_Async_EAsync_instMonad___redArg___closed__5));
v___x_3432_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___redArg___closed__4, &l_Std_Async_EAsync_instMonad___redArg___closed__4_once, _init_l_Std_Async_EAsync_instMonad___redArg___closed__4);
v___x_3433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3432_);
lean_ctor_set(v___x_3433_, 1, v___x_3431_);
return v___x_3433_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg(){
_start:
{
lean_object* v___x_3435_; 
v___x_3435_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___redArg___closed__6, &l_Std_Async_EAsync_instMonad___redArg___closed__6_once, _init_l_Std_Async_EAsync_instMonad___redArg___closed__6);
return v___x_3435_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad___redArg___boxed(lean_object* v___dummy_3436_){
_start:
{
lean_object* v_res_3437_; 
v_res_3437_ = l_Std_Async_EAsync_instMonad___redArg();
return v_res_3437_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonad___closed__0(void){
_start:
{
lean_object* v___x_3438_; 
v___x_3438_ = l_Std_Async_EAsync_instMonad___redArg();
return v___x_3438_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonad(lean_object* v_00_u03b5_3439_){
_start:
{
lean_object* v___x_3440_; 
v___x_3440_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
return v___x_3440_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO___redArg(){
_start:
{
lean_object* v___x_3443_; 
v___x_3443_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO___redArg___closed__0));
return v___x_3443_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO___redArg___boxed(lean_object* v___dummy_3444_){
_start:
{
lean_object* v_res_3445_; 
v_res_3445_ = l_Std_Async_EAsync_instMonadLiftEIO___redArg();
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO(lean_object* v_00_u03b5_3446_){
_start:
{
lean_object* v___x_3447_; 
v___x_3447_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO___redArg___closed__0));
return v___x_3447_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___lam__1(lean_object* v_00_u03b1_3448_, lean_object* v_x_3449_, lean_object* v_f_3450_){
_start:
{
lean_object* v___f_3452_; lean_object* v___x_3453_; uint8_t v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
v___f_3452_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_tryCatch___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3452_, 0, v_f_3450_);
v___x_3453_ = lean_unsigned_to_nat(0u);
v___x_3454_ = 0;
v___x_3455_ = lean_apply_1(v_x_3449_, lean_box(0));
v___x_3456_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_3453_, v___x_3454_, v___x_3455_, v___f_3452_);
return v___x_3456_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___lam__1___boxed(lean_object* v_00_u03b1_3457_, lean_object* v_x_3458_, lean_object* v_f_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Std_Async_EAsync_instMonadExcept___redArg___lam__1(v_00_u03b1_3457_, v_x_3458_, v_f_3459_);
return v_res_3461_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg(){
_start:
{
lean_object* v___x_3468_; 
v___x_3468_ = ((lean_object*)(l_Std_Async_EAsync_instMonadExcept___redArg___closed__2));
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept___redArg___boxed(lean_object* v___dummy_3469_){
_start:
{
lean_object* v_res_3470_; 
v_res_3470_ = l_Std_Async_EAsync_instMonadExcept___redArg();
return v_res_3470_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadExcept___closed__0(void){
_start:
{
lean_object* v___x_3471_; 
v___x_3471_ = l_Std_Async_EAsync_instMonadExcept___redArg();
return v___x_3471_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExcept(lean_object* v_00_u03b5_3472_){
_start:
{
lean_object* v___x_3473_; 
v___x_3473_ = lean_obj_once(&l_Std_Async_EAsync_instMonadExcept___closed__0, &l_Std_Async_EAsync_instMonadExcept___closed__0_once, _init_l_Std_Async_EAsync_instMonadExcept___closed__0);
return v___x_3473_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf___redArg(){
_start:
{
lean_object* v___x_3478_; 
v___x_3478_ = ((lean_object*)(l_Std_Async_EAsync_instMonadExceptOf___redArg___closed__0));
return v___x_3478_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf___redArg___boxed(lean_object* v___dummy_3479_){
_start:
{
lean_object* v_res_3480_; 
v_res_3480_ = l_Std_Async_EAsync_instMonadExceptOf___redArg();
return v_res_3480_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadExceptOf___closed__0(void){
_start:
{
lean_object* v___x_3481_; 
v___x_3481_ = l_Std_Async_EAsync_instMonadExceptOf___redArg();
return v___x_3481_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadExceptOf(lean_object* v_00_u03b5_3482_){
_start:
{
lean_object* v___x_3483_; 
v___x_3483_ = lean_obj_once(&l_Std_Async_EAsync_instMonadExceptOf___closed__0, &l_Std_Async_EAsync_instMonadExceptOf___closed__0_once, _init_l_Std_Async_EAsync_instMonadExceptOf___closed__0);
return v___x_3483_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0(lean_object* v_00_u03b1_3484_, lean_object* v_00_u03b2_3485_, lean_object* v_x_3486_, lean_object* v_f_3487_){
_start:
{
lean_object* v___x_3489_; uint8_t v___x_3490_; lean_object* v___x_3491_; 
v___x_3489_ = lean_unsigned_to_nat(0u);
v___x_3490_ = 0;
v___x_3491_ = l_Std_Async_EAsync_tryFinally_x27___redArg(v_x_3486_, v_f_3487_, v___x_3489_, v___x_3490_);
return v___x_3491_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___lam__0___boxed(lean_object* v_00_u03b1_3492_, lean_object* v_00_u03b2_3493_, lean_object* v_x_3494_, lean_object* v_f_3495_, lean_object* v___y_3496_){
_start:
{
lean_object* v_res_3497_; 
v_res_3497_ = l_Std_Async_EAsync_instMonadFinally___redArg___lam__0(v_00_u03b1_3492_, v_00_u03b2_3493_, v_x_3494_, v_f_3495_);
return v_res_3497_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg(){
_start:
{
lean_object* v___f_3500_; 
v___f_3500_ = ((lean_object*)(l_Std_Async_EAsync_instMonadFinally___redArg___closed__0));
return v___f_3500_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally___redArg___boxed(lean_object* v___dummy_3501_){
_start:
{
lean_object* v_res_3502_; 
v_res_3502_ = l_Std_Async_EAsync_instMonadFinally___redArg();
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadFinally(lean_object* v_00_u03b5_3503_){
_start:
{
lean_object* v___f_3504_; 
v___f_3504_ = ((lean_object*)(l_Std_Async_EAsync_instMonadFinally___redArg___closed__0));
return v___f_3504_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instOrElse___redArg___closed__0(void){
_start:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
v___x_3505_ = lean_obj_once(&l_Std_Async_EAsync_instMonadExcept___closed__0, &l_Std_Async_EAsync_instMonadExcept___closed__0_once, _init_l_Std_Async_EAsync_instMonadExcept___closed__0);
v___x_3506_ = lean_alloc_closure((void*)(l_MonadExcept_orElse), 6, 4);
lean_closure_set(v___x_3506_, 0, lean_box(0));
lean_closure_set(v___x_3506_, 1, lean_box(0));
lean_closure_set(v___x_3506_, 2, v___x_3505_);
lean_closure_set(v___x_3506_, 3, lean_box(0));
return v___x_3506_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse___redArg(){
_start:
{
lean_object* v___x_3508_; 
v___x_3508_ = lean_obj_once(&l_Std_Async_EAsync_instOrElse___redArg___closed__0, &l_Std_Async_EAsync_instOrElse___redArg___closed__0_once, _init_l_Std_Async_EAsync_instOrElse___redArg___closed__0);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse___redArg___boxed(lean_object* v___dummy_3509_){
_start:
{
lean_object* v_res_3510_; 
v_res_3510_ = l_Std_Async_EAsync_instOrElse___redArg();
return v_res_3510_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instOrElse___closed__0(void){
_start:
{
lean_object* v___x_3511_; 
v___x_3511_ = l_Std_Async_EAsync_instOrElse___redArg();
return v___x_3511_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instOrElse(lean_object* v_00_u03b5_3512_, lean_object* v_00_u03b1_3513_){
_start:
{
lean_object* v___x_3514_; 
v___x_3514_ = lean_obj_once(&l_Std_Async_EAsync_instOrElse___closed__0, &l_Std_Async_EAsync_instOrElse___closed__0_once, _init_l_Std_Async_EAsync_instOrElse___closed__0);
return v___x_3514_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instInhabited___redArg(lean_object* v_inst_3515_){
_start:
{
lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3516_, 0, v_inst_3515_);
v___x_3517_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_pure___boxed), 3, 2);
lean_closure_set(v___x_3517_, 0, lean_box(0));
lean_closure_set(v___x_3517_, 1, v___x_3516_);
v___x_3518_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_mk___boxed), 3, 2);
lean_closure_set(v___x_3518_, 0, lean_box(0));
lean_closure_set(v___x_3518_, 1, v___x_3517_);
return v___x_3518_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instInhabited(lean_object* v_00_u03b5_3519_, lean_object* v_00_u03b1_3520_, lean_object* v_inst_3521_){
_start:
{
lean_object* v___x_3522_; 
v___x_3522_ = l_Std_Async_EAsync_instInhabited___redArg(v_inst_3521_);
return v___x_3522_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0(lean_object* v_00_u03b1_3523_, lean_object* v_t_3524_){
_start:
{
lean_object* v___x_3526_; 
v___x_3526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3526_, 0, v_t_3524_);
return v___x_3526_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0___boxed(lean_object* v_00_u03b1_3527_, lean_object* v_t_3528_, lean_object* v___y_3529_){
_start:
{
lean_object* v_res_3530_; 
v_res_3530_ = l_Std_Async_EAsync_instMonadAwaitETask___redArg___lam__0(v_00_u03b1_3527_, v_t_3528_);
return v_res_3530_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg(){
_start:
{
lean_object* v___f_3533_; 
v___f_3533_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitETask___redArg___closed__0));
return v___f_3533_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask___redArg___boxed(lean_object* v___dummy_3534_){
_start:
{
lean_object* v_res_3535_; 
v_res_3535_ = l_Std_Async_EAsync_instMonadAwaitETask___redArg();
return v_res_3535_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitETask(lean_object* v_00_u03b5_3536_){
_start:
{
lean_object* v___f_3537_; 
v___f_3537_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitETask___redArg___closed__0));
return v___f_3537_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1(lean_object* v___f_3538_, lean_object* v_00_u03b1_3539_, lean_object* v_t_3540_){
_start:
{
lean_object* v___x_3542_; uint8_t v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___x_3542_ = lean_unsigned_to_nat(0u);
v___x_3543_ = 1;
v___x_3544_ = lean_task_map(v___f_3538_, v_t_3540_, v___x_3542_, v___x_3543_);
v___x_3545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3544_);
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1___boxed(lean_object* v___f_3546_, lean_object* v_00_u03b1_3547_, lean_object* v_t_3548_, lean_object* v___y_3549_){
_start:
{
lean_object* v_res_3550_; 
v_res_3550_ = l_Std_Async_EAsync_instMonadAwaitTask___redArg___lam__1(v___f_3546_, v_00_u03b1_3547_, v_t_3548_);
return v_res_3550_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg(){
_start:
{
lean_object* v___f_3554_; 
v___f_3554_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitTask___redArg___closed__0));
return v___f_3554_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask___redArg___boxed(lean_object* v___dummy_3555_){
_start:
{
lean_object* v_res_3556_; 
v_res_3556_ = l_Std_Async_EAsync_instMonadAwaitTask___redArg();
return v_res_3556_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadAwaitTask___closed__0(void){
_start:
{
lean_object* v___x_3557_; 
v___x_3557_ = l_Std_Async_EAsync_instMonadAwaitTask___redArg();
return v___x_3557_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitTask(lean_object* v_00_u03b5_3558_){
_start:
{
lean_object* v___x_3559_; 
v___x_3559_ = lean_obj_once(&l_Std_Async_EAsync_instMonadAwaitTask___closed__0, &l_Std_Async_EAsync_instMonadAwaitTask___closed__0_once, _init_l_Std_Async_EAsync_instMonadAwaitTask___closed__0);
return v___x_3559_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0(lean_object* v_00_u03b1_3560_, lean_object* v_t_3561_){
_start:
{
lean_object* v___x_3563_; 
v___x_3563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3563_, 0, v_t_3561_);
return v___x_3563_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0___boxed(lean_object* v_00_u03b1_3564_, lean_object* v_t_3565_, lean_object* v___y_3566_){
_start:
{
lean_object* v_res_3567_; 
v_res_3567_ = l_Std_Async_EAsync_instMonadAwaitAsyncTaskError___lam__0(v_00_u03b1_3564_, v_t_3565_);
return v_res_3567_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1(lean_object* v___f_3570_, lean_object* v_00_u03b1_3571_, lean_object* v_t_3572_){
_start:
{
lean_object* v___x_3574_; lean_object* v___x_3575_; uint8_t v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; 
v___x_3574_ = l_IO_Promise_result_x21___redArg(v_t_3572_);
v___x_3575_ = lean_unsigned_to_nat(0u);
v___x_3576_ = 1;
v___x_3577_ = lean_task_map(v___f_3570_, v___x_3574_, v___x_3575_, v___x_3576_);
v___x_3578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3578_, 0, v___x_3577_);
return v___x_3578_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1___boxed(lean_object* v___f_3579_, lean_object* v_00_u03b1_3580_, lean_object* v_t_3581_, lean_object* v___y_3582_){
_start:
{
lean_object* v_res_3583_; 
v_res_3583_ = l_Std_Async_EAsync_instMonadAwaitPromise___redArg___lam__1(v___f_3579_, v_00_u03b1_3580_, v_t_3581_);
lean_dec(v_t_3581_);
return v_res_3583_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg(){
_start:
{
lean_object* v___f_3587_; 
v___f_3587_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAwaitPromise___redArg___closed__0));
return v___f_3587_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise___redArg___boxed(lean_object* v___dummy_3588_){
_start:
{
lean_object* v_res_3589_; 
v_res_3589_ = l_Std_Async_EAsync_instMonadAwaitPromise___redArg();
return v_res_3589_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadAwaitPromise___closed__0(void){
_start:
{
lean_object* v___x_3590_; 
v___x_3590_ = l_Std_Async_EAsync_instMonadAwaitPromise___redArg();
return v___x_3590_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAwaitPromise(lean_object* v_00_u03b5_3591_){
_start:
{
lean_object* v___x_3592_; 
v___x_3592_ = lean_obj_once(&l_Std_Async_EAsync_instMonadAwaitPromise___closed__0, &l_Std_Async_EAsync_instMonadAwaitPromise___closed__0_once, _init_l_Std_Async_EAsync_instMonadAwaitPromise___closed__0);
return v___x_3592_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1(lean_object* v___f_3593_, lean_object* v_00_u03b1_3594_, lean_object* v_t_3595_, lean_object* v_prio_3596_){
_start:
{
lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; uint8_t v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; 
v___x_3598_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3598_, 0, lean_box(0));
lean_closure_set(v___x_3598_, 1, v_t_3595_);
v___x_3599_ = lean_io_as_task(v___x_3598_, v_prio_3596_);
v___x_3600_ = lean_unsigned_to_nat(0u);
v___x_3601_ = 1;
v___x_3602_ = lean_task_bind(v___x_3599_, v___f_3593_, v___x_3600_, v___x_3601_);
v___x_3603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3603_, 0, v___x_3602_);
v___x_3604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3604_, 0, v___x_3603_);
return v___x_3604_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1___boxed(lean_object* v___f_3605_, lean_object* v_00_u03b1_3606_, lean_object* v_t_3607_, lean_object* v_prio_3608_, lean_object* v___y_3609_){
_start:
{
lean_object* v_res_3610_; 
v_res_3610_ = l_Std_Async_EAsync_instMonadAsyncETask___redArg___lam__1(v___f_3605_, v_00_u03b1_3606_, v_t_3607_, v_prio_3608_);
return v_res_3610_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg(){
_start:
{
lean_object* v___f_3614_; 
v___f_3614_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncETask___redArg___closed__0));
return v___f_3614_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask___redArg___boxed(lean_object* v___dummy_3615_){
_start:
{
lean_object* v_res_3616_; 
v_res_3616_ = l_Std_Async_EAsync_instMonadAsyncETask___redArg();
return v_res_3616_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadAsyncETask___closed__0(void){
_start:
{
lean_object* v___x_3617_; 
v___x_3617_ = l_Std_Async_EAsync_instMonadAsyncETask___redArg();
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncETask(lean_object* v_00_u03b5_3618_){
_start:
{
lean_object* v___x_3619_; 
v___x_3619_ = lean_obj_once(&l_Std_Async_EAsync_instMonadAsyncETask___closed__0, &l_Std_Async_EAsync_instMonadAsyncETask___closed__0_once, _init_l_Std_Async_EAsync_instMonadAsyncETask___closed__0);
return v___x_3619_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__0(lean_object* v_x_3620_){
_start:
{
if (lean_ptr_tag(v_x_3620_) == 0)
{
lean_object* v_a_3621_; lean_object* v___x_3622_; 
v_a_3621_ = lean_ctor_get(v_x_3620_, 0);
lean_inc(v_a_3621_);
lean_dec_ref_known(v_x_3620_, 1);
v___x_3622_ = lean_task_pure(v_a_3621_);
return v___x_3622_;
}
else
{
lean_object* v_a_3623_; 
v_a_3623_ = lean_ctor_get(v_x_3620_, 0);
lean_inc_ref(v_a_3623_);
lean_dec_ref_known(v_x_3620_, 1);
return v_a_3623_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1(lean_object* v___f_3624_, lean_object* v_00_u03b1_3625_, lean_object* v_t_3626_, lean_object* v_prio_3627_){
_start:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; uint8_t v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3629_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_3629_, 0, lean_box(0));
lean_closure_set(v___x_3629_, 1, v_t_3626_);
v___x_3630_ = lean_io_as_task(v___x_3629_, v_prio_3627_);
v___x_3631_ = lean_unsigned_to_nat(0u);
v___x_3632_ = 1;
v___x_3633_ = lean_task_bind(v___x_3630_, v___f_3624_, v___x_3631_, v___x_3632_);
v___x_3634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3634_, 0, v___x_3633_);
v___x_3635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3635_, 0, v___x_3634_);
return v___x_3635_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1___boxed(lean_object* v___f_3636_, lean_object* v_00_u03b1_3637_, lean_object* v_t_3638_, lean_object* v_prio_3639_, lean_object* v___y_3640_){
_start:
{
lean_object* v_res_3641_; 
v_res_3641_ = l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___lam__1(v___f_3636_, v_00_u03b1_3637_, v_t_3638_, v_prio_3639_);
return v_res_3641_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0(lean_object* v_00_u03b1_3646_, lean_object* v_x_3647_){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; 
v___x_3649_ = lean_apply_1(v_x_3647_, lean_box(0));
v___x_3650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3650_, 0, v___x_3649_);
v___x_3651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3651_, 0, v___x_3650_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0___boxed(lean_object* v_00_u03b1_3652_, lean_object* v_x_3653_, lean_object* v___y_3654_){
_start:
{
lean_object* v_res_3655_; 
v_res_3655_ = l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___lam__0(v_00_u03b1_3652_, v_x_3653_);
return v_res_3655_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg(){
_start:
{
lean_object* v___f_3658_; 
v___f_3658_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___closed__0));
return v___f_3658_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___boxed(lean_object* v___dummy_3659_){
_start:
{
lean_object* v_res_3660_; 
v_res_3660_ = l_Std_Async_EAsync_instMonadLiftBaseIO___redArg();
return v_res_3660_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseIO(lean_object* v_00_u03b5_3661_){
_start:
{
lean_object* v___f_3662_; 
v___f_3662_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftBaseIO___redArg___closed__0));
return v___f_3662_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0(lean_object* v_00_u03b1_3663_, lean_object* v_x_3664_){
_start:
{
lean_object* v_val_3667_; lean_object* v___x_3669_; 
v___x_3669_ = lean_apply_1(v_x_3664_, lean_box(0));
if (lean_ptr_tag(v___x_3669_) == 0)
{
lean_object* v_a_3670_; lean_object* v___x_3672_; uint8_t v_isShared_3673_; uint8_t v_isSharedCheck_3677_; 
v_a_3670_ = lean_ctor_get(v___x_3669_, 0);
v_isSharedCheck_3677_ = !lean_is_exclusive(v___x_3669_);
if (v_isSharedCheck_3677_ == 0)
{
v___x_3672_ = v___x_3669_;
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
else
{
lean_inc(v_a_3670_);
lean_dec(v___x_3669_);
v___x_3672_ = lean_box(0);
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
v_resetjp_3671_:
{
lean_object* v___x_3675_; 
if (v_isShared_3673_ == 0)
{
lean_ctor_set_tag(v___x_3672_, 1);
v___x_3675_ = v___x_3672_;
goto v_reusejp_3674_;
}
else
{
lean_object* v_reuseFailAlloc_3676_; 
v_reuseFailAlloc_3676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3676_, 0, v_a_3670_);
v___x_3675_ = v_reuseFailAlloc_3676_;
goto v_reusejp_3674_;
}
v_reusejp_3674_:
{
v_val_3667_ = v___x_3675_;
goto v___jp_3666_;
}
}
}
else
{
lean_object* v_a_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3685_; 
v_a_3678_ = lean_ctor_get(v___x_3669_, 0);
v_isSharedCheck_3685_ = !lean_is_exclusive(v___x_3669_);
if (v_isSharedCheck_3685_ == 0)
{
v___x_3680_ = v___x_3669_;
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_a_3678_);
lean_dec(v___x_3669_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v___x_3683_; 
if (v_isShared_3681_ == 0)
{
lean_ctor_set_tag(v___x_3680_, 0);
v___x_3683_ = v___x_3680_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v_a_3678_);
v___x_3683_ = v_reuseFailAlloc_3684_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
v_val_3667_ = v___x_3683_;
goto v___jp_3666_;
}
}
}
v___jp_3666_:
{
lean_object* v___x_3668_; 
v___x_3668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3668_, 0, v_val_3667_);
return v___x_3668_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0___boxed(lean_object* v_00_u03b1_3686_, lean_object* v_x_3687_, lean_object* v___y_3688_){
_start:
{
lean_object* v_res_3689_; 
v_res_3689_ = l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___lam__0(v_00_u03b1_3686_, v_x_3687_);
return v_res_3689_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg(){
_start:
{
lean_object* v___f_3692_; 
v___f_3692_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___closed__0));
return v___f_3692_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___boxed(lean_object* v___dummy_3693_){
_start:
{
lean_object* v_res_3694_; 
v_res_3694_ = l_Std_Async_EAsync_instMonadLiftEIO__1___redArg();
return v_res_3694_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftEIO__1(lean_object* v_00_u03b5_3695_){
_start:
{
lean_object* v___f_3696_; 
v___f_3696_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftEIO__1___redArg___closed__0));
return v___f_3696_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1(lean_object* v___f_3697_, lean_object* v_00_u03b1_3698_, lean_object* v_x_3699_){
_start:
{
lean_object* v___x_3701_; uint8_t v___x_3702_; lean_object* v___x_3703_; 
v___x_3701_ = lean_unsigned_to_nat(0u);
v___x_3702_ = 1;
v___x_3703_ = lean_apply_1(v_x_3699_, lean_box(0));
if (lean_ptr_tag(v___x_3703_) == 0)
{
lean_object* v_a_3704_; lean_object* v___x_3706_; uint8_t v_isShared_3707_; uint8_t v_isSharedCheck_3712_; 
lean_dec_ref(v___f_3697_);
v_a_3704_ = lean_ctor_get(v___x_3703_, 0);
v_isSharedCheck_3712_ = !lean_is_exclusive(v___x_3703_);
if (v_isSharedCheck_3712_ == 0)
{
v___x_3706_ = v___x_3703_;
v_isShared_3707_ = v_isSharedCheck_3712_;
goto v_resetjp_3705_;
}
else
{
lean_inc(v_a_3704_);
lean_dec(v___x_3703_);
v___x_3706_ = lean_box(0);
v_isShared_3707_ = v_isSharedCheck_3712_;
goto v_resetjp_3705_;
}
v_resetjp_3705_:
{
lean_object* v___x_3708_; lean_object* v___x_3710_; 
v___x_3708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3708_, 0, v_a_3704_);
if (v_isShared_3707_ == 0)
{
lean_ctor_set(v___x_3706_, 0, v___x_3708_);
v___x_3710_ = v___x_3706_;
goto v_reusejp_3709_;
}
else
{
lean_object* v_reuseFailAlloc_3711_; 
v_reuseFailAlloc_3711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3711_, 0, v___x_3708_);
v___x_3710_ = v_reuseFailAlloc_3711_;
goto v_reusejp_3709_;
}
v_reusejp_3709_:
{
return v___x_3710_;
}
}
}
else
{
lean_object* v_a_3713_; lean_object* v___x_3715_; uint8_t v_isShared_3716_; uint8_t v_isSharedCheck_3721_; 
v_a_3713_ = lean_ctor_get(v___x_3703_, 0);
v_isSharedCheck_3721_ = !lean_is_exclusive(v___x_3703_);
if (v_isSharedCheck_3721_ == 0)
{
v___x_3715_ = v___x_3703_;
v_isShared_3716_ = v_isSharedCheck_3721_;
goto v_resetjp_3714_;
}
else
{
lean_inc(v_a_3713_);
lean_dec(v___x_3703_);
v___x_3715_ = lean_box(0);
v_isShared_3716_ = v_isSharedCheck_3721_;
goto v_resetjp_3714_;
}
v_resetjp_3714_:
{
lean_object* v___x_3717_; lean_object* v___x_3719_; 
v___x_3717_ = lean_task_map(v___f_3697_, v_a_3713_, v___x_3701_, v___x_3702_);
if (v_isShared_3716_ == 0)
{
lean_ctor_set(v___x_3715_, 0, v___x_3717_);
v___x_3719_ = v___x_3715_;
goto v_reusejp_3718_;
}
else
{
lean_object* v_reuseFailAlloc_3720_; 
v_reuseFailAlloc_3720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3720_, 0, v___x_3717_);
v___x_3719_ = v_reuseFailAlloc_3720_;
goto v_reusejp_3718_;
}
v_reusejp_3718_:
{
return v___x_3719_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1___boxed(lean_object* v___f_3722_, lean_object* v_00_u03b1_3723_, lean_object* v_x_3724_, lean_object* v___y_3725_){
_start:
{
lean_object* v_res_3726_; 
v_res_3726_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___lam__1(v___f_3722_, v_00_u03b1_3723_, v_x_3724_);
return v_res_3726_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg(){
_start:
{
lean_object* v___f_3730_; 
v___f_3730_ = ((lean_object*)(l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___closed__0));
return v___f_3730_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg___boxed(lean_object* v___dummy_3731_){
_start:
{
lean_object* v_res_3732_; 
v_res_3732_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v_res_3732_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0(void){
_start:
{
lean_object* v___x_3733_; 
v___x_3733_ = l_Std_Async_EAsync_instMonadLiftBaseAsync___redArg();
return v___x_3733_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instMonadLiftBaseAsync(lean_object* v_00_u03b5_3734_){
_start:
{
lean_object* v___x_3735_; 
v___x_3735_ = lean_obj_once(&l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0, &l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0_once, _init_l_Std_Async_EAsync_instMonadLiftBaseAsync___closed__0);
return v___x_3735_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___redArg___boxed(lean_object* v_next_3736_, lean_object* v_f_3737_, lean_object* v_prio_3738_, lean_object* v_promise_3739_, lean_object* v_c_3740_, lean_object* v_r_3741_, lean_object* v_a_3742_){
_start:
{
lean_object* v_res_3743_; 
v_res_3743_ = l_Std_Async_EAsync_forInCursorAsync___redArg(v_next_3736_, v_f_3737_, v_prio_3738_, v_promise_3739_, v_c_3740_, v_r_3741_);
return v_res_3743_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___redArg(lean_object* v_next_3744_, lean_object* v_f_3745_, lean_object* v_prio_3746_, lean_object* v_promise_3747_, lean_object* v_c_3748_, lean_object* v_r_3749_){
_start:
{
if (lean_ptr_tag(v_r_3749_) == 0)
{
lean_object* v_a_3751_; lean_object* v___x_3753_; uint8_t v_isShared_3754_; uint8_t v_isSharedCheck_3759_; 
lean_dec(v_c_3748_);
lean_dec(v_prio_3746_);
lean_dec_ref(v_f_3745_);
lean_dec_ref(v_next_3744_);
v_a_3751_ = lean_ctor_get(v_r_3749_, 0);
v_isSharedCheck_3759_ = !lean_is_exclusive(v_r_3749_);
if (v_isSharedCheck_3759_ == 0)
{
v___x_3753_ = v_r_3749_;
v_isShared_3754_ = v_isSharedCheck_3759_;
goto v_resetjp_3752_;
}
else
{
lean_inc(v_a_3751_);
lean_dec(v_r_3749_);
v___x_3753_ = lean_box(0);
v_isShared_3754_ = v_isSharedCheck_3759_;
goto v_resetjp_3752_;
}
v_resetjp_3752_:
{
lean_object* v___x_3756_; 
if (v_isShared_3754_ == 0)
{
v___x_3756_ = v___x_3753_;
goto v_reusejp_3755_;
}
else
{
lean_object* v_reuseFailAlloc_3758_; 
v_reuseFailAlloc_3758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3758_, 0, v_a_3751_);
v___x_3756_ = v_reuseFailAlloc_3758_;
goto v_reusejp_3755_;
}
v_reusejp_3755_:
{
lean_object* v___x_3757_; 
v___x_3757_ = lean_io_promise_resolve(v___x_3756_, v_promise_3747_);
lean_dec(v_promise_3747_);
return v___x_3757_;
}
}
}
else
{
lean_object* v_a_3760_; lean_object* v___x_3762_; uint8_t v_isShared_3763_; uint8_t v_isSharedCheck_3788_; 
v_a_3760_ = lean_ctor_get(v_r_3749_, 0);
v_isSharedCheck_3788_ = !lean_is_exclusive(v_r_3749_);
if (v_isSharedCheck_3788_ == 0)
{
v___x_3762_ = v_r_3749_;
v_isShared_3763_ = v_isSharedCheck_3788_;
goto v_resetjp_3761_;
}
else
{
lean_inc(v_a_3760_);
lean_dec(v_r_3749_);
v___x_3762_ = lean_box(0);
v_isShared_3763_ = v_isSharedCheck_3788_;
goto v_resetjp_3761_;
}
v_resetjp_3761_:
{
if (lean_obj_tag(v_a_3760_) == 0)
{
lean_object* v_a_3764_; lean_object* v___x_3766_; 
lean_dec(v_c_3748_);
lean_dec(v_prio_3746_);
lean_dec_ref(v_f_3745_);
lean_dec_ref(v_next_3744_);
v_a_3764_ = lean_ctor_get(v_a_3760_, 0);
lean_inc(v_a_3764_);
lean_dec_ref_known(v_a_3760_, 1);
if (v_isShared_3763_ == 0)
{
lean_ctor_set(v___x_3762_, 0, v_a_3764_);
v___x_3766_ = v___x_3762_;
goto v_reusejp_3765_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v_a_3764_);
v___x_3766_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3765_;
}
v_reusejp_3765_:
{
lean_object* v___x_3767_; 
v___x_3767_ = lean_io_promise_resolve(v___x_3766_, v_promise_3747_);
lean_dec(v_promise_3747_);
return v___x_3767_;
}
}
else
{
lean_object* v_a_3769_; lean_object* v___x_3770_; 
v_a_3769_ = lean_ctor_get(v_a_3760_, 0);
lean_inc(v_a_3769_);
lean_dec_ref_known(v_a_3760_, 1);
lean_inc_ref(v_next_3744_);
v___x_3770_ = lean_apply_1(v_next_3744_, v_c_3748_);
if (!lean_is_scalar(v___x_3770_))
{
lean_object* v_val_3775_; lean_object* v_fst_3776_; lean_object* v_snd_3777_; lean_object* v___x_3778_; 
lean_del_object(v___x_3762_);
v_val_3775_ = lean_ctor_get(v___x_3770_, 0);
lean_inc(v_val_3775_);
lean_dec_ref_known(v___x_3770_, 1);
v_fst_3776_ = lean_ctor_get(v_val_3775_, 0);
lean_inc(v_fst_3776_);
v_snd_3777_ = lean_ctor_get(v_val_3775_, 1);
lean_inc(v_snd_3777_);
lean_dec(v_val_3775_);
lean_inc_ref(v_f_3745_);
v___x_3778_ = lean_apply_3(v_f_3745_, v_fst_3776_, v_a_3769_, lean_box(0));
if (lean_ptr_tag(v___x_3778_) == 0)
{
lean_object* v_a_3779_; 
v_a_3779_ = lean_ctor_get(v___x_3778_, 0);
lean_inc(v_a_3779_);
lean_dec_ref_known(v___x_3778_, 1);
v_c_3748_ = v_snd_3777_;
v_r_3749_ = v_a_3779_;
goto _start;
}
else
{
lean_object* v_a_3781_; uint8_t v___x_3782_; 
v_a_3781_ = lean_ctor_get(v___x_3778_, 0);
lean_inc_ref(v_a_3781_);
lean_dec_ref_known(v___x_3778_, 1);
v___x_3782_ = lean_io_get_task_state(v_a_3781_);
if (v___x_3782_ == 2)
{
lean_object* v___x_3783_; 
v___x_3783_ = lean_task_get_own(v_a_3781_);
v_c_3748_ = v_snd_3777_;
v_r_3749_ = v___x_3783_;
goto _start;
}
else
{
uint8_t v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; 
v___x_3785_ = 0;
lean_inc(v_prio_3746_);
v___x_3786_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___redArg___boxed), 7, 5);
lean_closure_set(v___x_3786_, 0, v_next_3744_);
lean_closure_set(v___x_3786_, 1, v_f_3745_);
lean_closure_set(v___x_3786_, 2, v_prio_3746_);
lean_closure_set(v___x_3786_, 3, v_promise_3747_);
lean_closure_set(v___x_3786_, 4, v_snd_3777_);
v___x_3787_ = l_BaseIO_chainTask___redArg(v_a_3781_, v___x_3786_, v_prio_3746_, v___x_3785_);
return v___x_3787_;
}
}
}
else
{
lean_object* v___x_3772_; 
lean_dec(v_prio_3746_);
lean_dec_ref(v_f_3745_);
lean_dec_ref(v_next_3744_);
if (v_isShared_3763_ == 0)
{
lean_ctor_set(v___x_3762_, 0, v_a_3769_);
v___x_3772_ = v___x_3762_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v_a_3769_);
v___x_3772_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3771_;
}
v_reusejp_3771_:
{
lean_object* v___x_3773_; 
v___x_3773_ = lean_io_promise_resolve(v___x_3772_, v_promise_3747_);
lean_dec(v_promise_3747_);
return v___x_3773_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync(lean_object* v_00_u03b5_3789_, lean_object* v_00_u03c3_3790_, lean_object* v_00_u03b1_3791_, lean_object* v_00_u03b2_3792_, lean_object* v_next_3793_, lean_object* v_f_3794_, lean_object* v_prio_3795_, lean_object* v_promise_3796_, lean_object* v_c_3797_, lean_object* v_r_3798_){
_start:
{
lean_object* v___x_3800_; 
v___x_3800_ = l_Std_Async_EAsync_forInCursorAsync___redArg(v_next_3793_, v_f_3794_, v_prio_3795_, v_promise_3796_, v_c_3797_, v_r_3798_);
return v___x_3800_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorAsync___boxed(lean_object* v_00_u03b5_3801_, lean_object* v_00_u03c3_3802_, lean_object* v_00_u03b1_3803_, lean_object* v_00_u03b2_3804_, lean_object* v_next_3805_, lean_object* v_f_3806_, lean_object* v_prio_3807_, lean_object* v_promise_3808_, lean_object* v_c_3809_, lean_object* v_r_3810_, lean_object* v_a_3811_){
_start:
{
lean_object* v_res_3812_; 
v_res_3812_ = l_Std_Async_EAsync_forInCursorAsync(v_00_u03b5_3801_, v_00_u03c3_3802_, v_00_u03b1_3803_, v_00_u03b2_3804_, v_next_3805_, v_f_3806_, v_prio_3807_, v_promise_3808_, v_c_3809_, v_r_3810_);
return v_res_3812_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___redArg(lean_object* v_next_3813_, lean_object* v_f_3814_, lean_object* v_prio_3815_, lean_object* v_c_3816_, lean_object* v_b_3817_){
_start:
{
lean_object* v_e_3820_; lean_object* v_b_3824_; lean_object* v___x_3827_; 
lean_inc_ref(v_next_3813_);
v___x_3827_ = lean_apply_1(v_next_3813_, v_c_3816_);
if (!lean_is_scalar(v___x_3827_))
{
lean_object* v_val_3830_; lean_object* v_fst_3831_; lean_object* v_snd_3832_; lean_object* v___x_3833_; 
v_val_3830_ = lean_ctor_get(v___x_3827_, 0);
lean_inc(v_val_3830_);
lean_dec_ref_known(v___x_3827_, 1);
v_fst_3831_ = lean_ctor_get(v_val_3830_, 0);
lean_inc(v_fst_3831_);
v_snd_3832_ = lean_ctor_get(v_val_3830_, 1);
lean_inc(v_snd_3832_);
lean_dec(v_val_3830_);
lean_inc_ref(v_f_3814_);
v___x_3833_ = lean_apply_3(v_f_3814_, v_fst_3831_, v_b_3817_, lean_box(0));
if (lean_ptr_tag(v___x_3833_) == 0)
{
lean_object* v_a_3834_; 
v_a_3834_ = lean_ctor_get(v___x_3833_, 0);
lean_inc(v_a_3834_);
lean_dec_ref_known(v___x_3833_, 1);
if (lean_obj_tag(v_a_3834_) == 0)
{
lean_object* v_a_3835_; 
lean_dec(v_snd_3832_);
lean_dec(v_prio_3815_);
lean_dec_ref(v_f_3814_);
lean_dec_ref(v_next_3813_);
v_a_3835_ = lean_ctor_get(v_a_3834_, 0);
lean_inc(v_a_3835_);
lean_dec_ref_known(v_a_3834_, 1);
v_e_3820_ = v_a_3835_;
goto v___jp_3819_;
}
else
{
lean_object* v_a_3836_; 
v_a_3836_ = lean_ctor_get(v_a_3834_, 0);
lean_inc(v_a_3836_);
lean_dec_ref_known(v_a_3834_, 1);
if (lean_obj_tag(v_a_3836_) == 0)
{
lean_object* v_a_3837_; 
lean_dec(v_snd_3832_);
lean_dec(v_prio_3815_);
lean_dec_ref(v_f_3814_);
lean_dec_ref(v_next_3813_);
v_a_3837_ = lean_ctor_get(v_a_3836_, 0);
lean_inc(v_a_3837_);
lean_dec_ref_known(v_a_3836_, 1);
v_b_3824_ = v_a_3837_;
goto v___jp_3823_;
}
else
{
lean_object* v_a_3838_; 
v_a_3838_ = lean_ctor_get(v_a_3836_, 0);
lean_inc(v_a_3838_);
lean_dec_ref_known(v_a_3836_, 1);
v_c_3816_ = v_snd_3832_;
v_b_3817_ = v_a_3838_;
goto _start;
}
}
}
else
{
lean_object* v_a_3840_; lean_object* v___x_3842_; uint8_t v_isShared_3843_; uint8_t v_isSharedCheck_3859_; 
v_a_3840_ = lean_ctor_get(v___x_3833_, 0);
v_isSharedCheck_3859_ = !lean_is_exclusive(v___x_3833_);
if (v_isSharedCheck_3859_ == 0)
{
v___x_3842_ = v___x_3833_;
v_isShared_3843_ = v_isSharedCheck_3859_;
goto v_resetjp_3841_;
}
else
{
lean_inc(v_a_3840_);
lean_dec(v___x_3833_);
v___x_3842_ = lean_box(0);
v_isShared_3843_ = v_isSharedCheck_3859_;
goto v_resetjp_3841_;
}
v_resetjp_3841_:
{
uint8_t v___x_3844_; 
v___x_3844_ = lean_io_get_task_state(v_a_3840_);
if (v___x_3844_ == 2)
{
lean_object* v___x_3845_; 
lean_del_object(v___x_3842_);
v___x_3845_ = lean_task_get_own(v_a_3840_);
if (lean_obj_tag(v___x_3845_) == 0)
{
lean_object* v_a_3846_; 
lean_dec(v_snd_3832_);
lean_dec(v_prio_3815_);
lean_dec_ref(v_f_3814_);
lean_dec_ref(v_next_3813_);
v_a_3846_ = lean_ctor_get(v___x_3845_, 0);
lean_inc(v_a_3846_);
lean_dec_ref_known(v___x_3845_, 1);
v_e_3820_ = v_a_3846_;
goto v___jp_3819_;
}
else
{
lean_object* v_a_3847_; 
v_a_3847_ = lean_ctor_get(v___x_3845_, 0);
lean_inc(v_a_3847_);
lean_dec_ref_known(v___x_3845_, 1);
if (lean_obj_tag(v_a_3847_) == 0)
{
lean_object* v_a_3848_; 
lean_dec(v_snd_3832_);
lean_dec(v_prio_3815_);
lean_dec_ref(v_f_3814_);
lean_dec_ref(v_next_3813_);
v_a_3848_ = lean_ctor_get(v_a_3847_, 0);
lean_inc(v_a_3848_);
lean_dec_ref_known(v_a_3847_, 1);
v_b_3824_ = v_a_3848_;
goto v___jp_3823_;
}
else
{
lean_object* v_a_3849_; 
v_a_3849_ = lean_ctor_get(v_a_3847_, 0);
lean_inc(v_a_3849_);
lean_dec_ref_known(v_a_3847_, 1);
v_c_3816_ = v_snd_3832_;
v_b_3817_ = v_a_3849_;
goto _start;
}
}
}
else
{
uint8_t v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3857_; 
v___x_3851_ = 0;
v___x_3852_ = lean_io_promise_new();
lean_inc(v___x_3852_);
lean_inc(v_prio_3815_);
v___x_3853_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_forInCursorAsync___boxed), 11, 9);
lean_closure_set(v___x_3853_, 0, lean_box(0));
lean_closure_set(v___x_3853_, 1, lean_box(0));
lean_closure_set(v___x_3853_, 2, lean_box(0));
lean_closure_set(v___x_3853_, 3, lean_box(0));
lean_closure_set(v___x_3853_, 4, v_next_3813_);
lean_closure_set(v___x_3853_, 5, v_f_3814_);
lean_closure_set(v___x_3853_, 6, v_prio_3815_);
lean_closure_set(v___x_3853_, 7, v___x_3852_);
lean_closure_set(v___x_3853_, 8, v_snd_3832_);
v___x_3854_ = l_BaseIO_chainTask___redArg(v_a_3840_, v___x_3853_, v_prio_3815_, v___x_3851_);
v___x_3855_ = l_IO_Promise_result_x21___redArg(v___x_3852_);
lean_dec(v___x_3852_);
if (v_isShared_3843_ == 0)
{
lean_ctor_set(v___x_3842_, 0, v___x_3855_);
v___x_3857_ = v___x_3842_;
goto v_reusejp_3856_;
}
else
{
lean_object* v_reuseFailAlloc_3858_; 
v_reuseFailAlloc_3858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3858_, 0, v___x_3855_);
v___x_3857_ = v_reuseFailAlloc_3858_;
goto v_reusejp_3856_;
}
v_reusejp_3856_:
{
return v___x_3857_;
}
}
}
}
}
else
{
lean_object* v___x_3828_; lean_object* v___x_3829_; 
lean_dec(v_prio_3815_);
lean_dec_ref(v_f_3814_);
lean_dec_ref(v_next_3813_);
v___x_3828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3828_, 0, v_b_3817_);
v___x_3829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3829_, 0, v___x_3828_);
return v___x_3829_;
}
v___jp_3819_:
{
lean_object* v___x_3821_; lean_object* v___x_3822_; 
v___x_3821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3821_, 0, v_e_3820_);
v___x_3822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3822_, 0, v___x_3821_);
return v___x_3822_;
}
v___jp_3823_:
{
lean_object* v___x_3825_; lean_object* v___x_3826_; 
v___x_3825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3825_, 0, v_b_3824_);
v___x_3826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3826_, 0, v___x_3825_);
return v___x_3826_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___redArg___boxed(lean_object* v_next_3860_, lean_object* v_f_3861_, lean_object* v_prio_3862_, lean_object* v_c_3863_, lean_object* v_b_3864_, lean_object* v_a_3865_){
_start:
{
lean_object* v_res_3866_; 
v_res_3866_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3860_, v_f_3861_, v_prio_3862_, v_c_3863_, v_b_3864_);
return v_res_3866_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync(lean_object* v_00_u03b5_3867_, lean_object* v_00_u03c3_3868_, lean_object* v_00_u03b1_3869_, lean_object* v_00_u03b2_3870_, lean_object* v_next_3871_, lean_object* v_f_3872_, lean_object* v_prio_3873_, lean_object* v_c_3874_, lean_object* v_b_3875_){
_start:
{
lean_object* v___x_3877_; 
v___x_3877_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3871_, v_f_3872_, v_prio_3873_, v_c_3874_, v_b_3875_);
return v___x_3877_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursorSync___boxed(lean_object* v_00_u03b5_3878_, lean_object* v_00_u03c3_3879_, lean_object* v_00_u03b1_3880_, lean_object* v_00_u03b2_3881_, lean_object* v_next_3882_, lean_object* v_f_3883_, lean_object* v_prio_3884_, lean_object* v_c_3885_, lean_object* v_b_3886_, lean_object* v_a_3887_){
_start:
{
lean_object* v_res_3888_; 
v_res_3888_ = l_Std_Async_EAsync_forInCursorSync(v_00_u03b5_3878_, v_00_u03c3_3879_, v_00_u03b1_3880_, v_00_u03b2_3881_, v_next_3882_, v_f_3883_, v_prio_3884_, v_c_3885_, v_b_3886_);
return v_res_3888_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___redArg(lean_object* v_c_3889_, lean_object* v_next_3890_, lean_object* v_init_3891_, lean_object* v_f_3892_, lean_object* v_prio_3893_){
_start:
{
lean_object* v___x_3895_; 
v___x_3895_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3890_, v_f_3892_, v_prio_3893_, v_c_3889_, v_init_3891_);
return v___x_3895_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___redArg___boxed(lean_object* v_c_3896_, lean_object* v_next_3897_, lean_object* v_init_3898_, lean_object* v_f_3899_, lean_object* v_prio_3900_, lean_object* v_a_3901_){
_start:
{
lean_object* v_res_3902_; 
v_res_3902_ = l_Std_Async_EAsync_forInCursor___redArg(v_c_3896_, v_next_3897_, v_init_3898_, v_f_3899_, v_prio_3900_);
return v_res_3902_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor(lean_object* v_00_u03b5_3903_, lean_object* v_00_u03c3_3904_, lean_object* v_00_u03b1_3905_, lean_object* v_00_u03b2_3906_, lean_object* v_c_3907_, lean_object* v_next_3908_, lean_object* v_init_3909_, lean_object* v_f_3910_, lean_object* v_prio_3911_){
_start:
{
lean_object* v___x_3913_; 
v___x_3913_ = l_Std_Async_EAsync_forInCursorSync___redArg(v_next_3908_, v_f_3910_, v_prio_3911_, v_c_3907_, v_init_3909_);
return v___x_3913_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forInCursor___boxed(lean_object* v_00_u03b5_3914_, lean_object* v_00_u03c3_3915_, lean_object* v_00_u03b1_3916_, lean_object* v_00_u03b2_3917_, lean_object* v_c_3918_, lean_object* v_next_3919_, lean_object* v_init_3920_, lean_object* v_f_3921_, lean_object* v_prio_3922_, lean_object* v_a_3923_){
_start:
{
lean_object* v_res_3924_; 
v_res_3924_ = l_Std_Async_EAsync_forInCursor(v_00_u03b5_3914_, v_00_u03c3_3915_, v_00_u03b1_3916_, v_00_u03b2_3917_, v_c_3918_, v_next_3919_, v_init_3920_, v_f_3921_, v_prio_3922_);
return v_res_3924_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg___lam__0(lean_object* v___x_3925_, lean_object* v_x_3926_){
_start:
{
lean_object* v___x_3927_; lean_object* v___x_3928_; 
v___x_3927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3925_);
lean_ctor_set(v___x_3927_, 1, v___x_3925_);
v___x_3928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3928_, 0, v___x_3927_);
return v___x_3928_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg(lean_object* v_init_3931_, lean_object* v_f_3932_, lean_object* v_prio_3933_){
_start:
{
lean_object* v___x_3935_; lean_object* v___f_3936_; lean_object* v___x_3937_; 
v___x_3935_ = lean_box(0);
v___f_3936_ = ((lean_object*)(l_Std_Async_EAsync_forIn___redArg___closed__0));
v___x_3937_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3936_, v_f_3932_, v_prio_3933_, v___x_3935_, v_init_3931_);
return v___x_3937_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___redArg___boxed(lean_object* v_init_3938_, lean_object* v_f_3939_, lean_object* v_prio_3940_, lean_object* v_a_3941_){
_start:
{
lean_object* v_res_3942_; 
v_res_3942_ = l_Std_Async_EAsync_forIn___redArg(v_init_3938_, v_f_3939_, v_prio_3940_);
return v_res_3942_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn(lean_object* v_00_u03b5_3943_, lean_object* v_00_u03b2_3944_, lean_object* v_init_3945_, lean_object* v_f_3946_, lean_object* v_prio_3947_){
_start:
{
lean_object* v___x_3949_; lean_object* v___f_3950_; lean_object* v___x_3951_; 
v___x_3949_ = lean_box(0);
v___f_3950_ = ((lean_object*)(l_Std_Async_EAsync_forIn___redArg___closed__0));
v___x_3951_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3950_, v_f_3946_, v_prio_3947_, v___x_3949_, v_init_3945_);
return v___x_3951_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_forIn___boxed(lean_object* v_00_u03b5_3952_, lean_object* v_00_u03b2_3953_, lean_object* v_init_3954_, lean_object* v_f_3955_, lean_object* v_prio_3956_, lean_object* v_a_3957_){
_start:
{
lean_object* v_res_3958_; 
v_res_3958_ = l_Std_Async_EAsync_forIn(v_00_u03b5_3952_, v_00_u03b2_3953_, v_init_3954_, v_f_3955_, v_prio_3956_);
return v_res_3958_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1(lean_object* v_00_u03b2_3959_, lean_object* v_x_3960_, lean_object* v_init_3961_, lean_object* v_f_3962_){
_start:
{
lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___f_3966_; lean_object* v___x_3967_; 
v___x_3964_ = lean_unsigned_to_nat(0u);
v___x_3965_ = lean_box(0);
v___f_3966_ = ((lean_object*)(l_Std_Async_EAsync_forIn___redArg___closed__0));
v___x_3967_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3966_, v_f_3962_, v___x_3964_, v___x_3965_, v_init_3961_);
return v___x_3967_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1___boxed(lean_object* v_00_u03b2_3968_, lean_object* v_x_3969_, lean_object* v_init_3970_, lean_object* v_f_3971_, lean_object* v___y_3972_){
_start:
{
lean_object* v_res_3973_; 
v_res_3973_ = l_Std_Async_EAsync_instForInLoopUnit___redArg___lam__1(v_00_u03b2_3968_, v_x_3969_, v_init_3970_, v_f_3971_);
return v_res_3973_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg(){
_start:
{
lean_object* v___f_3976_; 
v___f_3976_ = ((lean_object*)(l_Std_Async_EAsync_instForInLoopUnit___redArg___closed__0));
return v___f_3976_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit___redArg___boxed(lean_object* v___dummy_3977_){
_start:
{
lean_object* v_res_3978_; 
v_res_3978_ = l_Std_Async_EAsync_instForInLoopUnit___redArg();
return v_res_3978_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInLoopUnit(lean_object* v_00_u03b5_3979_){
_start:
{
lean_object* v___f_3980_; 
v___f_3980_ = ((lean_object*)(l_Std_Async_EAsync_instForInLoopUnit___redArg___closed__0));
return v___f_3980_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__0(lean_object* v_x_3981_){
_start:
{
if (!lean_is_scalar(v_x_3981_))
{
lean_object* v_head_3983_; lean_object* v_tail_3984_; lean_object* v___x_3986_; uint8_t v_isShared_3987_; uint8_t v_isSharedCheck_3992_; 
v_head_3983_ = lean_ctor_get(v_x_3981_, 0);
v_tail_3984_ = lean_ctor_get(v_x_3981_, 1);
v_isSharedCheck_3992_ = !lean_is_exclusive(v_x_3981_);
if (v_isSharedCheck_3992_ == 0)
{
v___x_3986_ = v_x_3981_;
v_isShared_3987_ = v_isSharedCheck_3992_;
goto v_resetjp_3985_;
}
else
{
lean_inc(v_tail_3984_);
lean_inc(v_head_3983_);
lean_dec(v_x_3981_);
v___x_3986_ = lean_box(0);
v_isShared_3987_ = v_isSharedCheck_3992_;
goto v_resetjp_3985_;
}
v_resetjp_3985_:
{
lean_object* v___x_3989_; 
if (v_isShared_3987_ == 0)
{
lean_ctor_set_tag(v___x_3986_, 0);
v___x_3989_ = v___x_3986_;
goto v_reusejp_3988_;
}
else
{
lean_object* v_reuseFailAlloc_3991_; 
v_reuseFailAlloc_3991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3991_, 0, v_head_3983_);
lean_ctor_set(v_reuseFailAlloc_3991_, 1, v_tail_3984_);
v___x_3989_ = v_reuseFailAlloc_3991_;
goto v_reusejp_3988_;
}
v_reusejp_3988_:
{
lean_object* v___x_3990_; 
v___x_3990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3989_);
return v___x_3990_;
}
}
}
else
{
lean_object* v___x_3982_; 
v___x_3982_ = lean_box(0);
return v___x_3982_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__1(lean_object* v___f_3993_, lean_object* v_00_u03b2_3994_, lean_object* v_xs_3995_, lean_object* v_init_3996_, lean_object* v_f_3997_){
_start:
{
lean_object* v___x_3999_; lean_object* v___x_4000_; 
v___x_3999_ = lean_unsigned_to_nat(0u);
v___x_4000_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_3993_, v_f_3997_, v___x_3999_, v_xs_3995_, v_init_3996_);
return v___x_4000_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___lam__1___boxed(lean_object* v___f_4001_, lean_object* v_00_u03b2_4002_, lean_object* v_xs_4003_, lean_object* v_init_4004_, lean_object* v_f_4005_, lean_object* v___y_4006_){
_start:
{
lean_object* v_res_4007_; 
v_res_4007_ = l_Std_Async_EAsync_instForInList___redArg___lam__1(v___f_4001_, v_00_u03b2_4002_, v_xs_4003_, v_init_4004_, v_f_4005_);
return v_res_4007_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg(){
_start:
{
lean_object* v___f_4012_; 
v___f_4012_ = ((lean_object*)(l_Std_Async_EAsync_instForInList___redArg___closed__1));
return v___f_4012_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList___redArg___boxed(lean_object* v___dummy_4013_){
_start:
{
lean_object* v_res_4014_; 
v_res_4014_ = l_Std_Async_EAsync_instForInList___redArg();
return v_res_4014_;
}
}
static lean_object* _init_l_Std_Async_EAsync_instForInList___closed__0(void){
_start:
{
lean_object* v___x_4015_; 
v___x_4015_ = l_Std_Async_EAsync_instForInList___redArg();
return v___x_4015_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInList(lean_object* v_00_u03b5_4016_, lean_object* v_00_u03b1_4017_){
_start:
{
lean_object* v___x_4018_; 
v___x_4018_ = lean_obj_once(&l_Std_Async_EAsync_instForInList___closed__0, &l_Std_Async_EAsync_instForInList___closed__0_once, _init_l_Std_Async_EAsync_instForInList___closed__0);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__0(lean_object* v_xs_4019_, lean_object* v_i_4020_){
_start:
{
lean_object* v___x_4021_; uint8_t v___x_4022_; 
v___x_4021_ = lean_array_get_size(v_xs_4019_);
v___x_4022_ = lean_nat_dec_lt(v_i_4020_, v___x_4021_);
if (v___x_4022_ == 0)
{
lean_object* v___x_4023_; 
v___x_4023_ = lean_box(0);
return v___x_4023_;
}
else
{
lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; 
v___x_4024_ = lean_array_fget_borrowed(v_xs_4019_, v_i_4020_);
v___x_4025_ = lean_unsigned_to_nat(1u);
v___x_4026_ = lean_nat_add(v_i_4020_, v___x_4025_);
lean_inc(v___x_4024_);
v___x_4027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4027_, 0, v___x_4024_);
lean_ctor_set(v___x_4027_, 1, v___x_4026_);
v___x_4028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4028_, 0, v___x_4027_);
return v___x_4028_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__0___boxed(lean_object* v_xs_4029_, lean_object* v_i_4030_){
_start:
{
lean_object* v_res_4031_; 
v_res_4031_ = l_Std_Async_EAsync_instForInArray___redArg___lam__0(v_xs_4029_, v_i_4030_);
lean_dec(v_i_4030_);
lean_dec_ref(v_xs_4029_);
return v_res_4031_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__1(lean_object* v_00_u03b2_4032_, lean_object* v_xs_4033_, lean_object* v_init_4034_, lean_object* v_f_4035_){
_start:
{
lean_object* v___f_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; 
v___f_4037_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInArray___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4037_, 0, v_xs_4033_);
v___x_4038_ = lean_unsigned_to_nat(0u);
v___x_4039_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4037_, v_f_4035_, v___x_4038_, v___x_4038_, v_init_4034_);
return v___x_4039_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___lam__1___boxed(lean_object* v_00_u03b2_4040_, lean_object* v_xs_4041_, lean_object* v_init_4042_, lean_object* v_f_4043_, lean_object* v___y_4044_){
_start:
{
lean_object* v_res_4045_; 
v_res_4045_ = l_Std_Async_EAsync_instForInArray___redArg___lam__1(v_00_u03b2_4040_, v_xs_4041_, v_init_4042_, v_f_4043_);
return v_res_4045_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg(){
_start:
{
lean_object* v___f_4048_; 
v___f_4048_ = ((lean_object*)(l_Std_Async_EAsync_instForInArray___redArg___closed__0));
return v___f_4048_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray___redArg___boxed(lean_object* v___dummy_4049_){
_start:
{
lean_object* v_res_4050_; 
v_res_4050_ = l_Std_Async_EAsync_instForInArray___redArg();
return v_res_4050_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInArray(lean_object* v_00_u03b5_4051_, lean_object* v_00_u03b1_4052_){
_start:
{
lean_object* v___f_4053_; 
v___f_4053_ = ((lean_object*)(l_Std_Async_EAsync_instForInArray___redArg___closed__0));
return v___f_4053_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0(lean_object* v_stop_4054_, lean_object* v_step_4055_, lean_object* v_i_4056_){
_start:
{
uint8_t v___x_4057_; 
v___x_4057_ = lean_nat_dec_lt(v_i_4056_, v_stop_4054_);
if (v___x_4057_ == 0)
{
lean_object* v___x_4058_; 
lean_dec(v_i_4056_);
v___x_4058_ = lean_box(0);
return v___x_4058_;
}
else
{
lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
v___x_4059_ = lean_nat_add(v_i_4056_, v_step_4055_);
v___x_4060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4060_, 0, v_i_4056_);
lean_ctor_set(v___x_4060_, 1, v___x_4059_);
v___x_4061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4061_, 0, v___x_4060_);
return v___x_4061_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0___boxed(lean_object* v_stop_4062_, lean_object* v_step_4063_, lean_object* v_i_4064_){
_start:
{
lean_object* v_res_4065_; 
v_res_4065_ = l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0(v_stop_4062_, v_step_4063_, v_i_4064_);
lean_dec(v_step_4063_);
lean_dec(v_stop_4062_);
return v_res_4065_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1(lean_object* v_00_u03b2_4066_, lean_object* v_r_4067_, lean_object* v_init_4068_, lean_object* v_f_4069_){
_start:
{
lean_object* v_start_4071_; lean_object* v_stop_4072_; lean_object* v_step_4073_; lean_object* v___f_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; 
v_start_4071_ = lean_ctor_get(v_r_4067_, 0);
lean_inc(v_start_4071_);
v_stop_4072_ = lean_ctor_get(v_r_4067_, 1);
lean_inc(v_stop_4072_);
v_step_4073_ = lean_ctor_get(v_r_4067_, 2);
lean_inc(v_step_4073_);
lean_dec_ref(v_r_4067_);
v___f_4074_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInRangeNat___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4074_, 0, v_stop_4072_);
lean_closure_set(v___f_4074_, 1, v_step_4073_);
v___x_4075_ = lean_unsigned_to_nat(0u);
v___x_4076_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4074_, v_f_4069_, v___x_4075_, v_start_4071_, v_init_4068_);
return v___x_4076_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1___boxed(lean_object* v_00_u03b2_4077_, lean_object* v_r_4078_, lean_object* v_init_4079_, lean_object* v_f_4080_, lean_object* v___y_4081_){
_start:
{
lean_object* v_res_4082_; 
v_res_4082_ = l_Std_Async_EAsync_instForInRangeNat___redArg___lam__1(v_00_u03b2_4077_, v_r_4078_, v_init_4079_, v_f_4080_);
return v_res_4082_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg(){
_start:
{
lean_object* v___f_4085_; 
v___f_4085_ = ((lean_object*)(l_Std_Async_EAsync_instForInRangeNat___redArg___closed__0));
return v___f_4085_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat___redArg___boxed(lean_object* v___dummy_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l_Std_Async_EAsync_instForInRangeNat___redArg();
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRangeNat(lean_object* v_00_u03b5_4088_){
_start:
{
lean_object* v___f_4089_; 
v___f_4089_ = ((lean_object*)(l_Std_Async_EAsync_instForInRangeNat___redArg___closed__0));
return v___f_4089_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0(lean_object* v_upper_4090_, lean_object* v_i_4091_){
_start:
{
uint8_t v___x_4092_; 
v___x_4092_ = lean_nat_dec_lt(v_i_4091_, v_upper_4090_);
if (v___x_4092_ == 0)
{
lean_object* v___x_4093_; 
lean_dec(v_i_4091_);
v___x_4093_ = lean_box(0);
return v___x_4093_;
}
else
{
lean_object* v___x_4094_; lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; 
v___x_4094_ = lean_unsigned_to_nat(1u);
v___x_4095_ = lean_nat_add(v_i_4091_, v___x_4094_);
v___x_4096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4096_, 0, v_i_4091_);
lean_ctor_set(v___x_4096_, 1, v___x_4095_);
v___x_4097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4097_, 0, v___x_4096_);
return v___x_4097_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0___boxed(lean_object* v_upper_4098_, lean_object* v_i_4099_){
_start:
{
lean_object* v_res_4100_; 
v_res_4100_ = l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0(v_upper_4098_, v_i_4099_);
lean_dec(v_upper_4098_);
return v_res_4100_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1(lean_object* v_00_u03b2_4101_, lean_object* v_r_4102_, lean_object* v_init_4103_, lean_object* v_f_4104_){
_start:
{
lean_object* v_lower_4106_; lean_object* v_upper_4107_; lean_object* v___f_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; 
v_lower_4106_ = lean_ctor_get(v_r_4102_, 0);
lean_inc(v_lower_4106_);
v_upper_4107_ = lean_ctor_get(v_r_4102_, 1);
lean_inc(v_upper_4107_);
lean_dec_ref(v_r_4102_);
v___f_4108_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInRcoNat___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4108_, 0, v_upper_4107_);
v___x_4109_ = lean_unsigned_to_nat(0u);
v___x_4110_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4108_, v_f_4104_, v___x_4109_, v_lower_4106_, v_init_4103_);
return v___x_4110_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1___boxed(lean_object* v_00_u03b2_4111_, lean_object* v_r_4112_, lean_object* v_init_4113_, lean_object* v_f_4114_, lean_object* v___y_4115_){
_start:
{
lean_object* v_res_4116_; 
v_res_4116_ = l_Std_Async_EAsync_instForInRcoNat___redArg___lam__1(v_00_u03b2_4111_, v_r_4112_, v_init_4113_, v_f_4114_);
return v_res_4116_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg(){
_start:
{
lean_object* v___f_4119_; 
v___f_4119_ = ((lean_object*)(l_Std_Async_EAsync_instForInRcoNat___redArg___closed__0));
return v___f_4119_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat___redArg___boxed(lean_object* v___dummy_4120_){
_start:
{
lean_object* v_res_4121_; 
v_res_4121_ = l_Std_Async_EAsync_instForInRcoNat___redArg();
return v_res_4121_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRcoNat(lean_object* v_00_u03b5_4122_){
_start:
{
lean_object* v___f_4123_; 
v___f_4123_ = ((lean_object*)(l_Std_Async_EAsync_instForInRcoNat___redArg___closed__0));
return v___f_4123_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__0(lean_object* v_r_4124_, lean_object* v_i_4125_){
_start:
{
uint8_t v___x_4126_; 
v___x_4126_ = lean_nat_dec_lt(v_i_4125_, v_r_4124_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; 
lean_dec(v_i_4125_);
v___x_4127_ = lean_box(0);
return v___x_4127_;
}
else
{
lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; 
v___x_4128_ = lean_unsigned_to_nat(1u);
v___x_4129_ = lean_nat_add(v_i_4125_, v___x_4128_);
v___x_4130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4130_, 0, v_i_4125_);
lean_ctor_set(v___x_4130_, 1, v___x_4129_);
v___x_4131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4131_, 0, v___x_4130_);
return v___x_4131_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__0___boxed(lean_object* v_r_4132_, lean_object* v_i_4133_){
_start:
{
lean_object* v_res_4134_; 
v_res_4134_ = l_Std_Async_EAsync_instForInRioNat___redArg___lam__0(v_r_4132_, v_i_4133_);
lean_dec(v_r_4132_);
return v_res_4134_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__1(lean_object* v_00_u03b2_4135_, lean_object* v_r_4136_, lean_object* v_init_4137_, lean_object* v_f_4138_){
_start:
{
lean_object* v___f_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
v___f_4140_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_instForInRioNat___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4140_, 0, v_r_4136_);
v___x_4141_ = lean_unsigned_to_nat(0u);
v___x_4142_ = l_Std_Async_EAsync_forInCursorSync___redArg(v___f_4140_, v_f_4138_, v___x_4141_, v___x_4141_, v_init_4137_);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___lam__1___boxed(lean_object* v_00_u03b2_4143_, lean_object* v_r_4144_, lean_object* v_init_4145_, lean_object* v_f_4146_, lean_object* v___y_4147_){
_start:
{
lean_object* v_res_4148_; 
v_res_4148_ = l_Std_Async_EAsync_instForInRioNat___redArg___lam__1(v_00_u03b2_4143_, v_r_4144_, v_init_4145_, v_f_4146_);
return v_res_4148_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg(){
_start:
{
lean_object* v___f_4151_; 
v___f_4151_ = ((lean_object*)(l_Std_Async_EAsync_instForInRioNat___redArg___closed__0));
return v___f_4151_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat___redArg___boxed(lean_object* v___dummy_4152_){
_start:
{
lean_object* v_res_4153_; 
v_res_4153_ = l_Std_Async_EAsync_instForInRioNat___redArg();
return v_res_4153_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_instForInRioNat(lean_object* v_00_u03b5_4154_){
_start:
{
lean_object* v___f_4155_; 
v___f_4155_ = ((lean_object*)(l_Std_Async_EAsync_instForInRioNat___redArg___closed__0));
return v___f_4155_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___redArg(lean_object* v_except_4156_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4158_, 0, v_except_4156_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___redArg___boxed(lean_object* v_except_4159_, lean_object* v_a_4160_){
_start:
{
lean_object* v_res_4161_; 
v_res_4161_ = l_Std_Async_EAsync_ofExcept___redArg(v_except_4159_);
return v_res_4161_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept(lean_object* v_00_u03b5_4162_, lean_object* v_00_u03b1_4163_, lean_object* v_except_4164_){
_start:
{
lean_object* v___x_4166_; 
v___x_4166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4166_, 0, v_except_4164_);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_ofExcept___boxed(lean_object* v_00_u03b5_4167_, lean_object* v_00_u03b1_4168_, lean_object* v_except_4169_, lean_object* v_a_4170_){
_start:
{
lean_object* v_res_4171_; 
v_res_4171_ = l_Std_Async_EAsync_ofExcept(v_00_u03b5_4167_, v_00_u03b1_4168_, v_except_4169_);
return v_res_4171_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__1(lean_object* v_a_4172_, lean_object* v_x_4173_){
_start:
{
if (lean_ptr_tag(v_x_4173_) == 0)
{
lean_object* v_a_4175_; lean_object* v___x_4177_; uint8_t v_isShared_4178_; uint8_t v_isSharedCheck_4183_; 
lean_dec(v_a_4172_);
v_a_4175_ = lean_ctor_get(v_x_4173_, 0);
v_isSharedCheck_4183_ = !lean_is_exclusive(v_x_4173_);
if (v_isSharedCheck_4183_ == 0)
{
v___x_4177_ = v_x_4173_;
v_isShared_4178_ = v_isSharedCheck_4183_;
goto v_resetjp_4176_;
}
else
{
lean_inc(v_a_4175_);
lean_dec(v_x_4173_);
v___x_4177_ = lean_box(0);
v_isShared_4178_ = v_isSharedCheck_4183_;
goto v_resetjp_4176_;
}
v_resetjp_4176_:
{
lean_object* v___x_4180_; 
if (v_isShared_4178_ == 0)
{
v___x_4180_ = v___x_4177_;
goto v_reusejp_4179_;
}
else
{
lean_object* v_reuseFailAlloc_4182_; 
v_reuseFailAlloc_4182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4182_, 0, v_a_4175_);
v___x_4180_ = v_reuseFailAlloc_4182_;
goto v_reusejp_4179_;
}
v_reusejp_4179_:
{
lean_object* v___x_4181_; 
v___x_4181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4181_, 0, v___x_4180_);
return v___x_4181_;
}
}
}
else
{
lean_object* v_a_4184_; lean_object* v___x_4186_; uint8_t v_isShared_4187_; uint8_t v_isSharedCheck_4193_; 
v_a_4184_ = lean_ctor_get(v_x_4173_, 0);
v_isSharedCheck_4193_ = !lean_is_exclusive(v_x_4173_);
if (v_isSharedCheck_4193_ == 0)
{
v___x_4186_ = v_x_4173_;
v_isShared_4187_ = v_isSharedCheck_4193_;
goto v_resetjp_4185_;
}
else
{
lean_inc(v_a_4184_);
lean_dec(v_x_4173_);
v___x_4186_ = lean_box(0);
v_isShared_4187_ = v_isSharedCheck_4193_;
goto v_resetjp_4185_;
}
v_resetjp_4185_:
{
lean_object* v___x_4188_; lean_object* v___x_4190_; 
v___x_4188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4188_, 0, v_a_4172_);
lean_ctor_set(v___x_4188_, 1, v_a_4184_);
if (v_isShared_4187_ == 0)
{
lean_ctor_set(v___x_4186_, 0, v___x_4188_);
v___x_4190_ = v___x_4186_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4192_; 
v_reuseFailAlloc_4192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4192_, 0, v___x_4188_);
v___x_4190_ = v_reuseFailAlloc_4192_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
lean_object* v___x_4191_; 
v___x_4191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4190_);
return v___x_4191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__1___boxed(lean_object* v_a_4194_, lean_object* v_x_4195_, lean_object* v___y_4196_){
_start:
{
lean_object* v_res_4197_; 
v_res_4197_ = l_Std_Async_EAsync_concurrently___redArg___lam__1(v_a_4194_, v_x_4195_);
return v_res_4197_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__0(lean_object* v_a_4198_, lean_object* v_x_4199_){
_start:
{
if (lean_ptr_tag(v_x_4199_) == 0)
{
lean_object* v_a_4201_; lean_object* v___x_4203_; uint8_t v_isShared_4204_; uint8_t v_isSharedCheck_4209_; 
lean_dec_ref(v_a_4198_);
v_a_4201_ = lean_ctor_get(v_x_4199_, 0);
v_isSharedCheck_4209_ = !lean_is_exclusive(v_x_4199_);
if (v_isSharedCheck_4209_ == 0)
{
v___x_4203_ = v_x_4199_;
v_isShared_4204_ = v_isSharedCheck_4209_;
goto v_resetjp_4202_;
}
else
{
lean_inc(v_a_4201_);
lean_dec(v_x_4199_);
v___x_4203_ = lean_box(0);
v_isShared_4204_ = v_isSharedCheck_4209_;
goto v_resetjp_4202_;
}
v_resetjp_4202_:
{
lean_object* v___x_4206_; 
if (v_isShared_4204_ == 0)
{
v___x_4206_ = v___x_4203_;
goto v_reusejp_4205_;
}
else
{
lean_object* v_reuseFailAlloc_4208_; 
v_reuseFailAlloc_4208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4208_, 0, v_a_4201_);
v___x_4206_ = v_reuseFailAlloc_4208_;
goto v_reusejp_4205_;
}
v_reusejp_4205_:
{
lean_object* v___x_4207_; 
v___x_4207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4207_, 0, v___x_4206_);
return v___x_4207_;
}
}
}
else
{
lean_object* v_a_4210_; lean_object* v___f_4211_; lean_object* v___x_4212_; uint8_t v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; 
v_a_4210_ = lean_ctor_get(v_x_4199_, 0);
lean_inc(v_a_4210_);
lean_dec_ref_known(v_x_4199_, 1);
v___f_4211_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_4211_, 0, v_a_4210_);
v___x_4212_ = lean_unsigned_to_nat(0u);
v___x_4213_ = 0;
v___x_4214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4214_, 0, v_a_4198_);
v___x_4215_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4212_, v___x_4213_, v___x_4214_, v___f_4211_);
return v___x_4215_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__0___boxed(lean_object* v_a_4216_, lean_object* v_x_4217_, lean_object* v___y_4218_){
_start:
{
lean_object* v_res_4219_; 
v_res_4219_ = l_Std_Async_EAsync_concurrently___redArg___lam__0(v_a_4216_, v_x_4217_);
return v_res_4219_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__2(lean_object* v_a_4220_, lean_object* v_x_4221_){
_start:
{
if (lean_ptr_tag(v_x_4221_) == 0)
{
lean_object* v_a_4223_; lean_object* v___x_4225_; uint8_t v_isShared_4226_; uint8_t v_isSharedCheck_4231_; 
lean_dec_ref(v_a_4220_);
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
lean_object* v_a_4232_; lean_object* v___f_4233_; lean_object* v___x_4234_; uint8_t v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; 
v_a_4232_ = lean_ctor_get(v_x_4221_, 0);
lean_inc(v_a_4232_);
lean_dec_ref_known(v_x_4221_, 1);
v___f_4233_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4233_, 0, v_a_4232_);
v___x_4234_ = lean_unsigned_to_nat(0u);
v___x_4235_ = 0;
v___x_4236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4236_, 0, v_a_4220_);
v___x_4237_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4234_, v___x_4235_, v___x_4236_, v___f_4233_);
return v___x_4237_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__2___boxed(lean_object* v_a_4238_, lean_object* v_x_4239_, lean_object* v___y_4240_){
_start:
{
lean_object* v_res_4241_; 
v_res_4241_ = l_Std_Async_EAsync_concurrently___redArg___lam__2(v_a_4238_, v_x_4239_);
return v_res_4241_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__3(lean_object* v_y_4242_, lean_object* v_prio_4243_, lean_object* v___f_4244_, lean_object* v_x_4245_){
_start:
{
if (lean_ptr_tag(v_x_4245_) == 0)
{
lean_object* v_a_4247_; lean_object* v___x_4249_; uint8_t v_isShared_4250_; uint8_t v_isSharedCheck_4255_; 
lean_dec_ref(v___f_4244_);
lean_dec(v_prio_4243_);
lean_dec_ref(v_y_4242_);
v_a_4247_ = lean_ctor_get(v_x_4245_, 0);
v_isSharedCheck_4255_ = !lean_is_exclusive(v_x_4245_);
if (v_isSharedCheck_4255_ == 0)
{
v___x_4249_ = v_x_4245_;
v_isShared_4250_ = v_isSharedCheck_4255_;
goto v_resetjp_4248_;
}
else
{
lean_inc(v_a_4247_);
lean_dec(v_x_4245_);
v___x_4249_ = lean_box(0);
v_isShared_4250_ = v_isSharedCheck_4255_;
goto v_resetjp_4248_;
}
v_resetjp_4248_:
{
lean_object* v___x_4252_; 
if (v_isShared_4250_ == 0)
{
v___x_4252_ = v___x_4249_;
goto v_reusejp_4251_;
}
else
{
lean_object* v_reuseFailAlloc_4254_; 
v_reuseFailAlloc_4254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4254_, 0, v_a_4247_);
v___x_4252_ = v_reuseFailAlloc_4254_;
goto v_reusejp_4251_;
}
v_reusejp_4251_:
{
lean_object* v___x_4253_; 
v___x_4253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4253_, 0, v___x_4252_);
return v___x_4253_;
}
}
}
else
{
lean_object* v_a_4256_; lean_object* v___x_4258_; uint8_t v_isShared_4259_; uint8_t v_isSharedCheck_4272_; 
v_a_4256_ = lean_ctor_get(v_x_4245_, 0);
v_isSharedCheck_4272_ = !lean_is_exclusive(v_x_4245_);
if (v_isSharedCheck_4272_ == 0)
{
v___x_4258_ = v_x_4245_;
v_isShared_4259_ = v_isSharedCheck_4272_;
goto v_resetjp_4257_;
}
else
{
lean_inc(v_a_4256_);
lean_dec(v_x_4245_);
v___x_4258_ = lean_box(0);
v_isShared_4259_ = v_isSharedCheck_4272_;
goto v_resetjp_4257_;
}
v_resetjp_4257_:
{
lean_object* v___f_4260_; lean_object* v___x_4261_; uint8_t v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; uint8_t v___x_4265_; lean_object* v___x_4266_; lean_object* v___x_4268_; 
v___f_4260_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_4260_, 0, v_a_4256_);
v___x_4261_ = lean_unsigned_to_nat(0u);
v___x_4262_ = 0;
v___x_4263_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4263_, 0, lean_box(0));
lean_closure_set(v___x_4263_, 1, v_y_4242_);
v___x_4264_ = lean_io_as_task(v___x_4263_, v_prio_4243_);
v___x_4265_ = 1;
v___x_4266_ = lean_task_bind(v___x_4264_, v___f_4244_, v___x_4261_, v___x_4265_);
if (v_isShared_4259_ == 0)
{
lean_ctor_set(v___x_4258_, 0, v___x_4266_);
v___x_4268_ = v___x_4258_;
goto v_reusejp_4267_;
}
else
{
lean_object* v_reuseFailAlloc_4271_; 
v_reuseFailAlloc_4271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4271_, 0, v___x_4266_);
v___x_4268_ = v_reuseFailAlloc_4271_;
goto v_reusejp_4267_;
}
v_reusejp_4267_:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; 
v___x_4269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4269_, 0, v___x_4268_);
v___x_4270_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4261_, v___x_4262_, v___x_4269_, v___f_4260_);
return v___x_4270_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___lam__3___boxed(lean_object* v_y_4273_, lean_object* v_prio_4274_, lean_object* v___f_4275_, lean_object* v_x_4276_, lean_object* v___y_4277_){
_start:
{
lean_object* v_res_4278_; 
v_res_4278_ = l_Std_Async_EAsync_concurrently___redArg___lam__3(v_y_4273_, v_prio_4274_, v___f_4275_, v_x_4276_);
return v_res_4278_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg(lean_object* v_x_4279_, lean_object* v_y_4280_, lean_object* v_prio_4281_){
_start:
{
lean_object* v___f_4283_; lean_object* v___f_4284_; lean_object* v___x_4285_; uint8_t v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; uint8_t v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; 
v___f_4283_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
lean_inc(v_prio_4281_);
v___f_4284_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_4284_, 0, v_y_4280_);
lean_closure_set(v___f_4284_, 1, v_prio_4281_);
lean_closure_set(v___f_4284_, 2, v___f_4283_);
v___x_4285_ = lean_unsigned_to_nat(0u);
v___x_4286_ = 0;
v___x_4287_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4287_, 0, lean_box(0));
lean_closure_set(v___x_4287_, 1, v_x_4279_);
v___x_4288_ = lean_io_as_task(v___x_4287_, v_prio_4281_);
v___x_4289_ = 1;
v___x_4290_ = lean_task_bind(v___x_4288_, v___f_4283_, v___x_4285_, v___x_4289_);
v___x_4291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4291_, 0, v___x_4290_);
v___x_4292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4291_);
v___x_4293_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4285_, v___x_4286_, v___x_4292_, v___f_4284_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___redArg___boxed(lean_object* v_x_4294_, lean_object* v_y_4295_, lean_object* v_prio_4296_, lean_object* v_a_4297_){
_start:
{
lean_object* v_res_4298_; 
v_res_4298_ = l_Std_Async_EAsync_concurrently___redArg(v_x_4294_, v_y_4295_, v_prio_4296_);
return v_res_4298_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently(lean_object* v_00_u03b5_4299_, lean_object* v_00_u03b1_4300_, lean_object* v_00_u03b2_4301_, lean_object* v_x_4302_, lean_object* v_y_4303_, lean_object* v_prio_4304_){
_start:
{
lean_object* v___f_4306_; lean_object* v___f_4307_; lean_object* v___x_4308_; uint8_t v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; uint8_t v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; 
v___f_4306_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
lean_inc(v_prio_4304_);
v___f_4307_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_4307_, 0, v_y_4303_);
lean_closure_set(v___f_4307_, 1, v_prio_4304_);
lean_closure_set(v___f_4307_, 2, v___f_4306_);
v___x_4308_ = lean_unsigned_to_nat(0u);
v___x_4309_ = 0;
v___x_4310_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4310_, 0, lean_box(0));
lean_closure_set(v___x_4310_, 1, v_x_4302_);
v___x_4311_ = lean_io_as_task(v___x_4310_, v_prio_4304_);
v___x_4312_ = 1;
v___x_4313_ = lean_task_bind(v___x_4311_, v___f_4306_, v___x_4308_, v___x_4312_);
v___x_4314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4314_, 0, v___x_4313_);
v___x_4315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4314_);
v___x_4316_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4308_, v___x_4309_, v___x_4315_, v___f_4307_);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrently___boxed(lean_object* v_00_u03b5_4317_, lean_object* v_00_u03b1_4318_, lean_object* v_00_u03b2_4319_, lean_object* v_x_4320_, lean_object* v_y_4321_, lean_object* v_prio_4322_, lean_object* v_a_4323_){
_start:
{
lean_object* v_res_4324_; 
v_res_4324_ = l_Std_Async_EAsync_concurrently(v_00_u03b5_4317_, v_00_u03b1_4318_, v_00_u03b2_4319_, v_x_4320_, v_y_4321_, v_prio_4322_);
return v_res_4324_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__1(lean_object* v_x_4325_){
_start:
{
if (lean_ptr_tag(v_x_4325_) == 0)
{
lean_object* v_a_4327_; lean_object* v___x_4329_; uint8_t v_isShared_4330_; uint8_t v_isSharedCheck_4335_; 
v_a_4327_ = lean_ctor_get(v_x_4325_, 0);
v_isSharedCheck_4335_ = !lean_is_exclusive(v_x_4325_);
if (v_isSharedCheck_4335_ == 0)
{
v___x_4329_ = v_x_4325_;
v_isShared_4330_ = v_isSharedCheck_4335_;
goto v_resetjp_4328_;
}
else
{
lean_inc(v_a_4327_);
lean_dec(v_x_4325_);
v___x_4329_ = lean_box(0);
v_isShared_4330_ = v_isSharedCheck_4335_;
goto v_resetjp_4328_;
}
v_resetjp_4328_:
{
lean_object* v___x_4332_; 
if (v_isShared_4330_ == 0)
{
v___x_4332_ = v___x_4329_;
goto v_reusejp_4331_;
}
else
{
lean_object* v_reuseFailAlloc_4334_; 
v_reuseFailAlloc_4334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4334_, 0, v_a_4327_);
v___x_4332_ = v_reuseFailAlloc_4334_;
goto v_reusejp_4331_;
}
v_reusejp_4331_:
{
lean_object* v___x_4333_; 
v___x_4333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4333_, 0, v___x_4332_);
return v___x_4333_;
}
}
}
else
{
lean_object* v_a_4336_; lean_object* v___x_4337_; 
v_a_4336_ = lean_ctor_get(v_x_4325_, 0);
lean_inc(v_a_4336_);
lean_dec_ref_known(v_x_4325_, 1);
v___x_4337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4337_, 0, v_a_4336_);
return v___x_4337_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__1___boxed(lean_object* v_x_4338_, lean_object* v___y_4339_){
_start:
{
lean_object* v_res_4340_; 
v_res_4340_ = l_Std_Async_EAsync_race___redArg___lam__1(v_x_4338_);
return v_res_4340_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__0(lean_object* v_a_4341_){
_start:
{
lean_object* v___x_4342_; 
v___x_4342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4342_, 0, v_a_4341_);
return v___x_4342_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__3(lean_object* v_a_4343_, lean_object* v_value_4344_){
_start:
{
lean_object* v___x_4346_; 
v___x_4346_ = lean_io_promise_resolve(v_value_4344_, v_a_4343_);
return v___x_4346_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__3___boxed(lean_object* v_a_4347_, lean_object* v_value_4348_, lean_object* v___y_4349_){
_start:
{
lean_object* v_res_4350_; 
v_res_4350_ = l_Std_Async_EAsync_race___redArg___lam__3(v_a_4347_, v_value_4348_);
lean_dec(v_a_4347_);
return v_res_4350_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__2(lean_object* v_a_4351_, lean_object* v___f_4352_, lean_object* v___f_4353_, lean_object* v_x_4354_){
_start:
{
if (lean_ptr_tag(v_x_4354_) == 0)
{
lean_object* v_a_4356_; lean_object* v___x_4358_; uint8_t v_isShared_4359_; uint8_t v_isSharedCheck_4364_; 
lean_dec_ref(v___f_4353_);
lean_dec_ref(v___f_4352_);
v_a_4356_ = lean_ctor_get(v_x_4354_, 0);
v_isSharedCheck_4364_ = !lean_is_exclusive(v_x_4354_);
if (v_isSharedCheck_4364_ == 0)
{
v___x_4358_ = v_x_4354_;
v_isShared_4359_ = v_isSharedCheck_4364_;
goto v_resetjp_4357_;
}
else
{
lean_inc(v_a_4356_);
lean_dec(v_x_4354_);
v___x_4358_ = lean_box(0);
v_isShared_4359_ = v_isSharedCheck_4364_;
goto v_resetjp_4357_;
}
v_resetjp_4357_:
{
lean_object* v___x_4361_; 
if (v_isShared_4359_ == 0)
{
v___x_4361_ = v___x_4358_;
goto v_reusejp_4360_;
}
else
{
lean_object* v_reuseFailAlloc_4363_; 
v_reuseFailAlloc_4363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4363_, 0, v_a_4356_);
v___x_4361_ = v_reuseFailAlloc_4363_;
goto v_reusejp_4360_;
}
v_reusejp_4360_:
{
lean_object* v___x_4362_; 
v___x_4362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4362_, 0, v___x_4361_);
return v___x_4362_;
}
}
}
else
{
lean_object* v___x_4365_; lean_object* v___x_4366_; uint8_t v___x_4367_; uint8_t v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; 
lean_dec_ref_known(v_x_4354_, 1);
v___x_4365_ = l_IO_Promise_result_x21___redArg(v_a_4351_);
v___x_4366_ = lean_unsigned_to_nat(0u);
v___x_4367_ = 0;
v___x_4368_ = 1;
v___x_4369_ = lean_task_map(v___f_4352_, v___x_4365_, v___x_4366_, v___x_4368_);
v___x_4370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4370_, 0, v___x_4369_);
v___x_4371_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4366_, v___x_4367_, v___x_4370_, v___f_4353_);
return v___x_4371_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__2___boxed(lean_object* v_a_4372_, lean_object* v___f_4373_, lean_object* v___f_4374_, lean_object* v_x_4375_, lean_object* v___y_4376_){
_start:
{
lean_object* v_res_4377_; 
v_res_4377_ = l_Std_Async_EAsync_race___redArg___lam__2(v_a_4372_, v___f_4373_, v___f_4374_, v_x_4375_);
lean_dec(v_a_4372_);
return v_res_4377_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__4(lean_object* v_a_4378_, lean_object* v___x_4379_, lean_object* v___x_4380_, uint8_t v___x_4381_, lean_object* v___f_4382_, lean_object* v_x_4383_){
_start:
{
if (lean_ptr_tag(v_x_4383_) == 0)
{
lean_object* v_a_4385_; lean_object* v___x_4387_; uint8_t v_isShared_4388_; uint8_t v_isSharedCheck_4393_; 
lean_dec_ref(v___f_4382_);
lean_dec(v___x_4380_);
lean_dec_ref(v___x_4379_);
lean_dec_ref(v_a_4378_);
v_a_4385_ = lean_ctor_get(v_x_4383_, 0);
v_isSharedCheck_4393_ = !lean_is_exclusive(v_x_4383_);
if (v_isSharedCheck_4393_ == 0)
{
v___x_4387_ = v_x_4383_;
v_isShared_4388_ = v_isSharedCheck_4393_;
goto v_resetjp_4386_;
}
else
{
lean_inc(v_a_4385_);
lean_dec(v_x_4383_);
v___x_4387_ = lean_box(0);
v_isShared_4388_ = v_isSharedCheck_4393_;
goto v_resetjp_4386_;
}
v_resetjp_4386_:
{
lean_object* v___x_4390_; 
if (v_isShared_4388_ == 0)
{
v___x_4390_ = v___x_4387_;
goto v_reusejp_4389_;
}
else
{
lean_object* v_reuseFailAlloc_4392_; 
v_reuseFailAlloc_4392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4392_, 0, v_a_4385_);
v___x_4390_ = v_reuseFailAlloc_4392_;
goto v_reusejp_4389_;
}
v_reusejp_4389_:
{
lean_object* v___x_4391_; 
v___x_4391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4391_, 0, v___x_4390_);
return v___x_4391_;
}
}
}
else
{
lean_object* v___x_4395_; uint8_t v_isShared_4396_; uint8_t v_isSharedCheck_4403_; 
v_isSharedCheck_4403_ = !lean_is_exclusive(v_x_4383_);
if (v_isSharedCheck_4403_ == 0)
{
lean_object* v_unused_4404_; 
v_unused_4404_ = lean_ctor_get(v_x_4383_, 0);
lean_dec(v_unused_4404_);
v___x_4395_ = v_x_4383_;
v_isShared_4396_ = v_isSharedCheck_4403_;
goto v_resetjp_4394_;
}
else
{
lean_dec(v_x_4383_);
v___x_4395_ = lean_box(0);
v_isShared_4396_ = v_isSharedCheck_4403_;
goto v_resetjp_4394_;
}
v_resetjp_4394_:
{
lean_object* v___x_4397_; lean_object* v___x_4399_; 
lean_inc(v___x_4380_);
v___x_4397_ = l_BaseIO_chainTask___redArg(v_a_4378_, v___x_4379_, v___x_4380_, v___x_4381_);
if (v_isShared_4396_ == 0)
{
lean_ctor_set(v___x_4395_, 0, v___x_4397_);
v___x_4399_ = v___x_4395_;
goto v_reusejp_4398_;
}
else
{
lean_object* v_reuseFailAlloc_4402_; 
v_reuseFailAlloc_4402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4402_, 0, v___x_4397_);
v___x_4399_ = v_reuseFailAlloc_4402_;
goto v_reusejp_4398_;
}
v_reusejp_4398_:
{
lean_object* v___x_4400_; lean_object* v___x_4401_; 
v___x_4400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4400_, 0, v___x_4399_);
v___x_4401_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4380_, v___x_4381_, v___x_4400_, v___f_4382_);
return v___x_4401_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__4___boxed(lean_object* v_a_4405_, lean_object* v___x_4406_, lean_object* v___x_4407_, lean_object* v___x_4408_, lean_object* v___f_4409_, lean_object* v_x_4410_, lean_object* v___y_4411_){
_start:
{
uint8_t v___x_1334__boxed_4412_; lean_object* v_res_4413_; 
v___x_1334__boxed_4412_ = lean_unbox(v___x_4408_);
v_res_4413_ = l_Std_Async_EAsync_race___redArg___lam__4(v_a_4405_, v___x_4406_, v___x_4407_, v___x_1334__boxed_4412_, v___f_4409_, v_x_4410_);
return v_res_4413_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__5(lean_object* v___f_4414_, lean_object* v___f_4415_, lean_object* v___f_4416_, lean_object* v_a_4417_, lean_object* v_x_4418_){
_start:
{
if (lean_ptr_tag(v_x_4418_) == 0)
{
lean_object* v_a_4420_; lean_object* v___x_4422_; uint8_t v_isShared_4423_; uint8_t v_isSharedCheck_4428_; 
lean_dec_ref(v_a_4417_);
lean_dec_ref(v___f_4416_);
lean_dec_ref(v___f_4415_);
lean_dec(v___f_4414_);
v_a_4420_ = lean_ctor_get(v_x_4418_, 0);
v_isSharedCheck_4428_ = !lean_is_exclusive(v_x_4418_);
if (v_isSharedCheck_4428_ == 0)
{
v___x_4422_ = v_x_4418_;
v_isShared_4423_ = v_isSharedCheck_4428_;
goto v_resetjp_4421_;
}
else
{
lean_inc(v_a_4420_);
lean_dec(v_x_4418_);
v___x_4422_ = lean_box(0);
v_isShared_4423_ = v_isSharedCheck_4428_;
goto v_resetjp_4421_;
}
v_resetjp_4421_:
{
lean_object* v___x_4425_; 
if (v_isShared_4423_ == 0)
{
v___x_4425_ = v___x_4422_;
goto v_reusejp_4424_;
}
else
{
lean_object* v_reuseFailAlloc_4427_; 
v_reuseFailAlloc_4427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4427_, 0, v_a_4420_);
v___x_4425_ = v_reuseFailAlloc_4427_;
goto v_reusejp_4424_;
}
v_reusejp_4424_:
{
lean_object* v___x_4426_; 
v___x_4426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4426_, 0, v___x_4425_);
return v___x_4426_;
}
}
}
else
{
lean_object* v_a_4429_; lean_object* v___x_4431_; uint8_t v_isShared_4432_; uint8_t v_isSharedCheck_4445_; 
v_a_4429_ = lean_ctor_get(v_x_4418_, 0);
v_isSharedCheck_4445_ = !lean_is_exclusive(v_x_4418_);
if (v_isSharedCheck_4445_ == 0)
{
v___x_4431_ = v_x_4418_;
v_isShared_4432_ = v_isSharedCheck_4445_;
goto v_resetjp_4430_;
}
else
{
lean_inc(v_a_4429_);
lean_dec(v_x_4418_);
v___x_4431_ = lean_box(0);
v_isShared_4432_ = v_isSharedCheck_4445_;
goto v_resetjp_4430_;
}
v_resetjp_4430_:
{
lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; uint8_t v___x_4436_; lean_object* v___x_4437_; lean_object* v___f_4438_; lean_object* v___x_4439_; lean_object* v___x_4441_; 
v___x_4433_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_4433_, 0, lean_box(0));
lean_closure_set(v___x_4433_, 1, lean_box(0));
lean_closure_set(v___x_4433_, 2, v___f_4414_);
lean_closure_set(v___x_4433_, 3, lean_box(0));
v___x_4434_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4434_, 0, lean_box(0));
lean_closure_set(v___x_4434_, 1, lean_box(0));
lean_closure_set(v___x_4434_, 2, lean_box(0));
lean_closure_set(v___x_4434_, 3, v___x_4433_);
lean_closure_set(v___x_4434_, 4, v___f_4415_);
v___x_4435_ = lean_unsigned_to_nat(0u);
v___x_4436_ = 0;
v___x_4437_ = lean_box(v___x_4436_);
lean_inc_ref(v___x_4434_);
v___f_4438_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_4438_, 0, v_a_4429_);
lean_closure_set(v___f_4438_, 1, v___x_4434_);
lean_closure_set(v___f_4438_, 2, v___x_4435_);
lean_closure_set(v___f_4438_, 3, v___x_4437_);
lean_closure_set(v___f_4438_, 4, v___f_4416_);
v___x_4439_ = l_BaseIO_chainTask___redArg(v_a_4417_, v___x_4434_, v___x_4435_, v___x_4436_);
if (v_isShared_4432_ == 0)
{
lean_ctor_set(v___x_4431_, 0, v___x_4439_);
v___x_4441_ = v___x_4431_;
goto v_reusejp_4440_;
}
else
{
lean_object* v_reuseFailAlloc_4444_; 
v_reuseFailAlloc_4444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4444_, 0, v___x_4439_);
v___x_4441_ = v_reuseFailAlloc_4444_;
goto v_reusejp_4440_;
}
v_reusejp_4440_:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; 
v___x_4442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4442_, 0, v___x_4441_);
v___x_4443_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4435_, v___x_4436_, v___x_4442_, v___f_4438_);
return v___x_4443_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__5___boxed(lean_object* v___f_4446_, lean_object* v___f_4447_, lean_object* v___f_4448_, lean_object* v_a_4449_, lean_object* v_x_4450_, lean_object* v___y_4451_){
_start:
{
lean_object* v_res_4452_; 
v_res_4452_ = l_Std_Async_EAsync_race___redArg___lam__5(v___f_4446_, v___f_4447_, v___f_4448_, v_a_4449_, v_x_4450_);
return v_res_4452_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__6(lean_object* v___f_4453_, lean_object* v___f_4454_, lean_object* v___f_4455_, lean_object* v_y_4456_, lean_object* v_prio_4457_, lean_object* v___f_4458_, lean_object* v_x_4459_){
_start:
{
if (lean_ptr_tag(v_x_4459_) == 0)
{
lean_object* v_a_4461_; lean_object* v___x_4463_; uint8_t v_isShared_4464_; uint8_t v_isSharedCheck_4469_; 
lean_dec_ref(v___f_4458_);
lean_dec(v_prio_4457_);
lean_dec_ref(v_y_4456_);
lean_dec_ref(v___f_4455_);
lean_dec_ref(v___f_4454_);
lean_dec(v___f_4453_);
v_a_4461_ = lean_ctor_get(v_x_4459_, 0);
v_isSharedCheck_4469_ = !lean_is_exclusive(v_x_4459_);
if (v_isSharedCheck_4469_ == 0)
{
v___x_4463_ = v_x_4459_;
v_isShared_4464_ = v_isSharedCheck_4469_;
goto v_resetjp_4462_;
}
else
{
lean_inc(v_a_4461_);
lean_dec(v_x_4459_);
v___x_4463_ = lean_box(0);
v_isShared_4464_ = v_isSharedCheck_4469_;
goto v_resetjp_4462_;
}
v_resetjp_4462_:
{
lean_object* v___x_4466_; 
if (v_isShared_4464_ == 0)
{
v___x_4466_ = v___x_4463_;
goto v_reusejp_4465_;
}
else
{
lean_object* v_reuseFailAlloc_4468_; 
v_reuseFailAlloc_4468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4468_, 0, v_a_4461_);
v___x_4466_ = v_reuseFailAlloc_4468_;
goto v_reusejp_4465_;
}
v_reusejp_4465_:
{
lean_object* v___x_4467_; 
v___x_4467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4467_, 0, v___x_4466_);
return v___x_4467_;
}
}
}
else
{
lean_object* v_a_4470_; lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4486_; 
v_a_4470_ = lean_ctor_get(v_x_4459_, 0);
v_isSharedCheck_4486_ = !lean_is_exclusive(v_x_4459_);
if (v_isSharedCheck_4486_ == 0)
{
v___x_4472_ = v_x_4459_;
v_isShared_4473_ = v_isSharedCheck_4486_;
goto v_resetjp_4471_;
}
else
{
lean_inc(v_a_4470_);
lean_dec(v_x_4459_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4486_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___f_4474_; lean_object* v___x_4475_; uint8_t v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; uint8_t v___x_4479_; lean_object* v___x_4480_; lean_object* v___x_4482_; 
v___f_4474_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__5___boxed), 6, 4);
lean_closure_set(v___f_4474_, 0, v___f_4453_);
lean_closure_set(v___f_4474_, 1, v___f_4454_);
lean_closure_set(v___f_4474_, 2, v___f_4455_);
lean_closure_set(v___f_4474_, 3, v_a_4470_);
v___x_4475_ = lean_unsigned_to_nat(0u);
v___x_4476_ = 0;
v___x_4477_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4477_, 0, lean_box(0));
lean_closure_set(v___x_4477_, 1, v_y_4456_);
v___x_4478_ = lean_io_as_task(v___x_4477_, v_prio_4457_);
v___x_4479_ = 1;
v___x_4480_ = lean_task_bind(v___x_4478_, v___f_4458_, v___x_4475_, v___x_4479_);
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 0, v___x_4480_);
v___x_4482_ = v___x_4472_;
goto v_reusejp_4481_;
}
else
{
lean_object* v_reuseFailAlloc_4485_; 
v_reuseFailAlloc_4485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4485_, 0, v___x_4480_);
v___x_4482_ = v_reuseFailAlloc_4485_;
goto v_reusejp_4481_;
}
v_reusejp_4481_:
{
lean_object* v___x_4483_; lean_object* v___x_4484_; 
v___x_4483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4483_, 0, v___x_4482_);
v___x_4484_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4475_, v___x_4476_, v___x_4483_, v___f_4474_);
return v___x_4484_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__6___boxed(lean_object* v___f_4487_, lean_object* v___f_4488_, lean_object* v___f_4489_, lean_object* v_y_4490_, lean_object* v_prio_4491_, lean_object* v___f_4492_, lean_object* v_x_4493_, lean_object* v___y_4494_){
_start:
{
lean_object* v_res_4495_; 
v_res_4495_ = l_Std_Async_EAsync_race___redArg___lam__6(v___f_4487_, v___f_4488_, v___f_4489_, v_y_4490_, v_prio_4491_, v___f_4492_, v_x_4493_);
return v_res_4495_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__7(lean_object* v___f_4496_, lean_object* v___f_4497_, lean_object* v___f_4498_, lean_object* v_y_4499_, lean_object* v_prio_4500_, lean_object* v___f_4501_, lean_object* v_x_4502_, lean_object* v___f_4503_, lean_object* v_x_4504_){
_start:
{
if (lean_ptr_tag(v_x_4504_) == 0)
{
lean_object* v_a_4506_; lean_object* v___x_4508_; uint8_t v_isShared_4509_; uint8_t v_isSharedCheck_4514_; 
lean_dec_ref(v___f_4503_);
lean_dec_ref(v_x_4502_);
lean_dec_ref(v___f_4501_);
lean_dec(v_prio_4500_);
lean_dec_ref(v_y_4499_);
lean_dec(v___f_4498_);
lean_dec_ref(v___f_4497_);
lean_dec_ref(v___f_4496_);
v_a_4506_ = lean_ctor_get(v_x_4504_, 0);
v_isSharedCheck_4514_ = !lean_is_exclusive(v_x_4504_);
if (v_isSharedCheck_4514_ == 0)
{
v___x_4508_ = v_x_4504_;
v_isShared_4509_ = v_isSharedCheck_4514_;
goto v_resetjp_4507_;
}
else
{
lean_inc(v_a_4506_);
lean_dec(v_x_4504_);
v___x_4508_ = lean_box(0);
v_isShared_4509_ = v_isSharedCheck_4514_;
goto v_resetjp_4507_;
}
v_resetjp_4507_:
{
lean_object* v___x_4511_; 
if (v_isShared_4509_ == 0)
{
v___x_4511_ = v___x_4508_;
goto v_reusejp_4510_;
}
else
{
lean_object* v_reuseFailAlloc_4513_; 
v_reuseFailAlloc_4513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4513_, 0, v_a_4506_);
v___x_4511_ = v_reuseFailAlloc_4513_;
goto v_reusejp_4510_;
}
v_reusejp_4510_:
{
lean_object* v___x_4512_; 
v___x_4512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4512_, 0, v___x_4511_);
return v___x_4512_;
}
}
}
else
{
lean_object* v_a_4515_; lean_object* v___x_4517_; uint8_t v_isShared_4518_; uint8_t v_isSharedCheck_4533_; 
v_a_4515_ = lean_ctor_get(v_x_4504_, 0);
v_isSharedCheck_4533_ = !lean_is_exclusive(v_x_4504_);
if (v_isSharedCheck_4533_ == 0)
{
v___x_4517_ = v_x_4504_;
v_isShared_4518_ = v_isSharedCheck_4533_;
goto v_resetjp_4516_;
}
else
{
lean_inc(v_a_4515_);
lean_dec(v_x_4504_);
v___x_4517_ = lean_box(0);
v_isShared_4518_ = v_isSharedCheck_4533_;
goto v_resetjp_4516_;
}
v_resetjp_4516_:
{
lean_object* v___f_4519_; lean_object* v___f_4520_; lean_object* v___f_4521_; lean_object* v___x_4522_; uint8_t v___x_4523_; lean_object* v___x_4524_; lean_object* v___x_4525_; uint8_t v___x_4526_; lean_object* v___x_4527_; lean_object* v___x_4529_; 
lean_inc(v_a_4515_);
v___f_4519_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_4519_, 0, v_a_4515_);
v___f_4520_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_4520_, 0, v_a_4515_);
lean_closure_set(v___f_4520_, 1, v___f_4496_);
lean_closure_set(v___f_4520_, 2, v___f_4497_);
lean_inc(v_prio_4500_);
v___f_4521_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_4521_, 0, v___f_4498_);
lean_closure_set(v___f_4521_, 1, v___f_4519_);
lean_closure_set(v___f_4521_, 2, v___f_4520_);
lean_closure_set(v___f_4521_, 3, v_y_4499_);
lean_closure_set(v___f_4521_, 4, v_prio_4500_);
lean_closure_set(v___f_4521_, 5, v___f_4501_);
v___x_4522_ = lean_unsigned_to_nat(0u);
v___x_4523_ = 0;
v___x_4524_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4524_, 0, lean_box(0));
lean_closure_set(v___x_4524_, 1, v_x_4502_);
v___x_4525_ = lean_io_as_task(v___x_4524_, v_prio_4500_);
v___x_4526_ = 1;
v___x_4527_ = lean_task_bind(v___x_4525_, v___f_4503_, v___x_4522_, v___x_4526_);
if (v_isShared_4518_ == 0)
{
lean_ctor_set(v___x_4517_, 0, v___x_4527_);
v___x_4529_ = v___x_4517_;
goto v_reusejp_4528_;
}
else
{
lean_object* v_reuseFailAlloc_4532_; 
v_reuseFailAlloc_4532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4532_, 0, v___x_4527_);
v___x_4529_ = v_reuseFailAlloc_4532_;
goto v_reusejp_4528_;
}
v_reusejp_4528_:
{
lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4530_, 0, v___x_4529_);
v___x_4531_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4522_, v___x_4523_, v___x_4530_, v___f_4521_);
return v___x_4531_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___lam__7___boxed(lean_object* v___f_4534_, lean_object* v___f_4535_, lean_object* v___f_4536_, lean_object* v_y_4537_, lean_object* v_prio_4538_, lean_object* v___f_4539_, lean_object* v_x_4540_, lean_object* v___f_4541_, lean_object* v_x_4542_, lean_object* v___y_4543_){
_start:
{
lean_object* v_res_4544_; 
v_res_4544_ = l_Std_Async_EAsync_race___redArg___lam__7(v___f_4534_, v___f_4535_, v___f_4536_, v_y_4537_, v_prio_4538_, v___f_4539_, v_x_4540_, v___f_4541_, v_x_4542_);
return v_res_4544_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg(lean_object* v_x_4547_, lean_object* v_y_4548_, lean_object* v_prio_4549_){
_start:
{
lean_object* v___f_4551_; lean_object* v___f_4552_; lean_object* v___f_4553_; lean_object* v___f_4554_; lean_object* v___f_4555_; lean_object* v___x_4556_; uint8_t v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; 
v___f_4551_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4552_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4553_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4554_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4555_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_4555_, 0, v___f_4553_);
lean_closure_set(v___f_4555_, 1, v___f_4552_);
lean_closure_set(v___f_4555_, 2, v___f_4554_);
lean_closure_set(v___f_4555_, 3, v_y_4548_);
lean_closure_set(v___f_4555_, 4, v_prio_4549_);
lean_closure_set(v___f_4555_, 5, v___f_4551_);
lean_closure_set(v___f_4555_, 6, v_x_4547_);
lean_closure_set(v___f_4555_, 7, v___f_4551_);
v___x_4556_ = lean_unsigned_to_nat(0u);
v___x_4557_ = 0;
v___x_4558_ = lean_io_promise_new();
v___x_4559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
v___x_4560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4560_, 0, v___x_4559_);
v___x_4561_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4556_, v___x_4557_, v___x_4560_, v___f_4555_);
return v___x_4561_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___redArg___boxed(lean_object* v_x_4562_, lean_object* v_y_4563_, lean_object* v_prio_4564_, lean_object* v_a_4565_){
_start:
{
lean_object* v_res_4566_; 
v_res_4566_ = l_Std_Async_EAsync_race___redArg(v_x_4562_, v_y_4563_, v_prio_4564_);
return v_res_4566_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race(lean_object* v_00_u03b1_4567_, lean_object* v_00_u03b5_4568_, lean_object* v_inst_4569_, lean_object* v_x_4570_, lean_object* v_y_4571_, lean_object* v_prio_4572_){
_start:
{
lean_object* v___f_4574_; lean_object* v___f_4575_; lean_object* v___f_4576_; lean_object* v___f_4577_; lean_object* v___f_4578_; lean_object* v___x_4579_; uint8_t v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; 
v___f_4574_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4575_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4576_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4577_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4578_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_4578_, 0, v___f_4576_);
lean_closure_set(v___f_4578_, 1, v___f_4575_);
lean_closure_set(v___f_4578_, 2, v___f_4577_);
lean_closure_set(v___f_4578_, 3, v_y_4571_);
lean_closure_set(v___f_4578_, 4, v_prio_4572_);
lean_closure_set(v___f_4578_, 5, v___f_4574_);
lean_closure_set(v___f_4578_, 6, v_x_4570_);
lean_closure_set(v___f_4578_, 7, v___f_4574_);
v___x_4579_ = lean_unsigned_to_nat(0u);
v___x_4580_ = 0;
v___x_4581_ = lean_io_promise_new();
v___x_4582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4582_, 0, v___x_4581_);
v___x_4583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4583_, 0, v___x_4582_);
v___x_4584_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4579_, v___x_4580_, v___x_4583_, v___f_4578_);
return v___x_4584_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_race___boxed(lean_object* v_00_u03b1_4585_, lean_object* v_00_u03b5_4586_, lean_object* v_inst_4587_, lean_object* v_x_4588_, lean_object* v_y_4589_, lean_object* v_prio_4590_, lean_object* v_a_4591_){
_start:
{
lean_object* v_res_4592_; 
v_res_4592_ = l_Std_Async_EAsync_race(v_00_u03b1_4585_, v_00_u03b5_4586_, v_inst_4587_, v_x_4588_, v_y_4589_, v_prio_4590_);
lean_dec(v_inst_4587_);
return v_res_4592_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1(lean_object* v_prio_4593_, lean_object* v___f_4594_, lean_object* v_x_4595_){
_start:
{
lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; uint8_t v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; 
v___x_4597_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4597_, 0, lean_box(0));
lean_closure_set(v___x_4597_, 1, v_x_4595_);
v___x_4598_ = lean_io_as_task(v___x_4597_, v_prio_4593_);
v___x_4599_ = lean_unsigned_to_nat(0u);
v___x_4600_ = 1;
v___x_4601_ = lean_task_bind(v___x_4598_, v___f_4594_, v___x_4599_, v___x_4600_);
v___x_4602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4602_, 0, v___x_4601_);
v___x_4603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4603_, 0, v___x_4602_);
return v___x_4603_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1___boxed(lean_object* v_prio_4604_, lean_object* v___f_4605_, lean_object* v_x_4606_, lean_object* v___y_4607_){
_start:
{
lean_object* v_res_4608_; 
v_res_4608_ = l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1(v_prio_4604_, v___f_4605_, v_x_4606_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0(lean_object* v___y_4609_){
_start:
{
lean_object* v___x_4611_; 
v___x_4611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4611_, 0, v___y_4609_);
return v___x_4611_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0___boxed(lean_object* v___y_4612_, lean_object* v___y_4613_){
_start:
{
lean_object* v_res_4614_; 
v_res_4614_ = l_Std_Async_EAsync_concurrentlyAll___redArg___lam__0(v___y_4612_);
return v_res_4614_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2(lean_object* v___x_4615_, lean_object* v___f_4616_, lean_object* v_x_4617_){
_start:
{
if (lean_ptr_tag(v_x_4617_) == 0)
{
lean_object* v_a_4619_; lean_object* v___x_4621_; uint8_t v_isShared_4622_; uint8_t v_isSharedCheck_4627_; 
lean_dec_ref(v___f_4616_);
lean_dec_ref(v___x_4615_);
v_a_4619_ = lean_ctor_get(v_x_4617_, 0);
v_isSharedCheck_4627_ = !lean_is_exclusive(v_x_4617_);
if (v_isSharedCheck_4627_ == 0)
{
v___x_4621_ = v_x_4617_;
v_isShared_4622_ = v_isSharedCheck_4627_;
goto v_resetjp_4620_;
}
else
{
lean_inc(v_a_4619_);
lean_dec(v_x_4617_);
v___x_4621_ = lean_box(0);
v_isShared_4622_ = v_isSharedCheck_4627_;
goto v_resetjp_4620_;
}
v_resetjp_4620_:
{
lean_object* v___x_4624_; 
if (v_isShared_4622_ == 0)
{
v___x_4624_ = v___x_4621_;
goto v_reusejp_4623_;
}
else
{
lean_object* v_reuseFailAlloc_4626_; 
v_reuseFailAlloc_4626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4626_, 0, v_a_4619_);
v___x_4624_ = v_reuseFailAlloc_4626_;
goto v_reusejp_4623_;
}
v_reusejp_4623_:
{
lean_object* v___x_4625_; 
v___x_4625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4625_, 0, v___x_4624_);
return v___x_4625_;
}
}
}
else
{
lean_object* v_a_4628_; size_t v_sz_4629_; size_t v___x_4630_; lean_object* v___x_187__overap_4631_; lean_object* v___x_4632_; 
v_a_4628_ = lean_ctor_get(v_x_4617_, 0);
lean_inc(v_a_4628_);
lean_dec_ref_known(v_x_4617_, 1);
v_sz_4629_ = lean_array_size(v_a_4628_);
v___x_4630_ = ((size_t)0ULL);
v___x_187__overap_4631_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_4615_, v___f_4616_, v_sz_4629_, v___x_4630_, v_a_4628_);
v___x_4632_ = lean_apply_1(v___x_187__overap_4631_, lean_box(0));
return v___x_4632_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2___boxed(lean_object* v___x_4633_, lean_object* v___f_4634_, lean_object* v_x_4635_, lean_object* v___y_4636_){
_start:
{
lean_object* v_res_4637_; 
v_res_4637_ = l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2(v___x_4633_, v___f_4634_, v_x_4635_);
return v_res_4637_;
}
}
static lean_object* _init_l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1(void){
_start:
{
lean_object* v___f_4639_; lean_object* v___x_4640_; lean_object* v___f_4641_; 
v___f_4639_ = ((lean_object*)(l_Std_Async_EAsync_concurrentlyAll___redArg___closed__0));
v___x_4640_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_4641_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrentlyAll___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_4641_, 0, v___x_4640_);
lean_closure_set(v___f_4641_, 1, v___f_4639_);
return v___f_4641_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg(lean_object* v_xs_4642_, lean_object* v_prio_4643_){
_start:
{
lean_object* v___f_4645_; lean_object* v___f_4646_; lean_object* v___x_4647_; lean_object* v___f_4648_; lean_object* v___x_4649_; uint8_t v___x_4650_; size_t v_sz_4651_; size_t v___x_4652_; lean_object* v___x_112__overap_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; 
v___f_4645_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4646_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4646_, 0, v_prio_4643_);
lean_closure_set(v___f_4646_, 1, v___f_4645_);
v___x_4647_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_4648_ = lean_obj_once(&l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1, &l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1_once, _init_l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1);
v___x_4649_ = lean_unsigned_to_nat(0u);
v___x_4650_ = 0;
v_sz_4651_ = lean_array_size(v_xs_4642_);
v___x_4652_ = ((size_t)0ULL);
v___x_112__overap_4653_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_4647_, v___f_4646_, v_sz_4651_, v___x_4652_, v_xs_4642_);
v___x_4654_ = lean_apply_1(v___x_112__overap_4653_, lean_box(0));
v___x_4655_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4649_, v___x_4650_, v___x_4654_, v___f_4648_);
return v___x_4655_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___redArg___boxed(lean_object* v_xs_4656_, lean_object* v_prio_4657_, lean_object* v_a_4658_){
_start:
{
lean_object* v_res_4659_; 
v_res_4659_ = l_Std_Async_EAsync_concurrentlyAll___redArg(v_xs_4656_, v_prio_4657_);
return v_res_4659_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll(lean_object* v_00_u03b5_4660_, lean_object* v_00_u03b1_4661_, lean_object* v_xs_4662_, lean_object* v_prio_4663_){
_start:
{
lean_object* v___f_4665_; lean_object* v___f_4666_; lean_object* v___x_4667_; lean_object* v___f_4668_; lean_object* v___x_4669_; uint8_t v___x_4670_; size_t v_sz_4671_; size_t v___x_4672_; lean_object* v___x_153__overap_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; 
v___f_4665_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4666_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4666_, 0, v_prio_4663_);
lean_closure_set(v___f_4666_, 1, v___f_4665_);
v___x_4667_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_4668_ = lean_obj_once(&l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1, &l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1_once, _init_l_Std_Async_EAsync_concurrentlyAll___redArg___closed__1);
v___x_4669_ = lean_unsigned_to_nat(0u);
v___x_4670_ = 0;
v_sz_4671_ = lean_array_size(v_xs_4662_);
v___x_4672_ = ((size_t)0ULL);
v___x_153__overap_4673_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_4667_, v___f_4666_, v_sz_4671_, v___x_4672_, v_xs_4662_);
v___x_4674_ = lean_apply_1(v___x_153__overap_4673_, lean_box(0));
v___x_4675_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4669_, v___x_4670_, v___x_4674_, v___f_4668_);
return v___x_4675_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_concurrentlyAll___boxed(lean_object* v_00_u03b5_4676_, lean_object* v_00_u03b1_4677_, lean_object* v_xs_4678_, lean_object* v_prio_4679_, lean_object* v_a_4680_){
_start:
{
lean_object* v_res_4681_; 
v_res_4681_ = l_Std_Async_EAsync_concurrentlyAll(v_00_u03b5_4676_, v_00_u03b1_4677_, v_xs_4678_, v_prio_4679_);
return v_res_4681_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__3(lean_object* v_a_4682_, lean_object* v___f_4683_, lean_object* v___f_4684_, lean_object* v_____r_4685_){
_start:
{
lean_object* v___x_4687_; lean_object* v___x_4688_; uint8_t v___x_4689_; uint8_t v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; 
v___x_4687_ = l_IO_Promise_result_x21___redArg(v_a_4682_);
v___x_4688_ = lean_unsigned_to_nat(0u);
v___x_4689_ = 0;
v___x_4690_ = 1;
v___x_4691_ = lean_task_map(v___f_4683_, v___x_4687_, v___x_4688_, v___x_4690_);
v___x_4692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4692_, 0, v___x_4691_);
v___x_4693_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4688_, v___x_4689_, v___x_4692_, v___f_4684_);
return v___x_4693_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__3___boxed(lean_object* v_a_4694_, lean_object* v___f_4695_, lean_object* v___f_4696_, lean_object* v_____r_4697_, lean_object* v___y_4698_){
_start:
{
lean_object* v_res_4699_; 
v_res_4699_ = l_Std_Async_EAsync_raceAll___redArg___lam__3(v_a_4694_, v___f_4695_, v___f_4696_, v_____r_4697_);
lean_dec(v_a_4694_);
return v_res_4699_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__0(lean_object* v___f_4700_, lean_object* v_x_4701_){
_start:
{
if (lean_ptr_tag(v_x_4701_) == 0)
{
lean_object* v_a_4703_; lean_object* v___x_4705_; uint8_t v_isShared_4706_; uint8_t v_isSharedCheck_4711_; 
lean_dec_ref(v___f_4700_);
v_a_4703_ = lean_ctor_get(v_x_4701_, 0);
v_isSharedCheck_4711_ = !lean_is_exclusive(v_x_4701_);
if (v_isSharedCheck_4711_ == 0)
{
v___x_4705_ = v_x_4701_;
v_isShared_4706_ = v_isSharedCheck_4711_;
goto v_resetjp_4704_;
}
else
{
lean_inc(v_a_4703_);
lean_dec(v_x_4701_);
v___x_4705_ = lean_box(0);
v_isShared_4706_ = v_isSharedCheck_4711_;
goto v_resetjp_4704_;
}
v_resetjp_4704_:
{
lean_object* v___x_4708_; 
if (v_isShared_4706_ == 0)
{
v___x_4708_ = v___x_4705_;
goto v_reusejp_4707_;
}
else
{
lean_object* v_reuseFailAlloc_4710_; 
v_reuseFailAlloc_4710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4710_, 0, v_a_4703_);
v___x_4708_ = v_reuseFailAlloc_4710_;
goto v_reusejp_4707_;
}
v_reusejp_4707_:
{
lean_object* v___x_4709_; 
v___x_4709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4709_, 0, v___x_4708_);
return v___x_4709_;
}
}
}
else
{
lean_object* v_a_4712_; lean_object* v___x_4713_; 
v_a_4712_ = lean_ctor_get(v_x_4701_, 0);
lean_inc(v_a_4712_);
lean_dec_ref_known(v_x_4701_, 1);
v___x_4713_ = lean_apply_2(v___f_4700_, v_a_4712_, lean_box(0));
return v___x_4713_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__0___boxed(lean_object* v___f_4714_, lean_object* v_x_4715_, lean_object* v___y_4716_){
_start:
{
lean_object* v_res_4717_; 
v_res_4717_ = l_Std_Async_EAsync_raceAll___redArg___lam__0(v___f_4714_, v_x_4715_);
return v_res_4717_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__1(lean_object* v___f_4718_, lean_object* v_onEmpty_4719_, lean_object* v___f_4720_, lean_object* v_x_4721_){
_start:
{
if (lean_ptr_tag(v_x_4721_) == 0)
{
lean_object* v_a_4723_; lean_object* v___x_4725_; uint8_t v_isShared_4726_; uint8_t v_isSharedCheck_4731_; 
lean_dec_ref(v___f_4720_);
lean_dec(v_onEmpty_4719_);
lean_dec_ref(v___f_4718_);
v_a_4723_ = lean_ctor_get(v_x_4721_, 0);
v_isSharedCheck_4731_ = !lean_is_exclusive(v_x_4721_);
if (v_isSharedCheck_4731_ == 0)
{
v___x_4725_ = v_x_4721_;
v_isShared_4726_ = v_isSharedCheck_4731_;
goto v_resetjp_4724_;
}
else
{
lean_inc(v_a_4723_);
lean_dec(v_x_4721_);
v___x_4725_ = lean_box(0);
v_isShared_4726_ = v_isSharedCheck_4731_;
goto v_resetjp_4724_;
}
v_resetjp_4724_:
{
lean_object* v___x_4728_; 
if (v_isShared_4726_ == 0)
{
v___x_4728_ = v___x_4725_;
goto v_reusejp_4727_;
}
else
{
lean_object* v_reuseFailAlloc_4730_; 
v_reuseFailAlloc_4730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4730_, 0, v_a_4723_);
v___x_4728_ = v_reuseFailAlloc_4730_;
goto v_reusejp_4727_;
}
v_reusejp_4727_:
{
lean_object* v___x_4729_; 
v___x_4729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4729_, 0, v___x_4728_);
return v___x_4729_;
}
}
}
else
{
lean_object* v_a_4732_; lean_object* v___x_4734_; uint8_t v_isShared_4735_; uint8_t v_isSharedCheck_4746_; 
v_a_4732_ = lean_ctor_get(v_x_4721_, 0);
v_isSharedCheck_4746_ = !lean_is_exclusive(v_x_4721_);
if (v_isSharedCheck_4746_ == 0)
{
v___x_4734_ = v_x_4721_;
v_isShared_4735_ = v_isSharedCheck_4746_;
goto v_resetjp_4733_;
}
else
{
lean_inc(v_a_4732_);
lean_dec(v_x_4721_);
v___x_4734_ = lean_box(0);
v_isShared_4735_ = v_isSharedCheck_4746_;
goto v_resetjp_4733_;
}
v_resetjp_4733_:
{
uint8_t v___x_4736_; 
v___x_4736_ = lean_unbox(v_a_4732_);
lean_dec(v_a_4732_);
if (v___x_4736_ == 0)
{
lean_object* v___x_4737_; lean_object* v___x_4738_; 
lean_del_object(v___x_4734_);
lean_dec_ref(v___f_4720_);
lean_dec(v_onEmpty_4719_);
v___x_4737_ = lean_box(0);
v___x_4738_ = lean_apply_2(v___f_4718_, v___x_4737_, lean_box(0));
return v___x_4738_;
}
else
{
lean_object* v___x_4739_; uint8_t v___x_4740_; lean_object* v___x_4742_; 
lean_dec_ref(v___f_4718_);
v___x_4739_ = lean_unsigned_to_nat(0u);
v___x_4740_ = 0;
if (v_isShared_4735_ == 0)
{
lean_ctor_set_tag(v___x_4734_, 0);
lean_ctor_set(v___x_4734_, 0, v_onEmpty_4719_);
v___x_4742_ = v___x_4734_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4745_; 
v_reuseFailAlloc_4745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4745_, 0, v_onEmpty_4719_);
v___x_4742_ = v_reuseFailAlloc_4745_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
lean_object* v___x_4743_; lean_object* v___x_4744_; 
v___x_4743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4743_, 0, v___x_4742_);
v___x_4744_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4739_, v___x_4740_, v___x_4743_, v___f_4720_);
return v___x_4744_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__1___boxed(lean_object* v___f_4747_, lean_object* v_onEmpty_4748_, lean_object* v___f_4749_, lean_object* v_x_4750_, lean_object* v___y_4751_){
_start:
{
lean_object* v_res_4752_; 
v_res_4752_ = l_Std_Async_EAsync_raceAll___redArg___lam__1(v___f_4747_, v_onEmpty_4748_, v___f_4749_, v_x_4750_);
return v_res_4752_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__4(lean_object* v___f_4753_, lean_object* v___f_4754_, uint8_t v___x_4755_, lean_object* v_x_4756_){
_start:
{
if (lean_ptr_tag(v_x_4756_) == 0)
{
lean_object* v_a_4758_; lean_object* v___x_4760_; uint8_t v_isShared_4761_; uint8_t v_isSharedCheck_4766_; 
lean_dec_ref(v___f_4754_);
lean_dec(v___f_4753_);
v_a_4758_ = lean_ctor_get(v_x_4756_, 0);
v_isSharedCheck_4766_ = !lean_is_exclusive(v_x_4756_);
if (v_isSharedCheck_4766_ == 0)
{
v___x_4760_ = v_x_4756_;
v_isShared_4761_ = v_isSharedCheck_4766_;
goto v_resetjp_4759_;
}
else
{
lean_inc(v_a_4758_);
lean_dec(v_x_4756_);
v___x_4760_ = lean_box(0);
v_isShared_4761_ = v_isSharedCheck_4766_;
goto v_resetjp_4759_;
}
v_resetjp_4759_:
{
lean_object* v___x_4763_; 
if (v_isShared_4761_ == 0)
{
v___x_4763_ = v___x_4760_;
goto v_reusejp_4762_;
}
else
{
lean_object* v_reuseFailAlloc_4765_; 
v_reuseFailAlloc_4765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4765_, 0, v_a_4758_);
v___x_4763_ = v_reuseFailAlloc_4765_;
goto v_reusejp_4762_;
}
v_reusejp_4762_:
{
lean_object* v___x_4764_; 
v___x_4764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4764_, 0, v___x_4763_);
return v___x_4764_;
}
}
}
else
{
lean_object* v_a_4767_; lean_object* v___x_4769_; uint8_t v_isShared_4770_; uint8_t v_isSharedCheck_4779_; 
v_a_4767_ = lean_ctor_get(v_x_4756_, 0);
v_isSharedCheck_4779_ = !lean_is_exclusive(v_x_4756_);
if (v_isSharedCheck_4779_ == 0)
{
v___x_4769_ = v_x_4756_;
v_isShared_4770_ = v_isSharedCheck_4779_;
goto v_resetjp_4768_;
}
else
{
lean_inc(v_a_4767_);
lean_dec(v_x_4756_);
v___x_4769_ = lean_box(0);
v_isShared_4770_ = v_isSharedCheck_4779_;
goto v_resetjp_4768_;
}
v_resetjp_4768_:
{
lean_object* v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4776_; 
v___x_4771_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_4771_, 0, lean_box(0));
lean_closure_set(v___x_4771_, 1, lean_box(0));
lean_closure_set(v___x_4771_, 2, v___f_4753_);
lean_closure_set(v___x_4771_, 3, lean_box(0));
v___x_4772_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4772_, 0, lean_box(0));
lean_closure_set(v___x_4772_, 1, lean_box(0));
lean_closure_set(v___x_4772_, 2, lean_box(0));
lean_closure_set(v___x_4772_, 3, v___x_4771_);
lean_closure_set(v___x_4772_, 4, v___f_4754_);
v___x_4773_ = lean_unsigned_to_nat(0u);
v___x_4774_ = l_BaseIO_chainTask___redArg(v_a_4767_, v___x_4772_, v___x_4773_, v___x_4755_);
if (v_isShared_4770_ == 0)
{
lean_ctor_set(v___x_4769_, 0, v___x_4774_);
v___x_4776_ = v___x_4769_;
goto v_reusejp_4775_;
}
else
{
lean_object* v_reuseFailAlloc_4778_; 
v_reuseFailAlloc_4778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4778_, 0, v___x_4774_);
v___x_4776_ = v_reuseFailAlloc_4778_;
goto v_reusejp_4775_;
}
v_reusejp_4775_:
{
lean_object* v___x_4777_; 
v___x_4777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4777_, 0, v___x_4776_);
return v___x_4777_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__4___boxed(lean_object* v___f_4780_, lean_object* v___f_4781_, lean_object* v___x_4782_, lean_object* v_x_4783_, lean_object* v___y_4784_){
_start:
{
uint8_t v___x_1891__boxed_4785_; lean_object* v_res_4786_; 
v___x_1891__boxed_4785_ = lean_unbox(v___x_4782_);
v_res_4786_ = l_Std_Async_EAsync_raceAll___redArg___lam__4(v___f_4780_, v___f_4781_, v___x_1891__boxed_4785_, v_x_4783_);
return v_res_4786_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__2(lean_object* v_x_4787_, lean_object* v_prio_4788_, lean_object* v___f_4789_, uint8_t v___x_4790_, lean_object* v___f_4791_, lean_object* v_x_4792_){
_start:
{
if (lean_ptr_tag(v_x_4792_) == 0)
{
lean_object* v___x_4794_; 
lean_dec_ref(v___f_4791_);
lean_dec_ref(v___f_4789_);
lean_dec(v_prio_4788_);
lean_dec_ref(v_x_4787_);
v___x_4794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4794_, 0, v_x_4792_);
return v___x_4794_;
}
else
{
lean_object* v___x_4796_; uint8_t v_isShared_4797_; uint8_t v_isSharedCheck_4808_; 
v_isSharedCheck_4808_ = !lean_is_exclusive(v_x_4792_);
if (v_isSharedCheck_4808_ == 0)
{
lean_object* v_unused_4809_; 
v_unused_4809_ = lean_ctor_get(v_x_4792_, 0);
lean_dec(v_unused_4809_);
v___x_4796_ = v_x_4792_;
v_isShared_4797_ = v_isSharedCheck_4808_;
goto v_resetjp_4795_;
}
else
{
lean_dec(v_x_4792_);
v___x_4796_ = lean_box(0);
v_isShared_4797_ = v_isSharedCheck_4808_;
goto v_resetjp_4795_;
}
v_resetjp_4795_:
{
lean_object* v___x_4798_; lean_object* v___x_4799_; lean_object* v___x_4800_; uint8_t v___x_4801_; lean_object* v___x_4802_; lean_object* v___x_4804_; 
v___x_4798_ = lean_unsigned_to_nat(0u);
v___x_4799_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_4799_, 0, lean_box(0));
lean_closure_set(v___x_4799_, 1, v_x_4787_);
v___x_4800_ = lean_io_as_task(v___x_4799_, v_prio_4788_);
v___x_4801_ = 1;
v___x_4802_ = lean_task_bind(v___x_4800_, v___f_4789_, v___x_4798_, v___x_4801_);
if (v_isShared_4797_ == 0)
{
lean_ctor_set(v___x_4796_, 0, v___x_4802_);
v___x_4804_ = v___x_4796_;
goto v_reusejp_4803_;
}
else
{
lean_object* v_reuseFailAlloc_4807_; 
v_reuseFailAlloc_4807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4807_, 0, v___x_4802_);
v___x_4804_ = v_reuseFailAlloc_4807_;
goto v_reusejp_4803_;
}
v_reusejp_4803_:
{
lean_object* v___x_4805_; lean_object* v___x_4806_; 
v___x_4805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4805_, 0, v___x_4804_);
v___x_4806_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4798_, v___x_4790_, v___x_4805_, v___f_4791_);
return v___x_4806_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__2___boxed(lean_object* v_x_4810_, lean_object* v_prio_4811_, lean_object* v___f_4812_, lean_object* v___x_4813_, lean_object* v___f_4814_, lean_object* v_x_4815_, lean_object* v___y_4816_){
_start:
{
uint8_t v___x_1949__boxed_4817_; lean_object* v_res_4818_; 
v___x_1949__boxed_4817_ = lean_unbox(v___x_4813_);
v_res_4818_ = l_Std_Async_EAsync_raceAll___redArg___lam__2(v_x_4810_, v_prio_4811_, v___f_4812_, v___x_1949__boxed_4817_, v___f_4814_, v_x_4815_);
return v_res_4818_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5(lean_object* v___f_4823_, lean_object* v___f_4824_, lean_object* v_prio_4825_, lean_object* v___f_4826_, lean_object* v_a_4827_, lean_object* v_x_4828_){
_start:
{
uint8_t v___x_4830_; lean_object* v___x_4831_; lean_object* v___f_4832_; lean_object* v___x_4833_; lean_object* v___f_4834_; lean_object* v___x_4835_; lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; 
v___x_4830_ = 0;
v___x_4831_ = lean_box(v___x_4830_);
v___f_4832_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_4832_, 0, v___f_4823_);
lean_closure_set(v___f_4832_, 1, v___f_4824_);
lean_closure_set(v___f_4832_, 2, v___x_4831_);
v___x_4833_ = lean_box(v___x_4830_);
v___f_4834_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_4834_, 0, v_x_4828_);
lean_closure_set(v___f_4834_, 1, v_prio_4825_);
lean_closure_set(v___f_4834_, 2, v___f_4826_);
lean_closure_set(v___f_4834_, 3, v___x_4833_);
lean_closure_set(v___f_4834_, 4, v___f_4832_);
v___x_4835_ = lean_unsigned_to_nat(0u);
v___x_4836_ = lean_box(v___x_4830_);
v___x_4837_ = lean_st_ref_swap(v_a_4827_, v___x_4836_);
lean_dec(v___x_4837_);
v___x_4838_ = ((lean_object*)(l_Std_Async_EAsync_raceAll___redArg___lam__5___closed__1));
v___x_4839_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4835_, v___x_4830_, v___x_4838_, v___f_4834_);
return v___x_4839_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__5___boxed(lean_object* v___f_4840_, lean_object* v___f_4841_, lean_object* v_prio_4842_, lean_object* v___f_4843_, lean_object* v_a_4844_, lean_object* v_x_4845_, lean_object* v___y_4846_){
_start:
{
lean_object* v_res_4847_; 
v_res_4847_ = l_Std_Async_EAsync_raceAll___redArg___lam__5(v___f_4840_, v___f_4841_, v_prio_4842_, v___f_4843_, v_a_4844_, v_x_4845_);
lean_dec(v_a_4844_);
return v_res_4847_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__6(lean_object* v_a_4848_, lean_object* v___f_4849_, lean_object* v_x_4850_){
_start:
{
if (lean_ptr_tag(v_x_4850_) == 0)
{
lean_object* v_a_4852_; lean_object* v___x_4854_; uint8_t v_isShared_4855_; uint8_t v_isSharedCheck_4860_; 
lean_dec_ref(v___f_4849_);
v_a_4852_ = lean_ctor_get(v_x_4850_, 0);
v_isSharedCheck_4860_ = !lean_is_exclusive(v_x_4850_);
if (v_isSharedCheck_4860_ == 0)
{
v___x_4854_ = v_x_4850_;
v_isShared_4855_ = v_isSharedCheck_4860_;
goto v_resetjp_4853_;
}
else
{
lean_inc(v_a_4852_);
lean_dec(v_x_4850_);
v___x_4854_ = lean_box(0);
v_isShared_4855_ = v_isSharedCheck_4860_;
goto v_resetjp_4853_;
}
v_resetjp_4853_:
{
lean_object* v___x_4857_; 
if (v_isShared_4855_ == 0)
{
v___x_4857_ = v___x_4854_;
goto v_reusejp_4856_;
}
else
{
lean_object* v_reuseFailAlloc_4859_; 
v_reuseFailAlloc_4859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4859_, 0, v_a_4852_);
v___x_4857_ = v_reuseFailAlloc_4859_;
goto v_reusejp_4856_;
}
v_reusejp_4856_:
{
lean_object* v___x_4858_; 
v___x_4858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4858_, 0, v___x_4857_);
return v___x_4858_;
}
}
}
else
{
lean_object* v___x_4862_; uint8_t v_isShared_4863_; uint8_t v_isSharedCheck_4872_; 
v_isSharedCheck_4872_ = !lean_is_exclusive(v_x_4850_);
if (v_isSharedCheck_4872_ == 0)
{
lean_object* v_unused_4873_; 
v_unused_4873_ = lean_ctor_get(v_x_4850_, 0);
lean_dec(v_unused_4873_);
v___x_4862_ = v_x_4850_;
v_isShared_4863_ = v_isSharedCheck_4872_;
goto v_resetjp_4861_;
}
else
{
lean_dec(v_x_4850_);
v___x_4862_ = lean_box(0);
v_isShared_4863_ = v_isSharedCheck_4872_;
goto v_resetjp_4861_;
}
v_resetjp_4861_:
{
lean_object* v___x_4864_; uint8_t v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4868_; 
v___x_4864_ = lean_unsigned_to_nat(0u);
v___x_4865_ = 0;
v___x_4866_ = lean_st_ref_get(v_a_4848_);
if (v_isShared_4863_ == 0)
{
lean_ctor_set(v___x_4862_, 0, v___x_4866_);
v___x_4868_ = v___x_4862_;
goto v_reusejp_4867_;
}
else
{
lean_object* v_reuseFailAlloc_4871_; 
v_reuseFailAlloc_4871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4871_, 0, v___x_4866_);
v___x_4868_ = v_reuseFailAlloc_4871_;
goto v_reusejp_4867_;
}
v_reusejp_4867_:
{
lean_object* v___x_4869_; lean_object* v___x_4870_; 
v___x_4869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4869_, 0, v___x_4868_);
v___x_4870_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4864_, v___x_4865_, v___x_4869_, v___f_4849_);
return v___x_4870_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__6___boxed(lean_object* v_a_4874_, lean_object* v___f_4875_, lean_object* v_x_4876_, lean_object* v___y_4877_){
_start:
{
lean_object* v_res_4878_; 
v_res_4878_ = l_Std_Async_EAsync_raceAll___redArg___lam__6(v_a_4874_, v___f_4875_, v_x_4876_);
lean_dec(v_a_4874_);
return v_res_4878_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__7(lean_object* v___f_4879_, lean_object* v___f_4880_, lean_object* v_prio_4881_, lean_object* v___f_4882_, lean_object* v___f_4883_, lean_object* v_inst_4884_, lean_object* v_xs_4885_, lean_object* v_x_4886_){
_start:
{
if (lean_ptr_tag(v_x_4886_) == 0)
{
lean_object* v_a_4888_; lean_object* v___x_4890_; uint8_t v_isShared_4891_; uint8_t v_isSharedCheck_4896_; 
lean_dec(v_xs_4885_);
lean_dec_ref(v_inst_4884_);
lean_dec_ref(v___f_4883_);
lean_dec_ref(v___f_4882_);
lean_dec(v_prio_4881_);
lean_dec_ref(v___f_4880_);
lean_dec(v___f_4879_);
v_a_4888_ = lean_ctor_get(v_x_4886_, 0);
v_isSharedCheck_4896_ = !lean_is_exclusive(v_x_4886_);
if (v_isSharedCheck_4896_ == 0)
{
v___x_4890_ = v_x_4886_;
v_isShared_4891_ = v_isSharedCheck_4896_;
goto v_resetjp_4889_;
}
else
{
lean_inc(v_a_4888_);
lean_dec(v_x_4886_);
v___x_4890_ = lean_box(0);
v_isShared_4891_ = v_isSharedCheck_4896_;
goto v_resetjp_4889_;
}
v_resetjp_4889_:
{
lean_object* v___x_4893_; 
if (v_isShared_4891_ == 0)
{
v___x_4893_ = v___x_4890_;
goto v_reusejp_4892_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v_a_4888_);
v___x_4893_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4892_;
}
v_reusejp_4892_:
{
lean_object* v___x_4894_; 
v___x_4894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4894_, 0, v___x_4893_);
return v___x_4894_;
}
}
}
else
{
lean_object* v_a_4897_; lean_object* v___f_4898_; lean_object* v___f_4899_; lean_object* v___x_4900_; uint8_t v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; 
v_a_4897_ = lean_ctor_get(v_x_4886_, 0);
lean_inc_n(v_a_4897_, 2);
lean_dec_ref_known(v_x_4886_, 1);
v___f_4898_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__5___boxed), 7, 5);
lean_closure_set(v___f_4898_, 0, v___f_4879_);
lean_closure_set(v___f_4898_, 1, v___f_4880_);
lean_closure_set(v___f_4898_, 2, v_prio_4881_);
lean_closure_set(v___f_4898_, 3, v___f_4882_);
lean_closure_set(v___f_4898_, 4, v_a_4897_);
v___f_4899_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_4899_, 0, v_a_4897_);
lean_closure_set(v___f_4899_, 1, v___f_4883_);
v___x_4900_ = lean_unsigned_to_nat(0u);
v___x_4901_ = 0;
v___x_4902_ = lean_apply_3(v_inst_4884_, v_xs_4885_, v___f_4898_, lean_box(0));
v___x_4903_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4900_, v___x_4901_, v___x_4902_, v___f_4899_);
return v___x_4903_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__7___boxed(lean_object* v___f_4904_, lean_object* v___f_4905_, lean_object* v_prio_4906_, lean_object* v___f_4907_, lean_object* v___f_4908_, lean_object* v_inst_4909_, lean_object* v_xs_4910_, lean_object* v_x_4911_, lean_object* v___y_4912_){
_start:
{
lean_object* v_res_4913_; 
v_res_4913_ = l_Std_Async_EAsync_raceAll___redArg___lam__7(v___f_4904_, v___f_4905_, v_prio_4906_, v___f_4907_, v___f_4908_, v_inst_4909_, v_xs_4910_, v_x_4911_);
return v_res_4913_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__8(lean_object* v___f_4914_, lean_object* v___f_4915_, lean_object* v_onEmpty_4916_, lean_object* v___f_4917_, lean_object* v_prio_4918_, lean_object* v___f_4919_, lean_object* v_inst_4920_, lean_object* v_xs_4921_, lean_object* v_x_4922_){
_start:
{
if (lean_ptr_tag(v_x_4922_) == 0)
{
lean_object* v_a_4924_; lean_object* v___x_4926_; uint8_t v_isShared_4927_; uint8_t v_isSharedCheck_4932_; 
lean_dec(v_xs_4921_);
lean_dec_ref(v_inst_4920_);
lean_dec_ref(v___f_4919_);
lean_dec(v_prio_4918_);
lean_dec(v___f_4917_);
lean_dec(v_onEmpty_4916_);
lean_dec_ref(v___f_4915_);
lean_dec_ref(v___f_4914_);
v_a_4924_ = lean_ctor_get(v_x_4922_, 0);
v_isSharedCheck_4932_ = !lean_is_exclusive(v_x_4922_);
if (v_isSharedCheck_4932_ == 0)
{
v___x_4926_ = v_x_4922_;
v_isShared_4927_ = v_isSharedCheck_4932_;
goto v_resetjp_4925_;
}
else
{
lean_inc(v_a_4924_);
lean_dec(v_x_4922_);
v___x_4926_ = lean_box(0);
v_isShared_4927_ = v_isSharedCheck_4932_;
goto v_resetjp_4925_;
}
v_resetjp_4925_:
{
lean_object* v___x_4929_; 
if (v_isShared_4927_ == 0)
{
v___x_4929_ = v___x_4926_;
goto v_reusejp_4928_;
}
else
{
lean_object* v_reuseFailAlloc_4931_; 
v_reuseFailAlloc_4931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4931_, 0, v_a_4924_);
v___x_4929_ = v_reuseFailAlloc_4931_;
goto v_reusejp_4928_;
}
v_reusejp_4928_:
{
lean_object* v___x_4930_; 
v___x_4930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4930_, 0, v___x_4929_);
return v___x_4930_;
}
}
}
else
{
lean_object* v_a_4933_; lean_object* v___x_4935_; uint8_t v_isShared_4936_; uint8_t v_isSharedCheck_4952_; 
v_a_4933_ = lean_ctor_get(v_x_4922_, 0);
v_isSharedCheck_4952_ = !lean_is_exclusive(v_x_4922_);
if (v_isSharedCheck_4952_ == 0)
{
v___x_4935_ = v_x_4922_;
v_isShared_4936_ = v_isSharedCheck_4952_;
goto v_resetjp_4934_;
}
else
{
lean_inc(v_a_4933_);
lean_dec(v_x_4922_);
v___x_4935_ = lean_box(0);
v_isShared_4936_ = v_isSharedCheck_4952_;
goto v_resetjp_4934_;
}
v_resetjp_4934_:
{
lean_object* v___f_4937_; lean_object* v___f_4938_; lean_object* v___f_4939_; lean_object* v___f_4940_; lean_object* v___f_4941_; uint8_t v___x_4942_; lean_object* v___x_4943_; uint8_t v___x_4944_; lean_object* v___x_4945_; lean_object* v___x_4946_; lean_object* v___x_4948_; 
lean_inc(v_a_4933_);
v___f_4937_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_4937_, 0, v_a_4933_);
lean_closure_set(v___f_4937_, 1, v___f_4914_);
lean_closure_set(v___f_4937_, 2, v___f_4915_);
lean_inc_ref(v___f_4937_);
v___f_4938_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_4938_, 0, v___f_4937_);
v___f_4939_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__1___boxed), 5, 3);
lean_closure_set(v___f_4939_, 0, v___f_4937_);
lean_closure_set(v___f_4939_, 1, v_onEmpty_4916_);
lean_closure_set(v___f_4939_, 2, v___f_4938_);
v___f_4940_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_4940_, 0, v_a_4933_);
v___f_4941_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_4941_, 0, v___f_4917_);
lean_closure_set(v___f_4941_, 1, v___f_4940_);
lean_closure_set(v___f_4941_, 2, v_prio_4918_);
lean_closure_set(v___f_4941_, 3, v___f_4919_);
lean_closure_set(v___f_4941_, 4, v___f_4939_);
lean_closure_set(v___f_4941_, 5, v_inst_4920_);
lean_closure_set(v___f_4941_, 6, v_xs_4921_);
v___x_4942_ = 1;
v___x_4943_ = lean_unsigned_to_nat(0u);
v___x_4944_ = 0;
v___x_4945_ = lean_box(v___x_4942_);
v___x_4946_ = lean_st_mk_ref(v___x_4945_);
if (v_isShared_4936_ == 0)
{
lean_ctor_set(v___x_4935_, 0, v___x_4946_);
v___x_4948_ = v___x_4935_;
goto v_reusejp_4947_;
}
else
{
lean_object* v_reuseFailAlloc_4951_; 
v_reuseFailAlloc_4951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4951_, 0, v___x_4946_);
v___x_4948_ = v_reuseFailAlloc_4951_;
goto v_reusejp_4947_;
}
v_reusejp_4947_:
{
lean_object* v___x_4949_; lean_object* v___x_4950_; 
v___x_4949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4949_, 0, v___x_4948_);
v___x_4950_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4943_, v___x_4944_, v___x_4949_, v___f_4941_);
return v___x_4950_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___lam__8___boxed(lean_object* v___f_4953_, lean_object* v___f_4954_, lean_object* v_onEmpty_4955_, lean_object* v___f_4956_, lean_object* v_prio_4957_, lean_object* v___f_4958_, lean_object* v_inst_4959_, lean_object* v_xs_4960_, lean_object* v_x_4961_, lean_object* v___y_4962_){
_start:
{
lean_object* v_res_4963_; 
v_res_4963_ = l_Std_Async_EAsync_raceAll___redArg___lam__8(v___f_4953_, v___f_4954_, v_onEmpty_4955_, v___f_4956_, v_prio_4957_, v___f_4958_, v_inst_4959_, v_xs_4960_, v_x_4961_);
return v_res_4963_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg(lean_object* v_inst_4964_, lean_object* v_xs_4965_, lean_object* v_onEmpty_4966_, lean_object* v_prio_4967_){
_start:
{
lean_object* v___f_4969_; lean_object* v___f_4970_; lean_object* v___f_4971_; lean_object* v___f_4972_; lean_object* v___f_4973_; lean_object* v___x_4974_; uint8_t v___x_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; 
v___f_4969_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4970_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4971_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4972_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4973_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_4973_, 0, v___f_4971_);
lean_closure_set(v___f_4973_, 1, v___f_4970_);
lean_closure_set(v___f_4973_, 2, v_onEmpty_4966_);
lean_closure_set(v___f_4973_, 3, v___f_4972_);
lean_closure_set(v___f_4973_, 4, v_prio_4967_);
lean_closure_set(v___f_4973_, 5, v___f_4969_);
lean_closure_set(v___f_4973_, 6, v_inst_4964_);
lean_closure_set(v___f_4973_, 7, v_xs_4965_);
v___x_4974_ = lean_unsigned_to_nat(0u);
v___x_4975_ = 0;
v___x_4976_ = lean_io_promise_new();
v___x_4977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4977_, 0, v___x_4976_);
v___x_4978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4978_, 0, v___x_4977_);
v___x_4979_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_4974_, v___x_4975_, v___x_4978_, v___f_4973_);
return v___x_4979_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___redArg___boxed(lean_object* v_inst_4980_, lean_object* v_xs_4981_, lean_object* v_onEmpty_4982_, lean_object* v_prio_4983_, lean_object* v_a_4984_){
_start:
{
lean_object* v_res_4985_; 
v_res_4985_ = l_Std_Async_EAsync_raceAll___redArg(v_inst_4980_, v_xs_4981_, v_onEmpty_4982_, v_prio_4983_);
return v_res_4985_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll(lean_object* v_00_u03b1_4986_, lean_object* v_00_u03b5_4987_, lean_object* v_c_4988_, lean_object* v_inst_4989_, lean_object* v_inst_4990_, lean_object* v_xs_4991_, lean_object* v_onEmpty_4992_, lean_object* v_prio_4993_){
_start:
{
lean_object* v___f_4995_; lean_object* v___f_4996_; lean_object* v___f_4997_; lean_object* v___f_4998_; lean_object* v___f_4999_; lean_object* v___x_5000_; uint8_t v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; 
v___f_4995_ = ((lean_object*)(l_Std_Async_EAsync_asTask___redArg___closed__0));
v___f_4996_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__0));
v___f_4997_ = ((lean_object*)(l_Std_Async_EAsync_race___redArg___closed__1));
v___f_4998_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_4999_ = lean_alloc_closure((void*)(l_Std_Async_EAsync_raceAll___redArg___lam__8___boxed), 10, 8);
lean_closure_set(v___f_4999_, 0, v___f_4997_);
lean_closure_set(v___f_4999_, 1, v___f_4996_);
lean_closure_set(v___f_4999_, 2, v_onEmpty_4992_);
lean_closure_set(v___f_4999_, 3, v___f_4998_);
lean_closure_set(v___f_4999_, 4, v_prio_4993_);
lean_closure_set(v___f_4999_, 5, v___f_4995_);
lean_closure_set(v___f_4999_, 6, v_inst_4990_);
lean_closure_set(v___f_4999_, 7, v_xs_4991_);
v___x_5000_ = lean_unsigned_to_nat(0u);
v___x_5001_ = 0;
v___x_5002_ = lean_io_promise_new();
v___x_5003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5003_, 0, v___x_5002_);
v___x_5004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5004_, 0, v___x_5003_);
v___x_5005_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5000_, v___x_5001_, v___x_5004_, v___f_4999_);
return v___x_5005_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_EAsync_raceAll___boxed(lean_object* v_00_u03b1_5006_, lean_object* v_00_u03b5_5007_, lean_object* v_c_5008_, lean_object* v_inst_5009_, lean_object* v_inst_5010_, lean_object* v_xs_5011_, lean_object* v_onEmpty_5012_, lean_object* v_prio_5013_, lean_object* v_a_5014_){
_start:
{
lean_object* v_res_5015_; 
v_res_5015_ = l_Std_Async_EAsync_raceAll(v_00_u03b1_5006_, v_00_u03b5_5007_, v_c_5008_, v_inst_5009_, v_inst_5010_, v_xs_5011_, v_onEmpty_5012_, v_prio_5013_);
lean_dec(v_inst_5009_);
return v_res_5015_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___redArg(lean_object* v_x_5016_){
_start:
{
lean_object* v___x_5018_; 
v___x_5018_ = lean_apply_1(v_x_5016_, lean_box(0));
if (lean_ptr_tag(v___x_5018_) == 0)
{
lean_object* v_a_5019_; lean_object* v___x_5021_; uint8_t v_isShared_5022_; uint8_t v_isSharedCheck_5027_; 
v_a_5019_ = lean_ctor_get(v___x_5018_, 0);
v_isSharedCheck_5027_ = !lean_is_exclusive(v___x_5018_);
if (v_isSharedCheck_5027_ == 0)
{
v___x_5021_ = v___x_5018_;
v_isShared_5022_ = v_isSharedCheck_5027_;
goto v_resetjp_5020_;
}
else
{
lean_inc(v_a_5019_);
lean_dec(v___x_5018_);
v___x_5021_ = lean_box(0);
v_isShared_5022_ = v_isSharedCheck_5027_;
goto v_resetjp_5020_;
}
v_resetjp_5020_:
{
lean_object* v___x_5023_; lean_object* v___x_5025_; 
v___x_5023_ = lean_task_pure(v_a_5019_);
if (v_isShared_5022_ == 0)
{
lean_ctor_set(v___x_5021_, 0, v___x_5023_);
v___x_5025_ = v___x_5021_;
goto v_reusejp_5024_;
}
else
{
lean_object* v_reuseFailAlloc_5026_; 
v_reuseFailAlloc_5026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5026_, 0, v___x_5023_);
v___x_5025_ = v_reuseFailAlloc_5026_;
goto v_reusejp_5024_;
}
v_reusejp_5024_:
{
return v___x_5025_;
}
}
}
else
{
lean_object* v_a_5028_; lean_object* v___x_5030_; uint8_t v_isShared_5031_; uint8_t v_isSharedCheck_5035_; 
v_a_5028_ = lean_ctor_get(v___x_5018_, 0);
v_isSharedCheck_5035_ = !lean_is_exclusive(v___x_5018_);
if (v_isSharedCheck_5035_ == 0)
{
v___x_5030_ = v___x_5018_;
v_isShared_5031_ = v_isSharedCheck_5035_;
goto v_resetjp_5029_;
}
else
{
lean_inc(v_a_5028_);
lean_dec(v___x_5018_);
v___x_5030_ = lean_box(0);
v_isShared_5031_ = v_isSharedCheck_5035_;
goto v_resetjp_5029_;
}
v_resetjp_5029_:
{
lean_object* v___x_5033_; 
if (v_isShared_5031_ == 0)
{
lean_ctor_set_tag(v___x_5030_, 0);
v___x_5033_ = v___x_5030_;
goto v_reusejp_5032_;
}
else
{
lean_object* v_reuseFailAlloc_5034_; 
v_reuseFailAlloc_5034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5034_, 0, v_a_5028_);
v___x_5033_ = v_reuseFailAlloc_5034_;
goto v_reusejp_5032_;
}
v_reusejp_5032_:
{
return v___x_5033_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___redArg___boxed(lean_object* v_x_5036_, lean_object* v_a_5037_){
_start:
{
lean_object* v_res_5038_; 
v_res_5038_ = l_Std_Async_Async_toIO___redArg(v_x_5036_);
return v_res_5038_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO(lean_object* v_00_u03b1_5039_, lean_object* v_x_5040_){
_start:
{
lean_object* v___x_5042_; 
v___x_5042_ = lean_apply_1(v_x_5040_, lean_box(0));
if (lean_ptr_tag(v___x_5042_) == 0)
{
lean_object* v_a_5043_; lean_object* v___x_5045_; uint8_t v_isShared_5046_; uint8_t v_isSharedCheck_5051_; 
v_a_5043_ = lean_ctor_get(v___x_5042_, 0);
v_isSharedCheck_5051_ = !lean_is_exclusive(v___x_5042_);
if (v_isSharedCheck_5051_ == 0)
{
v___x_5045_ = v___x_5042_;
v_isShared_5046_ = v_isSharedCheck_5051_;
goto v_resetjp_5044_;
}
else
{
lean_inc(v_a_5043_);
lean_dec(v___x_5042_);
v___x_5045_ = lean_box(0);
v_isShared_5046_ = v_isSharedCheck_5051_;
goto v_resetjp_5044_;
}
v_resetjp_5044_:
{
lean_object* v___x_5047_; lean_object* v___x_5049_; 
v___x_5047_ = lean_task_pure(v_a_5043_);
if (v_isShared_5046_ == 0)
{
lean_ctor_set(v___x_5045_, 0, v___x_5047_);
v___x_5049_ = v___x_5045_;
goto v_reusejp_5048_;
}
else
{
lean_object* v_reuseFailAlloc_5050_; 
v_reuseFailAlloc_5050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5050_, 0, v___x_5047_);
v___x_5049_ = v_reuseFailAlloc_5050_;
goto v_reusejp_5048_;
}
v_reusejp_5048_:
{
return v___x_5049_;
}
}
}
else
{
lean_object* v_a_5052_; lean_object* v___x_5054_; uint8_t v_isShared_5055_; uint8_t v_isSharedCheck_5059_; 
v_a_5052_ = lean_ctor_get(v___x_5042_, 0);
v_isSharedCheck_5059_ = !lean_is_exclusive(v___x_5042_);
if (v_isSharedCheck_5059_ == 0)
{
v___x_5054_ = v___x_5042_;
v_isShared_5055_ = v_isSharedCheck_5059_;
goto v_resetjp_5053_;
}
else
{
lean_inc(v_a_5052_);
lean_dec(v___x_5042_);
v___x_5054_ = lean_box(0);
v_isShared_5055_ = v_isSharedCheck_5059_;
goto v_resetjp_5053_;
}
v_resetjp_5053_:
{
lean_object* v___x_5057_; 
if (v_isShared_5055_ == 0)
{
lean_ctor_set_tag(v___x_5054_, 0);
v___x_5057_ = v___x_5054_;
goto v_reusejp_5056_;
}
else
{
lean_object* v_reuseFailAlloc_5058_; 
v_reuseFailAlloc_5058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5058_, 0, v_a_5052_);
v___x_5057_ = v_reuseFailAlloc_5058_;
goto v_reusejp_5056_;
}
v_reusejp_5056_:
{
return v___x_5057_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_toIO___boxed(lean_object* v_00_u03b1_5060_, lean_object* v_x_5061_, lean_object* v_a_5062_){
_start:
{
lean_object* v_res_5063_; 
v_res_5063_ = l_Std_Async_Async_toIO(v_00_u03b1_5060_, v_x_5061_);
return v_res_5063_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_block___redArg(lean_object* v_x_5064_, lean_object* v_prio_5065_){
_start:
{
lean_object* v___f_5067_; lean_object* v___x_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; uint8_t v___x_5071_; lean_object* v___x_5072_; lean_object* v___x_5073_; 
v___f_5067_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___x_5068_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5068_, 0, lean_box(0));
lean_closure_set(v___x_5068_, 1, v_x_5064_);
v___x_5069_ = lean_io_as_task(v___x_5068_, v_prio_5065_);
v___x_5070_ = lean_unsigned_to_nat(0u);
v___x_5071_ = 1;
v___x_5072_ = lean_task_bind(v___x_5069_, v___f_5067_, v___x_5070_, v___x_5071_);
v___x_5073_ = lean_task_get_own(v___x_5072_);
if (lean_obj_tag(v___x_5073_) == 0)
{
lean_object* v_a_5074_; lean_object* v___x_5076_; uint8_t v_isShared_5077_; uint8_t v_isSharedCheck_5081_; 
v_a_5074_ = lean_ctor_get(v___x_5073_, 0);
v_isSharedCheck_5081_ = !lean_is_exclusive(v___x_5073_);
if (v_isSharedCheck_5081_ == 0)
{
v___x_5076_ = v___x_5073_;
v_isShared_5077_ = v_isSharedCheck_5081_;
goto v_resetjp_5075_;
}
else
{
lean_inc(v_a_5074_);
lean_dec(v___x_5073_);
v___x_5076_ = lean_box(0);
v_isShared_5077_ = v_isSharedCheck_5081_;
goto v_resetjp_5075_;
}
v_resetjp_5075_:
{
lean_object* v___x_5079_; 
if (v_isShared_5077_ == 0)
{
lean_ctor_set_tag(v___x_5076_, 1);
v___x_5079_ = v___x_5076_;
goto v_reusejp_5078_;
}
else
{
lean_object* v_reuseFailAlloc_5080_; 
v_reuseFailAlloc_5080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5080_, 0, v_a_5074_);
v___x_5079_ = v_reuseFailAlloc_5080_;
goto v_reusejp_5078_;
}
v_reusejp_5078_:
{
return v___x_5079_;
}
}
}
else
{
lean_object* v_a_5082_; lean_object* v___x_5084_; uint8_t v_isShared_5085_; uint8_t v_isSharedCheck_5089_; 
v_a_5082_ = lean_ctor_get(v___x_5073_, 0);
v_isSharedCheck_5089_ = !lean_is_exclusive(v___x_5073_);
if (v_isSharedCheck_5089_ == 0)
{
v___x_5084_ = v___x_5073_;
v_isShared_5085_ = v_isSharedCheck_5089_;
goto v_resetjp_5083_;
}
else
{
lean_inc(v_a_5082_);
lean_dec(v___x_5073_);
v___x_5084_ = lean_box(0);
v_isShared_5085_ = v_isSharedCheck_5089_;
goto v_resetjp_5083_;
}
v_resetjp_5083_:
{
lean_object* v___x_5087_; 
if (v_isShared_5085_ == 0)
{
lean_ctor_set_tag(v___x_5084_, 0);
v___x_5087_ = v___x_5084_;
goto v_reusejp_5086_;
}
else
{
lean_object* v_reuseFailAlloc_5088_; 
v_reuseFailAlloc_5088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5088_, 0, v_a_5082_);
v___x_5087_ = v_reuseFailAlloc_5088_;
goto v_reusejp_5086_;
}
v_reusejp_5086_:
{
return v___x_5087_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_block___redArg___boxed(lean_object* v_x_5090_, lean_object* v_prio_5091_, lean_object* v_a_5092_){
_start:
{
lean_object* v_res_5093_; 
v_res_5093_ = l_Std_Async_Async_block___redArg(v_x_5090_, v_prio_5091_);
return v_res_5093_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_block(lean_object* v_00_u03b1_5094_, lean_object* v_x_5095_, lean_object* v_prio_5096_){
_start:
{
lean_object* v___f_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; uint8_t v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; 
v___f_5098_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___x_5099_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5099_, 0, lean_box(0));
lean_closure_set(v___x_5099_, 1, v_x_5095_);
v___x_5100_ = lean_io_as_task(v___x_5099_, v_prio_5096_);
v___x_5101_ = lean_unsigned_to_nat(0u);
v___x_5102_ = 1;
v___x_5103_ = lean_task_bind(v___x_5100_, v___f_5098_, v___x_5101_, v___x_5102_);
v___x_5104_ = lean_task_get_own(v___x_5103_);
if (lean_obj_tag(v___x_5104_) == 0)
{
lean_object* v_a_5105_; lean_object* v___x_5107_; uint8_t v_isShared_5108_; uint8_t v_isSharedCheck_5112_; 
v_a_5105_ = lean_ctor_get(v___x_5104_, 0);
v_isSharedCheck_5112_ = !lean_is_exclusive(v___x_5104_);
if (v_isSharedCheck_5112_ == 0)
{
v___x_5107_ = v___x_5104_;
v_isShared_5108_ = v_isSharedCheck_5112_;
goto v_resetjp_5106_;
}
else
{
lean_inc(v_a_5105_);
lean_dec(v___x_5104_);
v___x_5107_ = lean_box(0);
v_isShared_5108_ = v_isSharedCheck_5112_;
goto v_resetjp_5106_;
}
v_resetjp_5106_:
{
lean_object* v___x_5110_; 
if (v_isShared_5108_ == 0)
{
lean_ctor_set_tag(v___x_5107_, 1);
v___x_5110_ = v___x_5107_;
goto v_reusejp_5109_;
}
else
{
lean_object* v_reuseFailAlloc_5111_; 
v_reuseFailAlloc_5111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5111_, 0, v_a_5105_);
v___x_5110_ = v_reuseFailAlloc_5111_;
goto v_reusejp_5109_;
}
v_reusejp_5109_:
{
return v___x_5110_;
}
}
}
else
{
lean_object* v_a_5113_; lean_object* v___x_5115_; uint8_t v_isShared_5116_; uint8_t v_isSharedCheck_5120_; 
v_a_5113_ = lean_ctor_get(v___x_5104_, 0);
v_isSharedCheck_5120_ = !lean_is_exclusive(v___x_5104_);
if (v_isSharedCheck_5120_ == 0)
{
v___x_5115_ = v___x_5104_;
v_isShared_5116_ = v_isSharedCheck_5120_;
goto v_resetjp_5114_;
}
else
{
lean_inc(v_a_5113_);
lean_dec(v___x_5104_);
v___x_5115_ = lean_box(0);
v_isShared_5116_ = v_isSharedCheck_5120_;
goto v_resetjp_5114_;
}
v_resetjp_5114_:
{
lean_object* v___x_5118_; 
if (v_isShared_5116_ == 0)
{
lean_ctor_set_tag(v___x_5115_, 0);
v___x_5118_ = v___x_5115_;
goto v_reusejp_5117_;
}
else
{
lean_object* v_reuseFailAlloc_5119_; 
v_reuseFailAlloc_5119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5119_, 0, v_a_5113_);
v___x_5118_ = v_reuseFailAlloc_5119_;
goto v_reusejp_5117_;
}
v_reusejp_5117_:
{
return v___x_5118_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_block___boxed(lean_object* v_00_u03b1_5121_, lean_object* v_x_5122_, lean_object* v_prio_5123_, lean_object* v_a_5124_){
_start:
{
lean_object* v_res_5125_; 
v_res_5125_ = l_Std_Async_Async_block(v_00_u03b1_5121_, v_x_5122_, v_prio_5123_);
return v_res_5125_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___lam__1(lean_object* v___f_5126_, lean_object* v_x_5127_){
_start:
{
if (lean_ptr_tag(v_x_5127_) == 0)
{
lean_object* v_a_5129_; lean_object* v___x_5131_; uint8_t v_isShared_5132_; uint8_t v_isSharedCheck_5137_; 
lean_dec_ref(v___f_5126_);
v_a_5129_ = lean_ctor_get(v_x_5127_, 0);
v_isSharedCheck_5137_ = !lean_is_exclusive(v_x_5127_);
if (v_isSharedCheck_5137_ == 0)
{
v___x_5131_ = v_x_5127_;
v_isShared_5132_ = v_isSharedCheck_5137_;
goto v_resetjp_5130_;
}
else
{
lean_inc(v_a_5129_);
lean_dec(v_x_5127_);
v___x_5131_ = lean_box(0);
v_isShared_5132_ = v_isSharedCheck_5137_;
goto v_resetjp_5130_;
}
v_resetjp_5130_:
{
lean_object* v___x_5134_; 
if (v_isShared_5132_ == 0)
{
v___x_5134_ = v___x_5131_;
goto v_reusejp_5133_;
}
else
{
lean_object* v_reuseFailAlloc_5136_; 
v_reuseFailAlloc_5136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5136_, 0, v_a_5129_);
v___x_5134_ = v_reuseFailAlloc_5136_;
goto v_reusejp_5133_;
}
v_reusejp_5133_:
{
lean_object* v___x_5135_; 
v___x_5135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5135_, 0, v___x_5134_);
return v___x_5135_;
}
}
}
else
{
lean_object* v_a_5138_; 
v_a_5138_ = lean_ctor_get(v_x_5127_, 0);
lean_inc(v_a_5138_);
lean_dec_ref_known(v_x_5127_, 1);
if (lean_obj_tag(v_a_5138_) == 0)
{
lean_object* v_a_5139_; lean_object* v___x_5141_; uint8_t v_isShared_5142_; uint8_t v_isSharedCheck_5147_; 
lean_dec_ref(v___f_5126_);
v_a_5139_ = lean_ctor_get(v_a_5138_, 0);
v_isSharedCheck_5147_ = !lean_is_exclusive(v_a_5138_);
if (v_isSharedCheck_5147_ == 0)
{
v___x_5141_ = v_a_5138_;
v_isShared_5142_ = v_isSharedCheck_5147_;
goto v_resetjp_5140_;
}
else
{
lean_inc(v_a_5139_);
lean_dec(v_a_5138_);
v___x_5141_ = lean_box(0);
v_isShared_5142_ = v_isSharedCheck_5147_;
goto v_resetjp_5140_;
}
v_resetjp_5140_:
{
lean_object* v___x_5144_; 
if (v_isShared_5142_ == 0)
{
v___x_5144_ = v___x_5141_;
goto v_reusejp_5143_;
}
else
{
lean_object* v_reuseFailAlloc_5146_; 
v_reuseFailAlloc_5146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5146_, 0, v_a_5139_);
v___x_5144_ = v_reuseFailAlloc_5146_;
goto v_reusejp_5143_;
}
v_reusejp_5143_:
{
lean_object* v___x_5145_; 
v___x_5145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5145_, 0, v___x_5144_);
return v___x_5145_;
}
}
}
else
{
lean_object* v_a_5148_; lean_object* v___x_5149_; lean_object* v___x_5150_; uint8_t v___x_5151_; lean_object* v___x_5152_; lean_object* v___x_5153_; 
v_a_5148_ = lean_ctor_get(v_a_5138_, 0);
lean_inc(v_a_5148_);
lean_dec_ref_known(v_a_5138_, 1);
v___x_5149_ = lean_io_promise_result_opt(v_a_5148_);
lean_dec(v_a_5148_);
v___x_5150_ = lean_unsigned_to_nat(0u);
v___x_5151_ = 1;
v___x_5152_ = lean_task_map(v___f_5126_, v___x_5149_, v___x_5150_, v___x_5151_);
v___x_5153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5153_, 0, v___x_5152_);
return v___x_5153_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___lam__1___boxed(lean_object* v___f_5154_, lean_object* v_x_5155_, lean_object* v___y_5156_){
_start:
{
lean_object* v_res_5157_; 
v_res_5157_ = l_Std_Async_Async_ofPromise___redArg___lam__1(v___f_5154_, v_x_5155_);
return v_res_5157_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg(lean_object* v_task_5158_, lean_object* v_error_5159_){
_start:
{
lean_object* v___f_5161_; lean_object* v___f_5162_; lean_object* v___x_5163_; uint8_t v___x_5164_; lean_object* v_val_5166_; lean_object* v___x_5170_; 
v___f_5161_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5161_, 0, v_error_5159_);
v___f_5162_ = lean_alloc_closure((void*)(l_Std_Async_Async_ofPromise___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_5162_, 0, v___f_5161_);
v___x_5163_ = lean_unsigned_to_nat(0u);
v___x_5164_ = 0;
v___x_5170_ = lean_apply_1(v_task_5158_, lean_box(0));
if (lean_ptr_tag(v___x_5170_) == 0)
{
lean_object* v_a_5171_; lean_object* v___x_5173_; uint8_t v_isShared_5174_; uint8_t v_isSharedCheck_5178_; 
v_a_5171_ = lean_ctor_get(v___x_5170_, 0);
v_isSharedCheck_5178_ = !lean_is_exclusive(v___x_5170_);
if (v_isSharedCheck_5178_ == 0)
{
v___x_5173_ = v___x_5170_;
v_isShared_5174_ = v_isSharedCheck_5178_;
goto v_resetjp_5172_;
}
else
{
lean_inc(v_a_5171_);
lean_dec(v___x_5170_);
v___x_5173_ = lean_box(0);
v_isShared_5174_ = v_isSharedCheck_5178_;
goto v_resetjp_5172_;
}
v_resetjp_5172_:
{
lean_object* v___x_5176_; 
if (v_isShared_5174_ == 0)
{
lean_ctor_set_tag(v___x_5173_, 1);
v___x_5176_ = v___x_5173_;
goto v_reusejp_5175_;
}
else
{
lean_object* v_reuseFailAlloc_5177_; 
v_reuseFailAlloc_5177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5177_, 0, v_a_5171_);
v___x_5176_ = v_reuseFailAlloc_5177_;
goto v_reusejp_5175_;
}
v_reusejp_5175_:
{
v_val_5166_ = v___x_5176_;
goto v___jp_5165_;
}
}
}
else
{
lean_object* v_a_5179_; lean_object* v___x_5181_; uint8_t v_isShared_5182_; uint8_t v_isSharedCheck_5186_; 
v_a_5179_ = lean_ctor_get(v___x_5170_, 0);
v_isSharedCheck_5186_ = !lean_is_exclusive(v___x_5170_);
if (v_isSharedCheck_5186_ == 0)
{
v___x_5181_ = v___x_5170_;
v_isShared_5182_ = v_isSharedCheck_5186_;
goto v_resetjp_5180_;
}
else
{
lean_inc(v_a_5179_);
lean_dec(v___x_5170_);
v___x_5181_ = lean_box(0);
v_isShared_5182_ = v_isSharedCheck_5186_;
goto v_resetjp_5180_;
}
v_resetjp_5180_:
{
lean_object* v___x_5184_; 
if (v_isShared_5182_ == 0)
{
lean_ctor_set_tag(v___x_5181_, 0);
v___x_5184_ = v___x_5181_;
goto v_reusejp_5183_;
}
else
{
lean_object* v_reuseFailAlloc_5185_; 
v_reuseFailAlloc_5185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5185_, 0, v_a_5179_);
v___x_5184_ = v_reuseFailAlloc_5185_;
goto v_reusejp_5183_;
}
v_reusejp_5183_:
{
v_val_5166_ = v___x_5184_;
goto v___jp_5165_;
}
}
}
v___jp_5165_:
{
lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; 
v___x_5167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5167_, 0, v_val_5166_);
v___x_5168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5168_, 0, v___x_5167_);
v___x_5169_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5163_, v___x_5164_, v___x_5168_, v___f_5162_);
return v___x_5169_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___redArg___boxed(lean_object* v_task_5187_, lean_object* v_error_5188_, lean_object* v_a_5189_){
_start:
{
lean_object* v_res_5190_; 
v_res_5190_ = l_Std_Async_Async_ofPromise___redArg(v_task_5187_, v_error_5188_);
return v_res_5190_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise(lean_object* v_00_u03b1_5191_, lean_object* v_task_5192_, lean_object* v_error_5193_){
_start:
{
lean_object* v___f_5195_; lean_object* v___f_5196_; lean_object* v___x_5197_; uint8_t v___x_5198_; lean_object* v_val_5200_; lean_object* v___x_5204_; 
v___f_5195_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPromise___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5195_, 0, v_error_5193_);
v___f_5196_ = lean_alloc_closure((void*)(l_Std_Async_Async_ofPromise___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_5196_, 0, v___f_5195_);
v___x_5197_ = lean_unsigned_to_nat(0u);
v___x_5198_ = 0;
v___x_5204_ = lean_apply_1(v_task_5192_, lean_box(0));
if (lean_ptr_tag(v___x_5204_) == 0)
{
lean_object* v_a_5205_; lean_object* v___x_5207_; uint8_t v_isShared_5208_; uint8_t v_isSharedCheck_5212_; 
v_a_5205_ = lean_ctor_get(v___x_5204_, 0);
v_isSharedCheck_5212_ = !lean_is_exclusive(v___x_5204_);
if (v_isSharedCheck_5212_ == 0)
{
v___x_5207_ = v___x_5204_;
v_isShared_5208_ = v_isSharedCheck_5212_;
goto v_resetjp_5206_;
}
else
{
lean_inc(v_a_5205_);
lean_dec(v___x_5204_);
v___x_5207_ = lean_box(0);
v_isShared_5208_ = v_isSharedCheck_5212_;
goto v_resetjp_5206_;
}
v_resetjp_5206_:
{
lean_object* v___x_5210_; 
if (v_isShared_5208_ == 0)
{
lean_ctor_set_tag(v___x_5207_, 1);
v___x_5210_ = v___x_5207_;
goto v_reusejp_5209_;
}
else
{
lean_object* v_reuseFailAlloc_5211_; 
v_reuseFailAlloc_5211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5211_, 0, v_a_5205_);
v___x_5210_ = v_reuseFailAlloc_5211_;
goto v_reusejp_5209_;
}
v_reusejp_5209_:
{
v_val_5200_ = v___x_5210_;
goto v___jp_5199_;
}
}
}
else
{
lean_object* v_a_5213_; lean_object* v___x_5215_; uint8_t v_isShared_5216_; uint8_t v_isSharedCheck_5220_; 
v_a_5213_ = lean_ctor_get(v___x_5204_, 0);
v_isSharedCheck_5220_ = !lean_is_exclusive(v___x_5204_);
if (v_isSharedCheck_5220_ == 0)
{
v___x_5215_ = v___x_5204_;
v_isShared_5216_ = v_isSharedCheck_5220_;
goto v_resetjp_5214_;
}
else
{
lean_inc(v_a_5213_);
lean_dec(v___x_5204_);
v___x_5215_ = lean_box(0);
v_isShared_5216_ = v_isSharedCheck_5220_;
goto v_resetjp_5214_;
}
v_resetjp_5214_:
{
lean_object* v___x_5218_; 
if (v_isShared_5216_ == 0)
{
lean_ctor_set_tag(v___x_5215_, 0);
v___x_5218_ = v___x_5215_;
goto v_reusejp_5217_;
}
else
{
lean_object* v_reuseFailAlloc_5219_; 
v_reuseFailAlloc_5219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5219_, 0, v_a_5213_);
v___x_5218_ = v_reuseFailAlloc_5219_;
goto v_reusejp_5217_;
}
v_reusejp_5217_:
{
v_val_5200_ = v___x_5218_;
goto v___jp_5199_;
}
}
}
v___jp_5199_:
{
lean_object* v___x_5201_; lean_object* v___x_5202_; lean_object* v___x_5203_; 
v___x_5201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5201_, 0, v_val_5200_);
v___x_5202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5202_, 0, v___x_5201_);
v___x_5203_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5197_, v___x_5198_, v___x_5202_, v___f_5196_);
return v___x_5203_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPromise___boxed(lean_object* v_00_u03b1_5221_, lean_object* v_task_5222_, lean_object* v_error_5223_, lean_object* v_a_5224_){
_start:
{
lean_object* v_res_5225_; 
v_res_5225_ = l_Std_Async_Async_ofPromise(v_00_u03b1_5221_, v_task_5222_, v_error_5223_);
return v_res_5225_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___redArg(lean_object* v_task_5226_){
_start:
{
lean_object* v___x_5228_; 
v___x_5228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5228_, 0, v_task_5226_);
return v___x_5228_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___redArg___boxed(lean_object* v_task_5229_, lean_object* v_a_5230_){
_start:
{
lean_object* v_res_5231_; 
v_res_5231_ = l_Std_Async_Async_ofAsyncTask___redArg(v_task_5229_);
return v_res_5231_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask(lean_object* v_00_u03b1_5232_, lean_object* v_task_5233_){
_start:
{
lean_object* v___x_5235_; 
v___x_5235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5235_, 0, v_task_5233_);
return v___x_5235_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofAsyncTask___boxed(lean_object* v_00_u03b1_5236_, lean_object* v_task_5237_, lean_object* v_a_5238_){
_start:
{
lean_object* v_res_5239_; 
v_res_5239_ = l_Std_Async_Async_ofAsyncTask(v_00_u03b1_5236_, v_task_5237_);
return v_res_5239_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__0(lean_object* v_a_5240_){
_start:
{
lean_object* v___x_5241_; 
v___x_5241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5241_, 0, v_a_5240_);
return v___x_5241_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1(lean_object* v___f_5242_, lean_object* v_x_5243_){
_start:
{
if (lean_ptr_tag(v_x_5243_) == 0)
{
lean_object* v_a_5245_; lean_object* v___x_5247_; uint8_t v_isShared_5248_; uint8_t v_isSharedCheck_5253_; 
lean_dec_ref(v___f_5242_);
v_a_5245_ = lean_ctor_get(v_x_5243_, 0);
v_isSharedCheck_5253_ = !lean_is_exclusive(v_x_5243_);
if (v_isSharedCheck_5253_ == 0)
{
v___x_5247_ = v_x_5243_;
v_isShared_5248_ = v_isSharedCheck_5253_;
goto v_resetjp_5246_;
}
else
{
lean_inc(v_a_5245_);
lean_dec(v_x_5243_);
v___x_5247_ = lean_box(0);
v_isShared_5248_ = v_isSharedCheck_5253_;
goto v_resetjp_5246_;
}
v_resetjp_5246_:
{
lean_object* v___x_5250_; 
if (v_isShared_5248_ == 0)
{
v___x_5250_ = v___x_5247_;
goto v_reusejp_5249_;
}
else
{
lean_object* v_reuseFailAlloc_5252_; 
v_reuseFailAlloc_5252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5252_, 0, v_a_5245_);
v___x_5250_ = v_reuseFailAlloc_5252_;
goto v_reusejp_5249_;
}
v_reusejp_5249_:
{
lean_object* v___x_5251_; 
v___x_5251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5251_, 0, v___x_5250_);
return v___x_5251_;
}
}
}
else
{
lean_object* v_a_5254_; 
v_a_5254_ = lean_ctor_get(v_x_5243_, 0);
lean_inc(v_a_5254_);
lean_dec_ref_known(v_x_5243_, 1);
if (lean_obj_tag(v_a_5254_) == 0)
{
lean_object* v_a_5255_; lean_object* v___x_5257_; uint8_t v_isShared_5258_; uint8_t v_isSharedCheck_5263_; 
lean_dec_ref(v___f_5242_);
v_a_5255_ = lean_ctor_get(v_a_5254_, 0);
v_isSharedCheck_5263_ = !lean_is_exclusive(v_a_5254_);
if (v_isSharedCheck_5263_ == 0)
{
v___x_5257_ = v_a_5254_;
v_isShared_5258_ = v_isSharedCheck_5263_;
goto v_resetjp_5256_;
}
else
{
lean_inc(v_a_5255_);
lean_dec(v_a_5254_);
v___x_5257_ = lean_box(0);
v_isShared_5258_ = v_isSharedCheck_5263_;
goto v_resetjp_5256_;
}
v_resetjp_5256_:
{
lean_object* v___x_5260_; 
if (v_isShared_5258_ == 0)
{
v___x_5260_ = v___x_5257_;
goto v_reusejp_5259_;
}
else
{
lean_object* v_reuseFailAlloc_5262_; 
v_reuseFailAlloc_5262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5262_, 0, v_a_5255_);
v___x_5260_ = v_reuseFailAlloc_5262_;
goto v_reusejp_5259_;
}
v_reusejp_5259_:
{
lean_object* v___x_5261_; 
v___x_5261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5261_, 0, v___x_5260_);
return v___x_5261_;
}
}
}
else
{
lean_object* v_a_5264_; lean_object* v___x_5265_; uint8_t v___x_5266_; lean_object* v___x_5267_; lean_object* v___x_5268_; 
v_a_5264_ = lean_ctor_get(v_a_5254_, 0);
lean_inc(v_a_5264_);
lean_dec_ref_known(v_a_5254_, 1);
v___x_5265_ = lean_unsigned_to_nat(0u);
v___x_5266_ = 1;
v___x_5267_ = lean_task_map(v___f_5242_, v_a_5264_, v___x_5265_, v___x_5266_);
v___x_5268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5268_, 0, v___x_5267_);
return v___x_5268_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___lam__1___boxed(lean_object* v___f_5269_, lean_object* v_x_5270_, lean_object* v___y_5271_){
_start:
{
lean_object* v_res_5272_; 
v_res_5272_ = l_Std_Async_Async_ofIOTask___redArg___lam__1(v___f_5269_, v_x_5270_);
return v_res_5272_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg(lean_object* v_task_5276_){
_start:
{
lean_object* v___f_5278_; lean_object* v___x_5279_; uint8_t v___x_5280_; lean_object* v_val_5282_; lean_object* v___x_5286_; 
v___f_5278_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__1));
v___x_5279_ = lean_unsigned_to_nat(0u);
v___x_5280_ = 0;
v___x_5286_ = lean_apply_1(v_task_5276_, lean_box(0));
if (lean_ptr_tag(v___x_5286_) == 0)
{
lean_object* v_a_5287_; lean_object* v___x_5289_; uint8_t v_isShared_5290_; uint8_t v_isSharedCheck_5294_; 
v_a_5287_ = lean_ctor_get(v___x_5286_, 0);
v_isSharedCheck_5294_ = !lean_is_exclusive(v___x_5286_);
if (v_isSharedCheck_5294_ == 0)
{
v___x_5289_ = v___x_5286_;
v_isShared_5290_ = v_isSharedCheck_5294_;
goto v_resetjp_5288_;
}
else
{
lean_inc(v_a_5287_);
lean_dec(v___x_5286_);
v___x_5289_ = lean_box(0);
v_isShared_5290_ = v_isSharedCheck_5294_;
goto v_resetjp_5288_;
}
v_resetjp_5288_:
{
lean_object* v___x_5292_; 
if (v_isShared_5290_ == 0)
{
lean_ctor_set_tag(v___x_5289_, 1);
v___x_5292_ = v___x_5289_;
goto v_reusejp_5291_;
}
else
{
lean_object* v_reuseFailAlloc_5293_; 
v_reuseFailAlloc_5293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5293_, 0, v_a_5287_);
v___x_5292_ = v_reuseFailAlloc_5293_;
goto v_reusejp_5291_;
}
v_reusejp_5291_:
{
v_val_5282_ = v___x_5292_;
goto v___jp_5281_;
}
}
}
else
{
lean_object* v_a_5295_; lean_object* v___x_5297_; uint8_t v_isShared_5298_; uint8_t v_isSharedCheck_5302_; 
v_a_5295_ = lean_ctor_get(v___x_5286_, 0);
v_isSharedCheck_5302_ = !lean_is_exclusive(v___x_5286_);
if (v_isSharedCheck_5302_ == 0)
{
v___x_5297_ = v___x_5286_;
v_isShared_5298_ = v_isSharedCheck_5302_;
goto v_resetjp_5296_;
}
else
{
lean_inc(v_a_5295_);
lean_dec(v___x_5286_);
v___x_5297_ = lean_box(0);
v_isShared_5298_ = v_isSharedCheck_5302_;
goto v_resetjp_5296_;
}
v_resetjp_5296_:
{
lean_object* v___x_5300_; 
if (v_isShared_5298_ == 0)
{
lean_ctor_set_tag(v___x_5297_, 0);
v___x_5300_ = v___x_5297_;
goto v_reusejp_5299_;
}
else
{
lean_object* v_reuseFailAlloc_5301_; 
v_reuseFailAlloc_5301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5301_, 0, v_a_5295_);
v___x_5300_ = v_reuseFailAlloc_5301_;
goto v_reusejp_5299_;
}
v_reusejp_5299_:
{
v_val_5282_ = v___x_5300_;
goto v___jp_5281_;
}
}
}
v___jp_5281_:
{
lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; 
v___x_5283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5283_, 0, v_val_5282_);
v___x_5284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5284_, 0, v___x_5283_);
v___x_5285_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5279_, v___x_5280_, v___x_5284_, v___f_5278_);
return v___x_5285_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___redArg___boxed(lean_object* v_task_5303_, lean_object* v_a_5304_){
_start:
{
lean_object* v_res_5305_; 
v_res_5305_ = l_Std_Async_Async_ofIOTask___redArg(v_task_5303_);
return v_res_5305_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask(lean_object* v_00_u03b1_5306_, lean_object* v_task_5307_){
_start:
{
lean_object* v___f_5309_; lean_object* v___x_5310_; uint8_t v___x_5311_; lean_object* v_val_5313_; lean_object* v___x_5317_; 
v___f_5309_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__1));
v___x_5310_ = lean_unsigned_to_nat(0u);
v___x_5311_ = 0;
v___x_5317_ = lean_apply_1(v_task_5307_, lean_box(0));
if (lean_ptr_tag(v___x_5317_) == 0)
{
lean_object* v_a_5318_; lean_object* v___x_5320_; uint8_t v_isShared_5321_; uint8_t v_isSharedCheck_5325_; 
v_a_5318_ = lean_ctor_get(v___x_5317_, 0);
v_isSharedCheck_5325_ = !lean_is_exclusive(v___x_5317_);
if (v_isSharedCheck_5325_ == 0)
{
v___x_5320_ = v___x_5317_;
v_isShared_5321_ = v_isSharedCheck_5325_;
goto v_resetjp_5319_;
}
else
{
lean_inc(v_a_5318_);
lean_dec(v___x_5317_);
v___x_5320_ = lean_box(0);
v_isShared_5321_ = v_isSharedCheck_5325_;
goto v_resetjp_5319_;
}
v_resetjp_5319_:
{
lean_object* v___x_5323_; 
if (v_isShared_5321_ == 0)
{
lean_ctor_set_tag(v___x_5320_, 1);
v___x_5323_ = v___x_5320_;
goto v_reusejp_5322_;
}
else
{
lean_object* v_reuseFailAlloc_5324_; 
v_reuseFailAlloc_5324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5324_, 0, v_a_5318_);
v___x_5323_ = v_reuseFailAlloc_5324_;
goto v_reusejp_5322_;
}
v_reusejp_5322_:
{
v_val_5313_ = v___x_5323_;
goto v___jp_5312_;
}
}
}
else
{
lean_object* v_a_5326_; lean_object* v___x_5328_; uint8_t v_isShared_5329_; uint8_t v_isSharedCheck_5333_; 
v_a_5326_ = lean_ctor_get(v___x_5317_, 0);
v_isSharedCheck_5333_ = !lean_is_exclusive(v___x_5317_);
if (v_isSharedCheck_5333_ == 0)
{
v___x_5328_ = v___x_5317_;
v_isShared_5329_ = v_isSharedCheck_5333_;
goto v_resetjp_5327_;
}
else
{
lean_inc(v_a_5326_);
lean_dec(v___x_5317_);
v___x_5328_ = lean_box(0);
v_isShared_5329_ = v_isSharedCheck_5333_;
goto v_resetjp_5327_;
}
v_resetjp_5327_:
{
lean_object* v___x_5331_; 
if (v_isShared_5329_ == 0)
{
lean_ctor_set_tag(v___x_5328_, 0);
v___x_5331_ = v___x_5328_;
goto v_reusejp_5330_;
}
else
{
lean_object* v_reuseFailAlloc_5332_; 
v_reuseFailAlloc_5332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5332_, 0, v_a_5326_);
v___x_5331_ = v_reuseFailAlloc_5332_;
goto v_reusejp_5330_;
}
v_reusejp_5330_:
{
v_val_5313_ = v___x_5331_;
goto v___jp_5312_;
}
}
}
v___jp_5312_:
{
lean_object* v___x_5314_; lean_object* v___x_5315_; lean_object* v___x_5316_; 
v___x_5314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5314_, 0, v_val_5313_);
v___x_5315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5315_, 0, v___x_5314_);
v___x_5316_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5310_, v___x_5311_, v___x_5315_, v___f_5309_);
return v___x_5316_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofIOTask___boxed(lean_object* v_00_u03b1_5334_, lean_object* v_task_5335_, lean_object* v_a_5336_){
_start:
{
lean_object* v_res_5337_; 
v_res_5337_ = l_Std_Async_Async_ofIOTask(v_00_u03b1_5334_, v_task_5335_);
return v_res_5337_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___redArg(lean_object* v_except_5338_){
_start:
{
lean_object* v___x_5340_; 
v___x_5340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5340_, 0, v_except_5338_);
return v___x_5340_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___redArg___boxed(lean_object* v_except_5341_, lean_object* v_a_5342_){
_start:
{
lean_object* v_res_5343_; 
v_res_5343_ = l_Std_Async_Async_ofExcept___redArg(v_except_5341_);
return v_res_5343_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept(lean_object* v_00_u03b1_5344_, lean_object* v_except_5345_){
_start:
{
lean_object* v___x_5347_; 
v___x_5347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5347_, 0, v_except_5345_);
return v___x_5347_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofExcept___boxed(lean_object* v_00_u03b1_5348_, lean_object* v_except_5349_, lean_object* v_a_5350_){
_start:
{
lean_object* v_res_5351_; 
v_res_5351_ = l_Std_Async_Async_ofExcept(v_00_u03b1_5348_, v_except_5349_);
return v_res_5351_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___redArg(lean_object* v_task_5352_){
_start:
{
lean_object* v___f_5354_; lean_object* v___x_5355_; uint8_t v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; 
v___f_5354_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5355_ = lean_unsigned_to_nat(0u);
v___x_5356_ = 1;
v___x_5357_ = lean_task_map(v___f_5354_, v_task_5352_, v___x_5355_, v___x_5356_);
v___x_5358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5358_, 0, v___x_5357_);
return v___x_5358_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___redArg___boxed(lean_object* v_task_5359_, lean_object* v_a_5360_){
_start:
{
lean_object* v_res_5361_; 
v_res_5361_ = l_Std_Async_Async_ofTask___redArg(v_task_5359_);
return v_res_5361_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask(lean_object* v_00_u03b1_5362_, lean_object* v_task_5363_){
_start:
{
lean_object* v___f_5365_; lean_object* v___x_5366_; uint8_t v___x_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; 
v___f_5365_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5366_ = lean_unsigned_to_nat(0u);
v___x_5367_ = 1;
v___x_5368_ = lean_task_map(v___f_5365_, v_task_5363_, v___x_5366_, v___x_5367_);
v___x_5369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5369_, 0, v___x_5368_);
return v___x_5369_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofTask___boxed(lean_object* v_00_u03b1_5370_, lean_object* v_task_5371_, lean_object* v_a_5372_){
_start:
{
lean_object* v_res_5373_; 
v_res_5373_ = l_Std_Async_Async_ofTask(v_00_u03b1_5370_, v_task_5371_);
return v_res_5373_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___redArg(lean_object* v_task_5374_, lean_object* v_error_5375_){
_start:
{
lean_object* v___f_5377_; lean_object* v___x_5378_; 
v___f_5377_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5377_, 0, v_error_5375_);
v___x_5378_ = lean_apply_1(v_task_5374_, lean_box(0));
if (lean_ptr_tag(v___x_5378_) == 0)
{
lean_object* v_a_5379_; lean_object* v___x_5381_; uint8_t v_isShared_5382_; uint8_t v_isSharedCheck_5390_; 
v_a_5379_ = lean_ctor_get(v___x_5378_, 0);
v_isSharedCheck_5390_ = !lean_is_exclusive(v___x_5378_);
if (v_isSharedCheck_5390_ == 0)
{
v___x_5381_ = v___x_5378_;
v_isShared_5382_ = v_isSharedCheck_5390_;
goto v_resetjp_5380_;
}
else
{
lean_inc(v_a_5379_);
lean_dec(v___x_5378_);
v___x_5381_ = lean_box(0);
v_isShared_5382_ = v_isSharedCheck_5390_;
goto v_resetjp_5380_;
}
v_resetjp_5380_:
{
lean_object* v___x_5383_; lean_object* v___x_5384_; uint8_t v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5388_; 
v___x_5383_ = lean_io_promise_result_opt(v_a_5379_);
lean_dec(v_a_5379_);
v___x_5384_ = lean_unsigned_to_nat(0u);
v___x_5385_ = 1;
v___x_5386_ = lean_task_map(v___f_5377_, v___x_5383_, v___x_5384_, v___x_5385_);
if (v_isShared_5382_ == 0)
{
lean_ctor_set_tag(v___x_5381_, 1);
lean_ctor_set(v___x_5381_, 0, v___x_5386_);
v___x_5388_ = v___x_5381_;
goto v_reusejp_5387_;
}
else
{
lean_object* v_reuseFailAlloc_5389_; 
v_reuseFailAlloc_5389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5389_, 0, v___x_5386_);
v___x_5388_ = v_reuseFailAlloc_5389_;
goto v_reusejp_5387_;
}
v_reusejp_5387_:
{
return v___x_5388_;
}
}
}
else
{
lean_object* v_a_5391_; lean_object* v___x_5393_; uint8_t v_isShared_5394_; uint8_t v_isSharedCheck_5399_; 
lean_dec_ref(v___f_5377_);
v_a_5391_ = lean_ctor_get(v___x_5378_, 0);
v_isSharedCheck_5399_ = !lean_is_exclusive(v___x_5378_);
if (v_isSharedCheck_5399_ == 0)
{
v___x_5393_ = v___x_5378_;
v_isShared_5394_ = v_isSharedCheck_5399_;
goto v_resetjp_5392_;
}
else
{
lean_inc(v_a_5391_);
lean_dec(v___x_5378_);
v___x_5393_ = lean_box(0);
v_isShared_5394_ = v_isSharedCheck_5399_;
goto v_resetjp_5392_;
}
v_resetjp_5392_:
{
lean_object* v___x_5396_; 
if (v_isShared_5394_ == 0)
{
lean_ctor_set_tag(v___x_5393_, 0);
v___x_5396_ = v___x_5393_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5398_; 
v_reuseFailAlloc_5398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5398_, 0, v_a_5391_);
v___x_5396_ = v_reuseFailAlloc_5398_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
lean_object* v___x_5397_; 
v___x_5397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5397_, 0, v___x_5396_);
return v___x_5397_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___redArg___boxed(lean_object* v_task_5400_, lean_object* v_error_5401_, lean_object* v_a_5402_){
_start:
{
lean_object* v_res_5403_; 
v_res_5403_ = l_Std_Async_Async_ofPurePromise___redArg(v_task_5400_, v_error_5401_);
return v_res_5403_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise(lean_object* v_00_u03b1_5404_, lean_object* v_task_5405_, lean_object* v_error_5406_){
_start:
{
lean_object* v___f_5408_; lean_object* v___x_5409_; 
v___f_5408_ = lean_alloc_closure((void*)(l_Std_Async_AsyncTask_ofPurePromise___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5408_, 0, v_error_5406_);
v___x_5409_ = lean_apply_1(v_task_5405_, lean_box(0));
if (lean_ptr_tag(v___x_5409_) == 0)
{
lean_object* v_a_5410_; lean_object* v___x_5412_; uint8_t v_isShared_5413_; uint8_t v_isSharedCheck_5421_; 
v_a_5410_ = lean_ctor_get(v___x_5409_, 0);
v_isSharedCheck_5421_ = !lean_is_exclusive(v___x_5409_);
if (v_isSharedCheck_5421_ == 0)
{
v___x_5412_ = v___x_5409_;
v_isShared_5413_ = v_isSharedCheck_5421_;
goto v_resetjp_5411_;
}
else
{
lean_inc(v_a_5410_);
lean_dec(v___x_5409_);
v___x_5412_ = lean_box(0);
v_isShared_5413_ = v_isSharedCheck_5421_;
goto v_resetjp_5411_;
}
v_resetjp_5411_:
{
lean_object* v___x_5414_; lean_object* v___x_5415_; uint8_t v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5419_; 
v___x_5414_ = lean_io_promise_result_opt(v_a_5410_);
lean_dec(v_a_5410_);
v___x_5415_ = lean_unsigned_to_nat(0u);
v___x_5416_ = 1;
v___x_5417_ = lean_task_map(v___f_5408_, v___x_5414_, v___x_5415_, v___x_5416_);
if (v_isShared_5413_ == 0)
{
lean_ctor_set_tag(v___x_5412_, 1);
lean_ctor_set(v___x_5412_, 0, v___x_5417_);
v___x_5419_ = v___x_5412_;
goto v_reusejp_5418_;
}
else
{
lean_object* v_reuseFailAlloc_5420_; 
v_reuseFailAlloc_5420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5420_, 0, v___x_5417_);
v___x_5419_ = v_reuseFailAlloc_5420_;
goto v_reusejp_5418_;
}
v_reusejp_5418_:
{
return v___x_5419_;
}
}
}
else
{
lean_object* v_a_5422_; lean_object* v___x_5424_; uint8_t v_isShared_5425_; uint8_t v_isSharedCheck_5430_; 
lean_dec_ref(v___f_5408_);
v_a_5422_ = lean_ctor_get(v___x_5409_, 0);
v_isSharedCheck_5430_ = !lean_is_exclusive(v___x_5409_);
if (v_isSharedCheck_5430_ == 0)
{
v___x_5424_ = v___x_5409_;
v_isShared_5425_ = v_isSharedCheck_5430_;
goto v_resetjp_5423_;
}
else
{
lean_inc(v_a_5422_);
lean_dec(v___x_5409_);
v___x_5424_ = lean_box(0);
v_isShared_5425_ = v_isSharedCheck_5430_;
goto v_resetjp_5423_;
}
v_resetjp_5423_:
{
lean_object* v___x_5427_; 
if (v_isShared_5425_ == 0)
{
lean_ctor_set_tag(v___x_5424_, 0);
v___x_5427_ = v___x_5424_;
goto v_reusejp_5426_;
}
else
{
lean_object* v_reuseFailAlloc_5429_; 
v_reuseFailAlloc_5429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5429_, 0, v_a_5422_);
v___x_5427_ = v_reuseFailAlloc_5429_;
goto v_reusejp_5426_;
}
v_reusejp_5426_:
{
lean_object* v___x_5428_; 
v___x_5428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5428_, 0, v___x_5427_);
return v___x_5428_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_ofPurePromise___boxed(lean_object* v_00_u03b1_5431_, lean_object* v_task_5432_, lean_object* v_error_5433_, lean_object* v_a_5434_){
_start:
{
lean_object* v_res_5435_; 
v_res_5435_ = l_Std_Async_Async_ofPurePromise(v_00_u03b1_5431_, v_task_5432_, v_error_5433_);
return v_res_5435_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg(lean_object* v_t_5437_){
_start:
{
lean_object* v___x_5439_; 
v___x_5439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5439_, 0, v_t_5437_);
return v___x_5439_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg___boxed(lean_object* v_t_5440_, lean_object* v_a_5441_){
_start:
{
lean_object* v_res_5442_; 
v_res_5442_ = l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___redArg(v_t_5440_);
return v_res_5442_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1(lean_object* v_00_u03b1_5443_, lean_object* v_t_5444_){
_start:
{
lean_object* v___x_5446_; 
v___x_5446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5446_, 0, v_t_5444_);
return v___x_5446_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1___boxed(lean_object* v_00_u03b1_5447_, lean_object* v_t_5448_, lean_object* v_a_5449_){
_start:
{
lean_object* v_res_5450_; 
v_res_5450_ = l_Std_Async_Async_instMonadAwaitAsyncTask___aux__1(v_00_u03b1_5447_, v_t_5448_);
return v_res_5450_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg(lean_object* v_t_5453_){
_start:
{
lean_object* v___f_5455_; lean_object* v___x_5456_; lean_object* v___x_5457_; uint8_t v___x_5458_; lean_object* v___x_5459_; lean_object* v___x_5460_; 
v___f_5455_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5456_ = l_IO_Promise_result_x21___redArg(v_t_5453_);
v___x_5457_ = lean_unsigned_to_nat(0u);
v___x_5458_ = 1;
v___x_5459_ = lean_task_map(v___f_5455_, v___x_5456_, v___x_5457_, v___x_5458_);
v___x_5460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5460_, 0, v___x_5459_);
return v___x_5460_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg___boxed(lean_object* v_t_5461_, lean_object* v_a_5462_){
_start:
{
lean_object* v_res_5463_; 
v_res_5463_ = l_Std_Async_Async_instMonadAwaitPromise___aux__1___redArg(v_t_5461_);
lean_dec(v_t_5461_);
return v_res_5463_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1(lean_object* v_00_u03b1_5464_, lean_object* v_t_5465_){
_start:
{
lean_object* v___f_5467_; lean_object* v___x_5468_; lean_object* v___x_5469_; uint8_t v___x_5470_; lean_object* v___x_5471_; lean_object* v___x_5472_; 
v___f_5467_ = ((lean_object*)(l_Std_Async_Async_ofIOTask___redArg___closed__0));
v___x_5468_ = l_IO_Promise_result_x21___redArg(v_t_5465_);
v___x_5469_ = lean_unsigned_to_nat(0u);
v___x_5470_ = 1;
v___x_5471_ = lean_task_map(v___f_5467_, v___x_5468_, v___x_5469_, v___x_5470_);
v___x_5472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5472_, 0, v___x_5471_);
return v___x_5472_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_instMonadAwaitPromise___aux__1___boxed(lean_object* v_00_u03b1_5473_, lean_object* v_t_5474_, lean_object* v_a_5475_){
_start:
{
lean_object* v_res_5476_; 
v_res_5476_ = l_Std_Async_Async_instMonadAwaitPromise___aux__1(v_00_u03b1_5473_, v_t_5474_);
lean_dec(v_t_5474_);
return v_res_5476_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__1(lean_object* v_a_5479_, lean_object* v_x_5480_){
_start:
{
if (lean_ptr_tag(v_x_5480_) == 0)
{
lean_object* v_a_5482_; lean_object* v___x_5484_; uint8_t v_isShared_5485_; uint8_t v_isSharedCheck_5490_; 
lean_dec(v_a_5479_);
v_a_5482_ = lean_ctor_get(v_x_5480_, 0);
v_isSharedCheck_5490_ = !lean_is_exclusive(v_x_5480_);
if (v_isSharedCheck_5490_ == 0)
{
v___x_5484_ = v_x_5480_;
v_isShared_5485_ = v_isSharedCheck_5490_;
goto v_resetjp_5483_;
}
else
{
lean_inc(v_a_5482_);
lean_dec(v_x_5480_);
v___x_5484_ = lean_box(0);
v_isShared_5485_ = v_isSharedCheck_5490_;
goto v_resetjp_5483_;
}
v_resetjp_5483_:
{
lean_object* v___x_5487_; 
if (v_isShared_5485_ == 0)
{
v___x_5487_ = v___x_5484_;
goto v_reusejp_5486_;
}
else
{
lean_object* v_reuseFailAlloc_5489_; 
v_reuseFailAlloc_5489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5489_, 0, v_a_5482_);
v___x_5487_ = v_reuseFailAlloc_5489_;
goto v_reusejp_5486_;
}
v_reusejp_5486_:
{
lean_object* v___x_5488_; 
v___x_5488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5488_, 0, v___x_5487_);
return v___x_5488_;
}
}
}
else
{
lean_object* v_a_5491_; lean_object* v___x_5493_; uint8_t v_isShared_5494_; uint8_t v_isSharedCheck_5500_; 
v_a_5491_ = lean_ctor_get(v_x_5480_, 0);
v_isSharedCheck_5500_ = !lean_is_exclusive(v_x_5480_);
if (v_isSharedCheck_5500_ == 0)
{
v___x_5493_ = v_x_5480_;
v_isShared_5494_ = v_isSharedCheck_5500_;
goto v_resetjp_5492_;
}
else
{
lean_inc(v_a_5491_);
lean_dec(v_x_5480_);
v___x_5493_ = lean_box(0);
v_isShared_5494_ = v_isSharedCheck_5500_;
goto v_resetjp_5492_;
}
v_resetjp_5492_:
{
lean_object* v___x_5495_; lean_object* v___x_5497_; 
v___x_5495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5495_, 0, v_a_5479_);
lean_ctor_set(v___x_5495_, 1, v_a_5491_);
if (v_isShared_5494_ == 0)
{
lean_ctor_set(v___x_5493_, 0, v___x_5495_);
v___x_5497_ = v___x_5493_;
goto v_reusejp_5496_;
}
else
{
lean_object* v_reuseFailAlloc_5499_; 
v_reuseFailAlloc_5499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5499_, 0, v___x_5495_);
v___x_5497_ = v_reuseFailAlloc_5499_;
goto v_reusejp_5496_;
}
v_reusejp_5496_:
{
lean_object* v___x_5498_; 
v___x_5498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5498_, 0, v___x_5497_);
return v___x_5498_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__1___boxed(lean_object* v_a_5501_, lean_object* v_x_5502_, lean_object* v___y_5503_){
_start:
{
lean_object* v_res_5504_; 
v_res_5504_ = l_Std_Async_Async_concurrently___redArg___lam__1(v_a_5501_, v_x_5502_);
return v_res_5504_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__0(lean_object* v_a_5505_, lean_object* v_x_5506_){
_start:
{
if (lean_ptr_tag(v_x_5506_) == 0)
{
lean_object* v_a_5508_; lean_object* v___x_5510_; uint8_t v_isShared_5511_; uint8_t v_isSharedCheck_5516_; 
lean_dec_ref(v_a_5505_);
v_a_5508_ = lean_ctor_get(v_x_5506_, 0);
v_isSharedCheck_5516_ = !lean_is_exclusive(v_x_5506_);
if (v_isSharedCheck_5516_ == 0)
{
v___x_5510_ = v_x_5506_;
v_isShared_5511_ = v_isSharedCheck_5516_;
goto v_resetjp_5509_;
}
else
{
lean_inc(v_a_5508_);
lean_dec(v_x_5506_);
v___x_5510_ = lean_box(0);
v_isShared_5511_ = v_isSharedCheck_5516_;
goto v_resetjp_5509_;
}
v_resetjp_5509_:
{
lean_object* v___x_5513_; 
if (v_isShared_5511_ == 0)
{
v___x_5513_ = v___x_5510_;
goto v_reusejp_5512_;
}
else
{
lean_object* v_reuseFailAlloc_5515_; 
v_reuseFailAlloc_5515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5515_, 0, v_a_5508_);
v___x_5513_ = v_reuseFailAlloc_5515_;
goto v_reusejp_5512_;
}
v_reusejp_5512_:
{
lean_object* v___x_5514_; 
v___x_5514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5514_, 0, v___x_5513_);
return v___x_5514_;
}
}
}
else
{
lean_object* v_a_5517_; lean_object* v___f_5518_; lean_object* v___x_5519_; uint8_t v___x_5520_; lean_object* v___x_5521_; lean_object* v___x_5522_; 
v_a_5517_ = lean_ctor_get(v_x_5506_, 0);
lean_inc(v_a_5517_);
lean_dec_ref_known(v_x_5506_, 1);
v___f_5518_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_5518_, 0, v_a_5517_);
v___x_5519_ = lean_unsigned_to_nat(0u);
v___x_5520_ = 0;
v___x_5521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5521_, 0, v_a_5505_);
v___x_5522_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5519_, v___x_5520_, v___x_5521_, v___f_5518_);
return v___x_5522_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__0___boxed(lean_object* v_a_5523_, lean_object* v_x_5524_, lean_object* v___y_5525_){
_start:
{
lean_object* v_res_5526_; 
v_res_5526_ = l_Std_Async_Async_concurrently___redArg___lam__0(v_a_5523_, v_x_5524_);
return v_res_5526_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__2(lean_object* v_a_5527_, lean_object* v_x_5528_){
_start:
{
if (lean_ptr_tag(v_x_5528_) == 0)
{
lean_object* v_a_5530_; lean_object* v___x_5532_; uint8_t v_isShared_5533_; uint8_t v_isSharedCheck_5538_; 
lean_dec_ref(v_a_5527_);
v_a_5530_ = lean_ctor_get(v_x_5528_, 0);
v_isSharedCheck_5538_ = !lean_is_exclusive(v_x_5528_);
if (v_isSharedCheck_5538_ == 0)
{
v___x_5532_ = v_x_5528_;
v_isShared_5533_ = v_isSharedCheck_5538_;
goto v_resetjp_5531_;
}
else
{
lean_inc(v_a_5530_);
lean_dec(v_x_5528_);
v___x_5532_ = lean_box(0);
v_isShared_5533_ = v_isSharedCheck_5538_;
goto v_resetjp_5531_;
}
v_resetjp_5531_:
{
lean_object* v___x_5535_; 
if (v_isShared_5533_ == 0)
{
v___x_5535_ = v___x_5532_;
goto v_reusejp_5534_;
}
else
{
lean_object* v_reuseFailAlloc_5537_; 
v_reuseFailAlloc_5537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5537_, 0, v_a_5530_);
v___x_5535_ = v_reuseFailAlloc_5537_;
goto v_reusejp_5534_;
}
v_reusejp_5534_:
{
lean_object* v___x_5536_; 
v___x_5536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5536_, 0, v___x_5535_);
return v___x_5536_;
}
}
}
else
{
lean_object* v_a_5539_; lean_object* v___f_5540_; lean_object* v___x_5541_; uint8_t v___x_5542_; lean_object* v___x_5543_; lean_object* v___x_5544_; 
v_a_5539_ = lean_ctor_get(v_x_5528_, 0);
lean_inc(v_a_5539_);
lean_dec_ref_known(v_x_5528_, 1);
v___f_5540_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5540_, 0, v_a_5539_);
v___x_5541_ = lean_unsigned_to_nat(0u);
v___x_5542_ = 0;
v___x_5543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5543_, 0, v_a_5527_);
v___x_5544_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5541_, v___x_5542_, v___x_5543_, v___f_5540_);
return v___x_5544_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__2___boxed(lean_object* v_a_5545_, lean_object* v_x_5546_, lean_object* v___y_5547_){
_start:
{
lean_object* v_res_5548_; 
v_res_5548_ = l_Std_Async_Async_concurrently___redArg___lam__2(v_a_5545_, v_x_5546_);
return v_res_5548_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__3(lean_object* v_y_5549_, lean_object* v_prio_5550_, lean_object* v___f_5551_, lean_object* v_x_5552_){
_start:
{
if (lean_ptr_tag(v_x_5552_) == 0)
{
lean_object* v_a_5554_; lean_object* v___x_5556_; uint8_t v_isShared_5557_; uint8_t v_isSharedCheck_5562_; 
lean_dec_ref(v___f_5551_);
lean_dec(v_prio_5550_);
lean_dec_ref(v_y_5549_);
v_a_5554_ = lean_ctor_get(v_x_5552_, 0);
v_isSharedCheck_5562_ = !lean_is_exclusive(v_x_5552_);
if (v_isSharedCheck_5562_ == 0)
{
v___x_5556_ = v_x_5552_;
v_isShared_5557_ = v_isSharedCheck_5562_;
goto v_resetjp_5555_;
}
else
{
lean_inc(v_a_5554_);
lean_dec(v_x_5552_);
v___x_5556_ = lean_box(0);
v_isShared_5557_ = v_isSharedCheck_5562_;
goto v_resetjp_5555_;
}
v_resetjp_5555_:
{
lean_object* v___x_5559_; 
if (v_isShared_5557_ == 0)
{
v___x_5559_ = v___x_5556_;
goto v_reusejp_5558_;
}
else
{
lean_object* v_reuseFailAlloc_5561_; 
v_reuseFailAlloc_5561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5561_, 0, v_a_5554_);
v___x_5559_ = v_reuseFailAlloc_5561_;
goto v_reusejp_5558_;
}
v_reusejp_5558_:
{
lean_object* v___x_5560_; 
v___x_5560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5560_, 0, v___x_5559_);
return v___x_5560_;
}
}
}
else
{
lean_object* v_a_5563_; lean_object* v___x_5565_; uint8_t v_isShared_5566_; uint8_t v_isSharedCheck_5579_; 
v_a_5563_ = lean_ctor_get(v_x_5552_, 0);
v_isSharedCheck_5579_ = !lean_is_exclusive(v_x_5552_);
if (v_isSharedCheck_5579_ == 0)
{
v___x_5565_ = v_x_5552_;
v_isShared_5566_ = v_isSharedCheck_5579_;
goto v_resetjp_5564_;
}
else
{
lean_inc(v_a_5563_);
lean_dec(v_x_5552_);
v___x_5565_ = lean_box(0);
v_isShared_5566_ = v_isSharedCheck_5579_;
goto v_resetjp_5564_;
}
v_resetjp_5564_:
{
lean_object* v___f_5567_; lean_object* v___x_5568_; uint8_t v___x_5569_; lean_object* v___x_5570_; lean_object* v___x_5571_; uint8_t v___x_5572_; lean_object* v___x_5573_; lean_object* v___x_5575_; 
v___f_5567_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__2___boxed), 3, 1);
lean_closure_set(v___f_5567_, 0, v_a_5563_);
v___x_5568_ = lean_unsigned_to_nat(0u);
v___x_5569_ = 0;
v___x_5570_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5570_, 0, lean_box(0));
lean_closure_set(v___x_5570_, 1, v_y_5549_);
v___x_5571_ = lean_io_as_task(v___x_5570_, v_prio_5550_);
v___x_5572_ = 1;
v___x_5573_ = lean_task_bind(v___x_5571_, v___f_5551_, v___x_5568_, v___x_5572_);
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 0, v___x_5573_);
v___x_5575_ = v___x_5565_;
goto v_reusejp_5574_;
}
else
{
lean_object* v_reuseFailAlloc_5578_; 
v_reuseFailAlloc_5578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5578_, 0, v___x_5573_);
v___x_5575_ = v_reuseFailAlloc_5578_;
goto v_reusejp_5574_;
}
v_reusejp_5574_:
{
lean_object* v___x_5576_; lean_object* v___x_5577_; 
v___x_5576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5576_, 0, v___x_5575_);
v___x_5577_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5568_, v___x_5569_, v___x_5576_, v___f_5567_);
return v___x_5577_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___lam__3___boxed(lean_object* v_y_5580_, lean_object* v_prio_5581_, lean_object* v___f_5582_, lean_object* v_x_5583_, lean_object* v___y_5584_){
_start:
{
lean_object* v_res_5585_; 
v_res_5585_ = l_Std_Async_Async_concurrently___redArg___lam__3(v_y_5580_, v_prio_5581_, v___f_5582_, v_x_5583_);
return v_res_5585_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg(lean_object* v_x_5586_, lean_object* v_y_5587_, lean_object* v_prio_5588_){
_start:
{
lean_object* v___f_5590_; lean_object* v___f_5591_; lean_object* v___x_5592_; uint8_t v___x_5593_; lean_object* v___x_5594_; lean_object* v___x_5595_; uint8_t v___x_5596_; lean_object* v___x_5597_; lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___x_5600_; 
v___f_5590_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
lean_inc(v_prio_5588_);
v___f_5591_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_5591_, 0, v_y_5587_);
lean_closure_set(v___f_5591_, 1, v_prio_5588_);
lean_closure_set(v___f_5591_, 2, v___f_5590_);
v___x_5592_ = lean_unsigned_to_nat(0u);
v___x_5593_ = 0;
v___x_5594_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5594_, 0, lean_box(0));
lean_closure_set(v___x_5594_, 1, v_x_5586_);
v___x_5595_ = lean_io_as_task(v___x_5594_, v_prio_5588_);
v___x_5596_ = 1;
v___x_5597_ = lean_task_bind(v___x_5595_, v___f_5590_, v___x_5592_, v___x_5596_);
v___x_5598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5598_, 0, v___x_5597_);
v___x_5599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5599_, 0, v___x_5598_);
v___x_5600_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5592_, v___x_5593_, v___x_5599_, v___f_5591_);
return v___x_5600_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___redArg___boxed(lean_object* v_x_5601_, lean_object* v_y_5602_, lean_object* v_prio_5603_, lean_object* v_a_5604_){
_start:
{
lean_object* v_res_5605_; 
v_res_5605_ = l_Std_Async_Async_concurrently___redArg(v_x_5601_, v_y_5602_, v_prio_5603_);
return v_res_5605_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently(lean_object* v_00_u03b1_5606_, lean_object* v_00_u03b2_5607_, lean_object* v_x_5608_, lean_object* v_y_5609_, lean_object* v_prio_5610_){
_start:
{
lean_object* v___f_5612_; lean_object* v___f_5613_; lean_object* v___x_5614_; uint8_t v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; uint8_t v___x_5618_; lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; 
v___f_5612_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
lean_inc(v_prio_5610_);
v___f_5613_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrently___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_5613_, 0, v_y_5609_);
lean_closure_set(v___f_5613_, 1, v_prio_5610_);
lean_closure_set(v___f_5613_, 2, v___f_5612_);
v___x_5614_ = lean_unsigned_to_nat(0u);
v___x_5615_ = 0;
v___x_5616_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5616_, 0, lean_box(0));
lean_closure_set(v___x_5616_, 1, v_x_5608_);
v___x_5617_ = lean_io_as_task(v___x_5616_, v_prio_5610_);
v___x_5618_ = 1;
v___x_5619_ = lean_task_bind(v___x_5617_, v___f_5612_, v___x_5614_, v___x_5618_);
v___x_5620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5620_, 0, v___x_5619_);
v___x_5621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5621_, 0, v___x_5620_);
v___x_5622_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5614_, v___x_5615_, v___x_5621_, v___f_5613_);
return v___x_5622_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrently___boxed(lean_object* v_00_u03b1_5623_, lean_object* v_00_u03b2_5624_, lean_object* v_x_5625_, lean_object* v_y_5626_, lean_object* v_prio_5627_, lean_object* v_a_5628_){
_start:
{
lean_object* v_res_5629_; 
v_res_5629_ = l_Std_Async_Async_concurrently(v_00_u03b1_5623_, v_00_u03b2_5624_, v_x_5625_, v_y_5626_, v_prio_5627_);
return v_res_5629_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__1(lean_object* v_x_5630_){
_start:
{
if (lean_ptr_tag(v_x_5630_) == 0)
{
lean_object* v_a_5632_; lean_object* v___x_5634_; uint8_t v_isShared_5635_; uint8_t v_isSharedCheck_5640_; 
v_a_5632_ = lean_ctor_get(v_x_5630_, 0);
v_isSharedCheck_5640_ = !lean_is_exclusive(v_x_5630_);
if (v_isSharedCheck_5640_ == 0)
{
v___x_5634_ = v_x_5630_;
v_isShared_5635_ = v_isSharedCheck_5640_;
goto v_resetjp_5633_;
}
else
{
lean_inc(v_a_5632_);
lean_dec(v_x_5630_);
v___x_5634_ = lean_box(0);
v_isShared_5635_ = v_isSharedCheck_5640_;
goto v_resetjp_5633_;
}
v_resetjp_5633_:
{
lean_object* v___x_5637_; 
if (v_isShared_5635_ == 0)
{
v___x_5637_ = v___x_5634_;
goto v_reusejp_5636_;
}
else
{
lean_object* v_reuseFailAlloc_5639_; 
v_reuseFailAlloc_5639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5639_, 0, v_a_5632_);
v___x_5637_ = v_reuseFailAlloc_5639_;
goto v_reusejp_5636_;
}
v_reusejp_5636_:
{
lean_object* v___x_5638_; 
v___x_5638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5638_, 0, v___x_5637_);
return v___x_5638_;
}
}
}
else
{
lean_object* v_a_5641_; lean_object* v___x_5642_; 
v_a_5641_ = lean_ctor_get(v_x_5630_, 0);
lean_inc(v_a_5641_);
lean_dec_ref_known(v_x_5630_, 1);
v___x_5642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5642_, 0, v_a_5641_);
return v___x_5642_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__1___boxed(lean_object* v_x_5643_, lean_object* v___y_5644_){
_start:
{
lean_object* v_res_5645_; 
v_res_5645_ = l_Std_Async_Async_race___redArg___lam__1(v_x_5643_);
return v_res_5645_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__0(lean_object* v_a_5646_){
_start:
{
lean_object* v___x_5647_; 
v___x_5647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5647_, 0, v_a_5646_);
return v___x_5647_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__3(lean_object* v_a_5648_, lean_object* v_value_5649_){
_start:
{
lean_object* v___x_5651_; 
v___x_5651_ = lean_io_promise_resolve(v_value_5649_, v_a_5648_);
return v___x_5651_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__3___boxed(lean_object* v_a_5652_, lean_object* v_value_5653_, lean_object* v___y_5654_){
_start:
{
lean_object* v_res_5655_; 
v_res_5655_ = l_Std_Async_Async_race___redArg___lam__3(v_a_5652_, v_value_5653_);
lean_dec(v_a_5652_);
return v_res_5655_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__2(lean_object* v_a_5656_, lean_object* v___f_5657_, lean_object* v___f_5658_, lean_object* v_x_5659_){
_start:
{
if (lean_ptr_tag(v_x_5659_) == 0)
{
lean_object* v_a_5661_; lean_object* v___x_5663_; uint8_t v_isShared_5664_; uint8_t v_isSharedCheck_5669_; 
lean_dec_ref(v___f_5658_);
lean_dec_ref(v___f_5657_);
v_a_5661_ = lean_ctor_get(v_x_5659_, 0);
v_isSharedCheck_5669_ = !lean_is_exclusive(v_x_5659_);
if (v_isSharedCheck_5669_ == 0)
{
v___x_5663_ = v_x_5659_;
v_isShared_5664_ = v_isSharedCheck_5669_;
goto v_resetjp_5662_;
}
else
{
lean_inc(v_a_5661_);
lean_dec(v_x_5659_);
v___x_5663_ = lean_box(0);
v_isShared_5664_ = v_isSharedCheck_5669_;
goto v_resetjp_5662_;
}
v_resetjp_5662_:
{
lean_object* v___x_5666_; 
if (v_isShared_5664_ == 0)
{
v___x_5666_ = v___x_5663_;
goto v_reusejp_5665_;
}
else
{
lean_object* v_reuseFailAlloc_5668_; 
v_reuseFailAlloc_5668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5668_, 0, v_a_5661_);
v___x_5666_ = v_reuseFailAlloc_5668_;
goto v_reusejp_5665_;
}
v_reusejp_5665_:
{
lean_object* v___x_5667_; 
v___x_5667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5667_, 0, v___x_5666_);
return v___x_5667_;
}
}
}
else
{
lean_object* v___x_5670_; uint8_t v___x_5671_; lean_object* v___x_5672_; uint8_t v___x_5673_; lean_object* v___x_5674_; lean_object* v___x_5675_; lean_object* v___x_5676_; 
lean_dec_ref_known(v_x_5659_, 1);
v___x_5670_ = lean_unsigned_to_nat(0u);
v___x_5671_ = 0;
v___x_5672_ = l_IO_Promise_result_x21___redArg(v_a_5656_);
v___x_5673_ = 1;
v___x_5674_ = lean_task_map(v___f_5657_, v___x_5672_, v___x_5670_, v___x_5673_);
v___x_5675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5675_, 0, v___x_5674_);
v___x_5676_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5670_, v___x_5671_, v___x_5675_, v___f_5658_);
return v___x_5676_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__2___boxed(lean_object* v_a_5677_, lean_object* v___f_5678_, lean_object* v___f_5679_, lean_object* v_x_5680_, lean_object* v___y_5681_){
_start:
{
lean_object* v_res_5682_; 
v_res_5682_ = l_Std_Async_Async_race___redArg___lam__2(v_a_5677_, v___f_5678_, v___f_5679_, v_x_5680_);
lean_dec(v_a_5677_);
return v_res_5682_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__4(lean_object* v_a_5683_, lean_object* v___x_5684_, lean_object* v___x_5685_, uint8_t v___x_5686_, lean_object* v___f_5687_, lean_object* v_x_5688_){
_start:
{
if (lean_ptr_tag(v_x_5688_) == 0)
{
lean_object* v_a_5690_; lean_object* v___x_5692_; uint8_t v_isShared_5693_; uint8_t v_isSharedCheck_5698_; 
lean_dec_ref(v___f_5687_);
lean_dec(v___x_5685_);
lean_dec_ref(v___x_5684_);
lean_dec_ref(v_a_5683_);
v_a_5690_ = lean_ctor_get(v_x_5688_, 0);
v_isSharedCheck_5698_ = !lean_is_exclusive(v_x_5688_);
if (v_isSharedCheck_5698_ == 0)
{
v___x_5692_ = v_x_5688_;
v_isShared_5693_ = v_isSharedCheck_5698_;
goto v_resetjp_5691_;
}
else
{
lean_inc(v_a_5690_);
lean_dec(v_x_5688_);
v___x_5692_ = lean_box(0);
v_isShared_5693_ = v_isSharedCheck_5698_;
goto v_resetjp_5691_;
}
v_resetjp_5691_:
{
lean_object* v___x_5695_; 
if (v_isShared_5693_ == 0)
{
v___x_5695_ = v___x_5692_;
goto v_reusejp_5694_;
}
else
{
lean_object* v_reuseFailAlloc_5697_; 
v_reuseFailAlloc_5697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5697_, 0, v_a_5690_);
v___x_5695_ = v_reuseFailAlloc_5697_;
goto v_reusejp_5694_;
}
v_reusejp_5694_:
{
lean_object* v___x_5696_; 
v___x_5696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5696_, 0, v___x_5695_);
return v___x_5696_;
}
}
}
else
{
lean_object* v___x_5700_; uint8_t v_isShared_5701_; uint8_t v_isSharedCheck_5708_; 
v_isSharedCheck_5708_ = !lean_is_exclusive(v_x_5688_);
if (v_isSharedCheck_5708_ == 0)
{
lean_object* v_unused_5709_; 
v_unused_5709_ = lean_ctor_get(v_x_5688_, 0);
lean_dec(v_unused_5709_);
v___x_5700_ = v_x_5688_;
v_isShared_5701_ = v_isSharedCheck_5708_;
goto v_resetjp_5699_;
}
else
{
lean_dec(v_x_5688_);
v___x_5700_ = lean_box(0);
v_isShared_5701_ = v_isSharedCheck_5708_;
goto v_resetjp_5699_;
}
v_resetjp_5699_:
{
lean_object* v___x_5702_; lean_object* v___x_5704_; 
lean_inc(v___x_5685_);
v___x_5702_ = l_BaseIO_chainTask___redArg(v_a_5683_, v___x_5684_, v___x_5685_, v___x_5686_);
if (v_isShared_5701_ == 0)
{
lean_ctor_set(v___x_5700_, 0, v___x_5702_);
v___x_5704_ = v___x_5700_;
goto v_reusejp_5703_;
}
else
{
lean_object* v_reuseFailAlloc_5707_; 
v_reuseFailAlloc_5707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5707_, 0, v___x_5702_);
v___x_5704_ = v_reuseFailAlloc_5707_;
goto v_reusejp_5703_;
}
v_reusejp_5703_:
{
lean_object* v___x_5705_; lean_object* v___x_5706_; 
v___x_5705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5705_, 0, v___x_5704_);
v___x_5706_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5685_, v___x_5686_, v___x_5705_, v___f_5687_);
return v___x_5706_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__4___boxed(lean_object* v_a_5710_, lean_object* v___x_5711_, lean_object* v___x_5712_, lean_object* v___x_5713_, lean_object* v___f_5714_, lean_object* v_x_5715_, lean_object* v___y_5716_){
_start:
{
uint8_t v___x_1314__boxed_5717_; lean_object* v_res_5718_; 
v___x_1314__boxed_5717_ = lean_unbox(v___x_5713_);
v_res_5718_ = l_Std_Async_Async_race___redArg___lam__4(v_a_5710_, v___x_5711_, v___x_5712_, v___x_1314__boxed_5717_, v___f_5714_, v_x_5715_);
return v_res_5718_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__5(lean_object* v___f_5719_, lean_object* v___f_5720_, lean_object* v___f_5721_, lean_object* v_a_5722_, lean_object* v_x_5723_){
_start:
{
if (lean_ptr_tag(v_x_5723_) == 0)
{
lean_object* v_a_5725_; lean_object* v___x_5727_; uint8_t v_isShared_5728_; uint8_t v_isSharedCheck_5733_; 
lean_dec_ref(v_a_5722_);
lean_dec_ref(v___f_5721_);
lean_dec_ref(v___f_5720_);
lean_dec(v___f_5719_);
v_a_5725_ = lean_ctor_get(v_x_5723_, 0);
v_isSharedCheck_5733_ = !lean_is_exclusive(v_x_5723_);
if (v_isSharedCheck_5733_ == 0)
{
v___x_5727_ = v_x_5723_;
v_isShared_5728_ = v_isSharedCheck_5733_;
goto v_resetjp_5726_;
}
else
{
lean_inc(v_a_5725_);
lean_dec(v_x_5723_);
v___x_5727_ = lean_box(0);
v_isShared_5728_ = v_isSharedCheck_5733_;
goto v_resetjp_5726_;
}
v_resetjp_5726_:
{
lean_object* v___x_5730_; 
if (v_isShared_5728_ == 0)
{
v___x_5730_ = v___x_5727_;
goto v_reusejp_5729_;
}
else
{
lean_object* v_reuseFailAlloc_5732_; 
v_reuseFailAlloc_5732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5732_, 0, v_a_5725_);
v___x_5730_ = v_reuseFailAlloc_5732_;
goto v_reusejp_5729_;
}
v_reusejp_5729_:
{
lean_object* v___x_5731_; 
v___x_5731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5731_, 0, v___x_5730_);
return v___x_5731_;
}
}
}
else
{
lean_object* v_a_5734_; lean_object* v___x_5736_; uint8_t v_isShared_5737_; uint8_t v_isSharedCheck_5750_; 
v_a_5734_ = lean_ctor_get(v_x_5723_, 0);
v_isSharedCheck_5750_ = !lean_is_exclusive(v_x_5723_);
if (v_isSharedCheck_5750_ == 0)
{
v___x_5736_ = v_x_5723_;
v_isShared_5737_ = v_isSharedCheck_5750_;
goto v_resetjp_5735_;
}
else
{
lean_inc(v_a_5734_);
lean_dec(v_x_5723_);
v___x_5736_ = lean_box(0);
v_isShared_5737_ = v_isSharedCheck_5750_;
goto v_resetjp_5735_;
}
v_resetjp_5735_:
{
lean_object* v___x_5738_; lean_object* v___x_5739_; lean_object* v___x_5740_; uint8_t v___x_5741_; lean_object* v___x_5742_; lean_object* v___f_5743_; lean_object* v___x_5744_; lean_object* v___x_5746_; 
v___x_5738_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_5738_, 0, lean_box(0));
lean_closure_set(v___x_5738_, 1, lean_box(0));
lean_closure_set(v___x_5738_, 2, v___f_5719_);
lean_closure_set(v___x_5738_, 3, lean_box(0));
v___x_5739_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_5739_, 0, lean_box(0));
lean_closure_set(v___x_5739_, 1, lean_box(0));
lean_closure_set(v___x_5739_, 2, lean_box(0));
lean_closure_set(v___x_5739_, 3, v___x_5738_);
lean_closure_set(v___x_5739_, 4, v___f_5720_);
v___x_5740_ = lean_unsigned_to_nat(0u);
v___x_5741_ = 0;
v___x_5742_ = lean_box(v___x_5741_);
lean_inc_ref(v___x_5739_);
v___f_5743_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__4___boxed), 7, 5);
lean_closure_set(v___f_5743_, 0, v_a_5734_);
lean_closure_set(v___f_5743_, 1, v___x_5739_);
lean_closure_set(v___f_5743_, 2, v___x_5740_);
lean_closure_set(v___f_5743_, 3, v___x_5742_);
lean_closure_set(v___f_5743_, 4, v___f_5721_);
v___x_5744_ = l_BaseIO_chainTask___redArg(v_a_5722_, v___x_5739_, v___x_5740_, v___x_5741_);
if (v_isShared_5737_ == 0)
{
lean_ctor_set(v___x_5736_, 0, v___x_5744_);
v___x_5746_ = v___x_5736_;
goto v_reusejp_5745_;
}
else
{
lean_object* v_reuseFailAlloc_5749_; 
v_reuseFailAlloc_5749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5749_, 0, v___x_5744_);
v___x_5746_ = v_reuseFailAlloc_5749_;
goto v_reusejp_5745_;
}
v_reusejp_5745_:
{
lean_object* v___x_5747_; lean_object* v___x_5748_; 
v___x_5747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5747_, 0, v___x_5746_);
v___x_5748_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5740_, v___x_5741_, v___x_5747_, v___f_5743_);
return v___x_5748_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__5___boxed(lean_object* v___f_5751_, lean_object* v___f_5752_, lean_object* v___f_5753_, lean_object* v_a_5754_, lean_object* v_x_5755_, lean_object* v___y_5756_){
_start:
{
lean_object* v_res_5757_; 
v_res_5757_ = l_Std_Async_Async_race___redArg___lam__5(v___f_5751_, v___f_5752_, v___f_5753_, v_a_5754_, v_x_5755_);
return v_res_5757_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__6(lean_object* v___f_5758_, lean_object* v___f_5759_, lean_object* v___f_5760_, lean_object* v_y_5761_, lean_object* v_prio_5762_, lean_object* v___f_5763_, lean_object* v_x_5764_){
_start:
{
if (lean_ptr_tag(v_x_5764_) == 0)
{
lean_object* v_a_5766_; lean_object* v___x_5768_; uint8_t v_isShared_5769_; uint8_t v_isSharedCheck_5774_; 
lean_dec_ref(v___f_5763_);
lean_dec(v_prio_5762_);
lean_dec_ref(v_y_5761_);
lean_dec_ref(v___f_5760_);
lean_dec_ref(v___f_5759_);
lean_dec(v___f_5758_);
v_a_5766_ = lean_ctor_get(v_x_5764_, 0);
v_isSharedCheck_5774_ = !lean_is_exclusive(v_x_5764_);
if (v_isSharedCheck_5774_ == 0)
{
v___x_5768_ = v_x_5764_;
v_isShared_5769_ = v_isSharedCheck_5774_;
goto v_resetjp_5767_;
}
else
{
lean_inc(v_a_5766_);
lean_dec(v_x_5764_);
v___x_5768_ = lean_box(0);
v_isShared_5769_ = v_isSharedCheck_5774_;
goto v_resetjp_5767_;
}
v_resetjp_5767_:
{
lean_object* v___x_5771_; 
if (v_isShared_5769_ == 0)
{
v___x_5771_ = v___x_5768_;
goto v_reusejp_5770_;
}
else
{
lean_object* v_reuseFailAlloc_5773_; 
v_reuseFailAlloc_5773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5773_, 0, v_a_5766_);
v___x_5771_ = v_reuseFailAlloc_5773_;
goto v_reusejp_5770_;
}
v_reusejp_5770_:
{
lean_object* v___x_5772_; 
v___x_5772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5772_, 0, v___x_5771_);
return v___x_5772_;
}
}
}
else
{
lean_object* v_a_5775_; lean_object* v___x_5777_; uint8_t v_isShared_5778_; uint8_t v_isSharedCheck_5791_; 
v_a_5775_ = lean_ctor_get(v_x_5764_, 0);
v_isSharedCheck_5791_ = !lean_is_exclusive(v_x_5764_);
if (v_isSharedCheck_5791_ == 0)
{
v___x_5777_ = v_x_5764_;
v_isShared_5778_ = v_isSharedCheck_5791_;
goto v_resetjp_5776_;
}
else
{
lean_inc(v_a_5775_);
lean_dec(v_x_5764_);
v___x_5777_ = lean_box(0);
v_isShared_5778_ = v_isSharedCheck_5791_;
goto v_resetjp_5776_;
}
v_resetjp_5776_:
{
lean_object* v___f_5779_; lean_object* v___x_5780_; uint8_t v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5783_; uint8_t v___x_5784_; lean_object* v___x_5785_; lean_object* v___x_5787_; 
v___f_5779_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__5___boxed), 6, 4);
lean_closure_set(v___f_5779_, 0, v___f_5758_);
lean_closure_set(v___f_5779_, 1, v___f_5759_);
lean_closure_set(v___f_5779_, 2, v___f_5760_);
lean_closure_set(v___f_5779_, 3, v_a_5775_);
v___x_5780_ = lean_unsigned_to_nat(0u);
v___x_5781_ = 0;
v___x_5782_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5782_, 0, lean_box(0));
lean_closure_set(v___x_5782_, 1, v_y_5761_);
v___x_5783_ = lean_io_as_task(v___x_5782_, v_prio_5762_);
v___x_5784_ = 1;
v___x_5785_ = lean_task_bind(v___x_5783_, v___f_5763_, v___x_5780_, v___x_5784_);
if (v_isShared_5778_ == 0)
{
lean_ctor_set(v___x_5777_, 0, v___x_5785_);
v___x_5787_ = v___x_5777_;
goto v_reusejp_5786_;
}
else
{
lean_object* v_reuseFailAlloc_5790_; 
v_reuseFailAlloc_5790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5790_, 0, v___x_5785_);
v___x_5787_ = v_reuseFailAlloc_5790_;
goto v_reusejp_5786_;
}
v_reusejp_5786_:
{
lean_object* v___x_5788_; lean_object* v___x_5789_; 
v___x_5788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5788_, 0, v___x_5787_);
v___x_5789_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5780_, v___x_5781_, v___x_5788_, v___f_5779_);
return v___x_5789_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__6___boxed(lean_object* v___f_5792_, lean_object* v___f_5793_, lean_object* v___f_5794_, lean_object* v_y_5795_, lean_object* v_prio_5796_, lean_object* v___f_5797_, lean_object* v_x_5798_, lean_object* v___y_5799_){
_start:
{
lean_object* v_res_5800_; 
v_res_5800_ = l_Std_Async_Async_race___redArg___lam__6(v___f_5792_, v___f_5793_, v___f_5794_, v_y_5795_, v_prio_5796_, v___f_5797_, v_x_5798_);
return v_res_5800_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__7(lean_object* v___f_5801_, lean_object* v___f_5802_, lean_object* v___f_5803_, lean_object* v_y_5804_, lean_object* v_prio_5805_, lean_object* v___f_5806_, lean_object* v_x_5807_, lean_object* v___f_5808_, lean_object* v_x_5809_){
_start:
{
if (lean_ptr_tag(v_x_5809_) == 0)
{
lean_object* v_a_5811_; lean_object* v___x_5813_; uint8_t v_isShared_5814_; uint8_t v_isSharedCheck_5819_; 
lean_dec_ref(v___f_5808_);
lean_dec_ref(v_x_5807_);
lean_dec_ref(v___f_5806_);
lean_dec(v_prio_5805_);
lean_dec_ref(v_y_5804_);
lean_dec(v___f_5803_);
lean_dec_ref(v___f_5802_);
lean_dec_ref(v___f_5801_);
v_a_5811_ = lean_ctor_get(v_x_5809_, 0);
v_isSharedCheck_5819_ = !lean_is_exclusive(v_x_5809_);
if (v_isSharedCheck_5819_ == 0)
{
v___x_5813_ = v_x_5809_;
v_isShared_5814_ = v_isSharedCheck_5819_;
goto v_resetjp_5812_;
}
else
{
lean_inc(v_a_5811_);
lean_dec(v_x_5809_);
v___x_5813_ = lean_box(0);
v_isShared_5814_ = v_isSharedCheck_5819_;
goto v_resetjp_5812_;
}
v_resetjp_5812_:
{
lean_object* v___x_5816_; 
if (v_isShared_5814_ == 0)
{
v___x_5816_ = v___x_5813_;
goto v_reusejp_5815_;
}
else
{
lean_object* v_reuseFailAlloc_5818_; 
v_reuseFailAlloc_5818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5818_, 0, v_a_5811_);
v___x_5816_ = v_reuseFailAlloc_5818_;
goto v_reusejp_5815_;
}
v_reusejp_5815_:
{
lean_object* v___x_5817_; 
v___x_5817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5817_, 0, v___x_5816_);
return v___x_5817_;
}
}
}
else
{
lean_object* v_a_5820_; lean_object* v___x_5822_; uint8_t v_isShared_5823_; uint8_t v_isSharedCheck_5838_; 
v_a_5820_ = lean_ctor_get(v_x_5809_, 0);
v_isSharedCheck_5838_ = !lean_is_exclusive(v_x_5809_);
if (v_isSharedCheck_5838_ == 0)
{
v___x_5822_ = v_x_5809_;
v_isShared_5823_ = v_isSharedCheck_5838_;
goto v_resetjp_5821_;
}
else
{
lean_inc(v_a_5820_);
lean_dec(v_x_5809_);
v___x_5822_ = lean_box(0);
v_isShared_5823_ = v_isSharedCheck_5838_;
goto v_resetjp_5821_;
}
v_resetjp_5821_:
{
lean_object* v___f_5824_; lean_object* v___f_5825_; lean_object* v___f_5826_; lean_object* v___x_5827_; uint8_t v___x_5828_; lean_object* v___x_5829_; lean_object* v___x_5830_; uint8_t v___x_5831_; lean_object* v___x_5832_; lean_object* v___x_5834_; 
lean_inc(v_a_5820_);
v___f_5824_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_5824_, 0, v_a_5820_);
v___f_5825_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_5825_, 0, v_a_5820_);
lean_closure_set(v___f_5825_, 1, v___f_5801_);
lean_closure_set(v___f_5825_, 2, v___f_5802_);
lean_inc(v_prio_5805_);
v___f_5826_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__6___boxed), 8, 6);
lean_closure_set(v___f_5826_, 0, v___f_5803_);
lean_closure_set(v___f_5826_, 1, v___f_5824_);
lean_closure_set(v___f_5826_, 2, v___f_5825_);
lean_closure_set(v___f_5826_, 3, v_y_5804_);
lean_closure_set(v___f_5826_, 4, v_prio_5805_);
lean_closure_set(v___f_5826_, 5, v___f_5806_);
v___x_5827_ = lean_unsigned_to_nat(0u);
v___x_5828_ = 0;
v___x_5829_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5829_, 0, lean_box(0));
lean_closure_set(v___x_5829_, 1, v_x_5807_);
v___x_5830_ = lean_io_as_task(v___x_5829_, v_prio_5805_);
v___x_5831_ = 1;
v___x_5832_ = lean_task_bind(v___x_5830_, v___f_5808_, v___x_5827_, v___x_5831_);
if (v_isShared_5823_ == 0)
{
lean_ctor_set(v___x_5822_, 0, v___x_5832_);
v___x_5834_ = v___x_5822_;
goto v_reusejp_5833_;
}
else
{
lean_object* v_reuseFailAlloc_5837_; 
v_reuseFailAlloc_5837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5837_, 0, v___x_5832_);
v___x_5834_ = v_reuseFailAlloc_5837_;
goto v_reusejp_5833_;
}
v_reusejp_5833_:
{
lean_object* v___x_5835_; lean_object* v___x_5836_; 
v___x_5835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5835_, 0, v___x_5834_);
v___x_5836_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5827_, v___x_5828_, v___x_5835_, v___f_5826_);
return v___x_5836_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___lam__7___boxed(lean_object* v___f_5839_, lean_object* v___f_5840_, lean_object* v___f_5841_, lean_object* v_y_5842_, lean_object* v_prio_5843_, lean_object* v___f_5844_, lean_object* v_x_5845_, lean_object* v___f_5846_, lean_object* v_x_5847_, lean_object* v___y_5848_){
_start:
{
lean_object* v_res_5849_; 
v_res_5849_ = l_Std_Async_Async_race___redArg___lam__7(v___f_5839_, v___f_5840_, v___f_5841_, v_y_5842_, v_prio_5843_, v___f_5844_, v_x_5845_, v___f_5846_, v_x_5847_);
return v_res_5849_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg(lean_object* v_x_5852_, lean_object* v_y_5853_, lean_object* v_prio_5854_){
_start:
{
lean_object* v___f_5856_; lean_object* v___f_5857_; lean_object* v___f_5858_; lean_object* v___f_5859_; lean_object* v___f_5860_; lean_object* v___x_5861_; uint8_t v___x_5862_; lean_object* v___x_5863_; lean_object* v___x_5864_; lean_object* v___x_5865_; lean_object* v___x_5866_; 
v___f_5856_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5857_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_5858_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_5859_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_5860_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_5860_, 0, v___f_5858_);
lean_closure_set(v___f_5860_, 1, v___f_5857_);
lean_closure_set(v___f_5860_, 2, v___f_5859_);
lean_closure_set(v___f_5860_, 3, v_y_5853_);
lean_closure_set(v___f_5860_, 4, v_prio_5854_);
lean_closure_set(v___f_5860_, 5, v___f_5856_);
lean_closure_set(v___f_5860_, 6, v_x_5852_);
lean_closure_set(v___f_5860_, 7, v___f_5856_);
v___x_5861_ = lean_unsigned_to_nat(0u);
v___x_5862_ = 0;
v___x_5863_ = lean_io_promise_new();
v___x_5864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5864_, 0, v___x_5863_);
v___x_5865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5865_, 0, v___x_5864_);
v___x_5866_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5861_, v___x_5862_, v___x_5865_, v___f_5860_);
return v___x_5866_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___redArg___boxed(lean_object* v_x_5867_, lean_object* v_y_5868_, lean_object* v_prio_5869_, lean_object* v_a_5870_){
_start:
{
lean_object* v_res_5871_; 
v_res_5871_ = l_Std_Async_Async_race___redArg(v_x_5867_, v_y_5868_, v_prio_5869_);
return v_res_5871_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race(lean_object* v_00_u03b1_5872_, lean_object* v_inst_5873_, lean_object* v_x_5874_, lean_object* v_y_5875_, lean_object* v_prio_5876_){
_start:
{
lean_object* v___f_5878_; lean_object* v___f_5879_; lean_object* v___f_5880_; lean_object* v___f_5881_; lean_object* v___f_5882_; lean_object* v___x_5883_; uint8_t v___x_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; 
v___f_5878_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5879_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_5880_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_5881_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_5882_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_5882_, 0, v___f_5880_);
lean_closure_set(v___f_5882_, 1, v___f_5879_);
lean_closure_set(v___f_5882_, 2, v___f_5881_);
lean_closure_set(v___f_5882_, 3, v_y_5875_);
lean_closure_set(v___f_5882_, 4, v_prio_5876_);
lean_closure_set(v___f_5882_, 5, v___f_5878_);
lean_closure_set(v___f_5882_, 6, v_x_5874_);
lean_closure_set(v___f_5882_, 7, v___f_5878_);
v___x_5883_ = lean_unsigned_to_nat(0u);
v___x_5884_ = 0;
v___x_5885_ = lean_io_promise_new();
v___x_5886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5886_, 0, v___x_5885_);
v___x_5887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5887_, 0, v___x_5886_);
v___x_5888_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5883_, v___x_5884_, v___x_5887_, v___f_5882_);
return v___x_5888_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_race___boxed(lean_object* v_00_u03b1_5889_, lean_object* v_inst_5890_, lean_object* v_x_5891_, lean_object* v_y_5892_, lean_object* v_prio_5893_, lean_object* v_a_5894_){
_start:
{
lean_object* v_res_5895_; 
v_res_5895_ = l_Std_Async_Async_race(v_00_u03b1_5889_, v_inst_5890_, v_x_5891_, v_y_5892_, v_prio_5893_);
lean_dec(v_inst_5890_);
return v_res_5895_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__1(lean_object* v_prio_5896_, lean_object* v___f_5897_, lean_object* v_x_5898_){
_start:
{
lean_object* v___x_5900_; lean_object* v___x_5901_; lean_object* v___x_5902_; uint8_t v___x_5903_; lean_object* v___x_5904_; lean_object* v___x_5905_; lean_object* v___x_5906_; 
v___x_5900_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_5900_, 0, lean_box(0));
lean_closure_set(v___x_5900_, 1, v_x_5898_);
v___x_5901_ = lean_io_as_task(v___x_5900_, v_prio_5896_);
v___x_5902_ = lean_unsigned_to_nat(0u);
v___x_5903_ = 1;
v___x_5904_ = lean_task_bind(v___x_5901_, v___f_5897_, v___x_5902_, v___x_5903_);
v___x_5905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5905_, 0, v___x_5904_);
v___x_5906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5906_, 0, v___x_5905_);
return v___x_5906_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__1___boxed(lean_object* v_prio_5907_, lean_object* v___f_5908_, lean_object* v_x_5909_, lean_object* v___y_5910_){
_start:
{
lean_object* v_res_5911_; 
v_res_5911_ = l_Std_Async_Async_concurrentlyAll___redArg___lam__1(v_prio_5907_, v___f_5908_, v_x_5909_);
return v_res_5911_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__0(lean_object* v___x_5913_, lean_object* v_x_5914_){
_start:
{
if (lean_ptr_tag(v_x_5914_) == 0)
{
lean_object* v_a_5916_; lean_object* v___x_5918_; uint8_t v_isShared_5919_; uint8_t v_isSharedCheck_5924_; 
lean_dec_ref(v___x_5913_);
v_a_5916_ = lean_ctor_get(v_x_5914_, 0);
v_isSharedCheck_5924_ = !lean_is_exclusive(v_x_5914_);
if (v_isSharedCheck_5924_ == 0)
{
v___x_5918_ = v_x_5914_;
v_isShared_5919_ = v_isSharedCheck_5924_;
goto v_resetjp_5917_;
}
else
{
lean_inc(v_a_5916_);
lean_dec(v_x_5914_);
v___x_5918_ = lean_box(0);
v_isShared_5919_ = v_isSharedCheck_5924_;
goto v_resetjp_5917_;
}
v_resetjp_5917_:
{
lean_object* v___x_5921_; 
if (v_isShared_5919_ == 0)
{
v___x_5921_ = v___x_5918_;
goto v_reusejp_5920_;
}
else
{
lean_object* v_reuseFailAlloc_5923_; 
v_reuseFailAlloc_5923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5923_, 0, v_a_5916_);
v___x_5921_ = v_reuseFailAlloc_5923_;
goto v_reusejp_5920_;
}
v_reusejp_5920_:
{
lean_object* v___x_5922_; 
v___x_5922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5922_, 0, v___x_5921_);
return v___x_5922_;
}
}
}
else
{
lean_object* v_a_5925_; lean_object* v___x_5926_; size_t v_sz_5927_; size_t v___x_5928_; lean_object* v___x_166__overap_5929_; lean_object* v___x_5930_; 
v_a_5925_ = lean_ctor_get(v_x_5914_, 0);
lean_inc(v_a_5925_);
lean_dec_ref_known(v_x_5914_, 1);
v___x_5926_ = ((lean_object*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__0___closed__0));
v_sz_5927_ = lean_array_size(v_a_5925_);
v___x_5928_ = ((size_t)0ULL);
v___x_166__overap_5929_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5913_, v___x_5926_, v_sz_5927_, v___x_5928_, v_a_5925_);
v___x_5930_ = lean_apply_1(v___x_166__overap_5929_, lean_box(0));
return v___x_5930_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___lam__0___boxed(lean_object* v___x_5931_, lean_object* v_x_5932_, lean_object* v___y_5933_){
_start:
{
lean_object* v_res_5934_; 
v_res_5934_ = l_Std_Async_Async_concurrentlyAll___redArg___lam__0(v___x_5931_, v_x_5932_);
return v_res_5934_;
}
}
static lean_object* _init_l_Std_Async_Async_concurrentlyAll___redArg___closed__0(void){
_start:
{
lean_object* v___x_5935_; lean_object* v___f_5936_; 
v___x_5935_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_5936_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_5936_, 0, v___x_5935_);
return v___f_5936_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg(lean_object* v_xs_5937_, lean_object* v_prio_5938_){
_start:
{
lean_object* v___f_5940_; lean_object* v___f_5941_; lean_object* v___x_5942_; lean_object* v___f_5943_; lean_object* v___x_5944_; uint8_t v___x_5945_; size_t v_sz_5946_; size_t v___x_5947_; lean_object* v___x_99__overap_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; 
v___f_5940_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5941_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_5941_, 0, v_prio_5938_);
lean_closure_set(v___f_5941_, 1, v___f_5940_);
v___x_5942_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_5943_ = lean_obj_once(&l_Std_Async_Async_concurrentlyAll___redArg___closed__0, &l_Std_Async_Async_concurrentlyAll___redArg___closed__0_once, _init_l_Std_Async_Async_concurrentlyAll___redArg___closed__0);
v___x_5944_ = lean_unsigned_to_nat(0u);
v___x_5945_ = 0;
v_sz_5946_ = lean_array_size(v_xs_5937_);
v___x_5947_ = ((size_t)0ULL);
v___x_99__overap_5948_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5942_, v___f_5941_, v_sz_5946_, v___x_5947_, v_xs_5937_);
v___x_5949_ = lean_apply_1(v___x_99__overap_5948_, lean_box(0));
v___x_5950_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5944_, v___x_5945_, v___x_5949_, v___f_5943_);
return v___x_5950_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___redArg___boxed(lean_object* v_xs_5951_, lean_object* v_prio_5952_, lean_object* v_a_5953_){
_start:
{
lean_object* v_res_5954_; 
v_res_5954_ = l_Std_Async_Async_concurrentlyAll___redArg(v_xs_5951_, v_prio_5952_);
return v_res_5954_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll(lean_object* v_00_u03b1_5955_, lean_object* v_xs_5956_, lean_object* v_prio_5957_){
_start:
{
lean_object* v___f_5959_; lean_object* v___f_5960_; lean_object* v___x_5961_; lean_object* v___f_5962_; lean_object* v___x_5963_; uint8_t v___x_5964_; size_t v_sz_5965_; size_t v___x_5966_; lean_object* v___x_136__overap_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; 
v___f_5959_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_5960_ = lean_alloc_closure((void*)(l_Std_Async_Async_concurrentlyAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_5960_, 0, v_prio_5957_);
lean_closure_set(v___f_5960_, 1, v___f_5959_);
v___x_5961_ = lean_obj_once(&l_Std_Async_EAsync_instMonad___closed__0, &l_Std_Async_EAsync_instMonad___closed__0_once, _init_l_Std_Async_EAsync_instMonad___closed__0);
v___f_5962_ = lean_obj_once(&l_Std_Async_Async_concurrentlyAll___redArg___closed__0, &l_Std_Async_Async_concurrentlyAll___redArg___closed__0_once, _init_l_Std_Async_Async_concurrentlyAll___redArg___closed__0);
v___x_5963_ = lean_unsigned_to_nat(0u);
v___x_5964_ = 0;
v_sz_5965_ = lean_array_size(v_xs_5956_);
v___x_5966_ = ((size_t)0ULL);
v___x_136__overap_5967_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_5961_, v___f_5960_, v_sz_5965_, v___x_5966_, v_xs_5956_);
v___x_5968_ = lean_apply_1(v___x_136__overap_5967_, lean_box(0));
v___x_5969_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5963_, v___x_5964_, v___x_5968_, v___f_5962_);
return v___x_5969_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_concurrentlyAll___boxed(lean_object* v_00_u03b1_5970_, lean_object* v_xs_5971_, lean_object* v_prio_5972_, lean_object* v_a_5973_){
_start:
{
lean_object* v_res_5974_; 
v_res_5974_ = l_Std_Async_Async_concurrentlyAll(v_00_u03b1_5970_, v_xs_5971_, v_prio_5972_);
return v_res_5974_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__3(lean_object* v_a_5975_, lean_object* v___f_5976_, lean_object* v___f_5977_, lean_object* v_____r_5978_){
_start:
{
lean_object* v___x_5980_; uint8_t v___x_5981_; lean_object* v___x_5982_; uint8_t v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; 
v___x_5980_ = lean_unsigned_to_nat(0u);
v___x_5981_ = 0;
v___x_5982_ = l_IO_Promise_result_x21___redArg(v_a_5975_);
v___x_5983_ = 1;
v___x_5984_ = lean_task_map(v___f_5976_, v___x_5982_, v___x_5980_, v___x_5983_);
v___x_5985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5985_, 0, v___x_5984_);
v___x_5986_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_5980_, v___x_5981_, v___x_5985_, v___f_5977_);
return v___x_5986_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__3___boxed(lean_object* v_a_5987_, lean_object* v___f_5988_, lean_object* v___f_5989_, lean_object* v_____r_5990_, lean_object* v___y_5991_){
_start:
{
lean_object* v_res_5992_; 
v_res_5992_ = l_Std_Async_Async_raceAll___redArg___lam__3(v_a_5987_, v___f_5988_, v___f_5989_, v_____r_5990_);
lean_dec(v_a_5987_);
return v_res_5992_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__0(lean_object* v___f_5993_, lean_object* v_x_5994_){
_start:
{
if (lean_ptr_tag(v_x_5994_) == 0)
{
lean_object* v_a_5996_; lean_object* v___x_5998_; uint8_t v_isShared_5999_; uint8_t v_isSharedCheck_6004_; 
lean_dec_ref(v___f_5993_);
v_a_5996_ = lean_ctor_get(v_x_5994_, 0);
v_isSharedCheck_6004_ = !lean_is_exclusive(v_x_5994_);
if (v_isSharedCheck_6004_ == 0)
{
v___x_5998_ = v_x_5994_;
v_isShared_5999_ = v_isSharedCheck_6004_;
goto v_resetjp_5997_;
}
else
{
lean_inc(v_a_5996_);
lean_dec(v_x_5994_);
v___x_5998_ = lean_box(0);
v_isShared_5999_ = v_isSharedCheck_6004_;
goto v_resetjp_5997_;
}
v_resetjp_5997_:
{
lean_object* v___x_6001_; 
if (v_isShared_5999_ == 0)
{
v___x_6001_ = v___x_5998_;
goto v_reusejp_6000_;
}
else
{
lean_object* v_reuseFailAlloc_6003_; 
v_reuseFailAlloc_6003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6003_, 0, v_a_5996_);
v___x_6001_ = v_reuseFailAlloc_6003_;
goto v_reusejp_6000_;
}
v_reusejp_6000_:
{
lean_object* v___x_6002_; 
v___x_6002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6002_, 0, v___x_6001_);
return v___x_6002_;
}
}
}
else
{
lean_object* v_a_6005_; lean_object* v___x_6006_; 
v_a_6005_ = lean_ctor_get(v_x_5994_, 0);
lean_inc(v_a_6005_);
lean_dec_ref_known(v_x_5994_, 1);
v___x_6006_ = lean_apply_2(v___f_5993_, v_a_6005_, lean_box(0));
return v___x_6006_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__0___boxed(lean_object* v___f_6007_, lean_object* v_x_6008_, lean_object* v___y_6009_){
_start:
{
lean_object* v_res_6010_; 
v_res_6010_ = l_Std_Async_Async_raceAll___redArg___lam__0(v___f_6007_, v_x_6008_);
return v_res_6010_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__1(lean_object* v___f_6018_, lean_object* v___f_6019_, lean_object* v_x_6020_){
_start:
{
if (lean_ptr_tag(v_x_6020_) == 0)
{
lean_object* v_a_6022_; lean_object* v___x_6024_; uint8_t v_isShared_6025_; uint8_t v_isSharedCheck_6030_; 
lean_dec_ref(v___f_6019_);
lean_dec_ref(v___f_6018_);
v_a_6022_ = lean_ctor_get(v_x_6020_, 0);
v_isSharedCheck_6030_ = !lean_is_exclusive(v_x_6020_);
if (v_isSharedCheck_6030_ == 0)
{
v___x_6024_ = v_x_6020_;
v_isShared_6025_ = v_isSharedCheck_6030_;
goto v_resetjp_6023_;
}
else
{
lean_inc(v_a_6022_);
lean_dec(v_x_6020_);
v___x_6024_ = lean_box(0);
v_isShared_6025_ = v_isSharedCheck_6030_;
goto v_resetjp_6023_;
}
v_resetjp_6023_:
{
lean_object* v___x_6027_; 
if (v_isShared_6025_ == 0)
{
v___x_6027_ = v___x_6024_;
goto v_reusejp_6026_;
}
else
{
lean_object* v_reuseFailAlloc_6029_; 
v_reuseFailAlloc_6029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6029_, 0, v_a_6022_);
v___x_6027_ = v_reuseFailAlloc_6029_;
goto v_reusejp_6026_;
}
v_reusejp_6026_:
{
lean_object* v___x_6028_; 
v___x_6028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6028_, 0, v___x_6027_);
return v___x_6028_;
}
}
}
else
{
lean_object* v_a_6031_; uint8_t v___x_6032_; 
v_a_6031_ = lean_ctor_get(v_x_6020_, 0);
lean_inc(v_a_6031_);
lean_dec_ref_known(v_x_6020_, 1);
v___x_6032_ = lean_unbox(v_a_6031_);
lean_dec(v_a_6031_);
if (v___x_6032_ == 0)
{
lean_object* v___x_6033_; lean_object* v___x_6034_; 
lean_dec_ref(v___f_6019_);
v___x_6033_ = lean_box(0);
v___x_6034_ = lean_apply_2(v___f_6018_, v___x_6033_, lean_box(0));
return v___x_6034_;
}
else
{
lean_object* v___x_6035_; uint8_t v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; 
lean_dec_ref(v___f_6018_);
v___x_6035_ = lean_unsigned_to_nat(0u);
v___x_6036_ = 0;
v___x_6037_ = ((lean_object*)(l_Std_Async_Async_raceAll___redArg___lam__1___closed__3));
v___x_6038_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6035_, v___x_6036_, v___x_6037_, v___f_6019_);
return v___x_6038_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__1___boxed(lean_object* v___f_6039_, lean_object* v___f_6040_, lean_object* v_x_6041_, lean_object* v___y_6042_){
_start:
{
lean_object* v_res_6043_; 
v_res_6043_ = l_Std_Async_Async_raceAll___redArg___lam__1(v___f_6039_, v___f_6040_, v_x_6041_);
return v_res_6043_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__4(lean_object* v___f_6044_, lean_object* v___f_6045_, uint8_t v___x_6046_, lean_object* v_x_6047_){
_start:
{
if (lean_ptr_tag(v_x_6047_) == 0)
{
lean_object* v_a_6049_; lean_object* v___x_6051_; uint8_t v_isShared_6052_; uint8_t v_isSharedCheck_6057_; 
lean_dec_ref(v___f_6045_);
lean_dec(v___f_6044_);
v_a_6049_ = lean_ctor_get(v_x_6047_, 0);
v_isSharedCheck_6057_ = !lean_is_exclusive(v_x_6047_);
if (v_isSharedCheck_6057_ == 0)
{
v___x_6051_ = v_x_6047_;
v_isShared_6052_ = v_isSharedCheck_6057_;
goto v_resetjp_6050_;
}
else
{
lean_inc(v_a_6049_);
lean_dec(v_x_6047_);
v___x_6051_ = lean_box(0);
v_isShared_6052_ = v_isSharedCheck_6057_;
goto v_resetjp_6050_;
}
v_resetjp_6050_:
{
lean_object* v___x_6054_; 
if (v_isShared_6052_ == 0)
{
v___x_6054_ = v___x_6051_;
goto v_reusejp_6053_;
}
else
{
lean_object* v_reuseFailAlloc_6056_; 
v_reuseFailAlloc_6056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6056_, 0, v_a_6049_);
v___x_6054_ = v_reuseFailAlloc_6056_;
goto v_reusejp_6053_;
}
v_reusejp_6053_:
{
lean_object* v___x_6055_; 
v___x_6055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6055_, 0, v___x_6054_);
return v___x_6055_;
}
}
}
else
{
lean_object* v_a_6058_; lean_object* v___x_6060_; uint8_t v_isShared_6061_; uint8_t v_isSharedCheck_6070_; 
v_a_6058_ = lean_ctor_get(v_x_6047_, 0);
v_isSharedCheck_6070_ = !lean_is_exclusive(v_x_6047_);
if (v_isSharedCheck_6070_ == 0)
{
v___x_6060_ = v_x_6047_;
v_isShared_6061_ = v_isSharedCheck_6070_;
goto v_resetjp_6059_;
}
else
{
lean_inc(v_a_6058_);
lean_dec(v_x_6047_);
v___x_6060_ = lean_box(0);
v_isShared_6061_ = v_isSharedCheck_6070_;
goto v_resetjp_6059_;
}
v_resetjp_6059_:
{
lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; lean_object* v___x_6067_; 
v___x_6062_ = lean_alloc_closure((void*)(l_liftM), 5, 4);
lean_closure_set(v___x_6062_, 0, lean_box(0));
lean_closure_set(v___x_6062_, 1, lean_box(0));
lean_closure_set(v___x_6062_, 2, v___f_6044_);
lean_closure_set(v___x_6062_, 3, lean_box(0));
v___x_6063_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_6063_, 0, lean_box(0));
lean_closure_set(v___x_6063_, 1, lean_box(0));
lean_closure_set(v___x_6063_, 2, lean_box(0));
lean_closure_set(v___x_6063_, 3, v___x_6062_);
lean_closure_set(v___x_6063_, 4, v___f_6045_);
v___x_6064_ = lean_unsigned_to_nat(0u);
v___x_6065_ = l_BaseIO_chainTask___redArg(v_a_6058_, v___x_6063_, v___x_6064_, v___x_6046_);
if (v_isShared_6061_ == 0)
{
lean_ctor_set(v___x_6060_, 0, v___x_6065_);
v___x_6067_ = v___x_6060_;
goto v_reusejp_6066_;
}
else
{
lean_object* v_reuseFailAlloc_6069_; 
v_reuseFailAlloc_6069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6069_, 0, v___x_6065_);
v___x_6067_ = v_reuseFailAlloc_6069_;
goto v_reusejp_6066_;
}
v_reusejp_6066_:
{
lean_object* v___x_6068_; 
v___x_6068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6068_, 0, v___x_6067_);
return v___x_6068_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__4___boxed(lean_object* v___f_6071_, lean_object* v___f_6072_, lean_object* v___x_6073_, lean_object* v_x_6074_, lean_object* v___y_6075_){
_start:
{
uint8_t v___x_1892__boxed_6076_; lean_object* v_res_6077_; 
v___x_1892__boxed_6076_ = lean_unbox(v___x_6073_);
v_res_6077_ = l_Std_Async_Async_raceAll___redArg___lam__4(v___f_6071_, v___f_6072_, v___x_1892__boxed_6076_, v_x_6074_);
return v_res_6077_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__2(lean_object* v_x_6078_, lean_object* v_prio_6079_, lean_object* v___f_6080_, uint8_t v___x_6081_, lean_object* v___f_6082_, lean_object* v_x_6083_){
_start:
{
if (lean_ptr_tag(v_x_6083_) == 0)
{
lean_object* v___x_6085_; 
lean_dec_ref(v___f_6082_);
lean_dec_ref(v___f_6080_);
lean_dec(v_prio_6079_);
lean_dec_ref(v_x_6078_);
v___x_6085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6085_, 0, v_x_6083_);
return v___x_6085_;
}
else
{
lean_object* v___x_6087_; uint8_t v_isShared_6088_; uint8_t v_isSharedCheck_6099_; 
v_isSharedCheck_6099_ = !lean_is_exclusive(v_x_6083_);
if (v_isSharedCheck_6099_ == 0)
{
lean_object* v_unused_6100_; 
v_unused_6100_ = lean_ctor_get(v_x_6083_, 0);
lean_dec(v_unused_6100_);
v___x_6087_ = v_x_6083_;
v_isShared_6088_ = v_isSharedCheck_6099_;
goto v_resetjp_6086_;
}
else
{
lean_dec(v_x_6083_);
v___x_6087_ = lean_box(0);
v_isShared_6088_ = v_isSharedCheck_6099_;
goto v_resetjp_6086_;
}
v_resetjp_6086_:
{
lean_object* v___x_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; uint8_t v___x_6092_; lean_object* v___x_6093_; lean_object* v___x_6095_; 
v___x_6089_ = lean_unsigned_to_nat(0u);
v___x_6090_ = lean_alloc_closure((void*)(l_Std_Async_BaseAsync_toRawBaseIO___boxed), 3, 2);
lean_closure_set(v___x_6090_, 0, lean_box(0));
lean_closure_set(v___x_6090_, 1, v_x_6078_);
v___x_6091_ = lean_io_as_task(v___x_6090_, v_prio_6079_);
v___x_6092_ = 1;
v___x_6093_ = lean_task_bind(v___x_6091_, v___f_6080_, v___x_6089_, v___x_6092_);
if (v_isShared_6088_ == 0)
{
lean_ctor_set(v___x_6087_, 0, v___x_6093_);
v___x_6095_ = v___x_6087_;
goto v_reusejp_6094_;
}
else
{
lean_object* v_reuseFailAlloc_6098_; 
v_reuseFailAlloc_6098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6098_, 0, v___x_6093_);
v___x_6095_ = v_reuseFailAlloc_6098_;
goto v_reusejp_6094_;
}
v_reusejp_6094_:
{
lean_object* v___x_6096_; lean_object* v___x_6097_; 
v___x_6096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6096_, 0, v___x_6095_);
v___x_6097_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6089_, v___x_6081_, v___x_6096_, v___f_6082_);
return v___x_6097_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__2___boxed(lean_object* v_x_6101_, lean_object* v_prio_6102_, lean_object* v___f_6103_, lean_object* v___x_6104_, lean_object* v___f_6105_, lean_object* v_x_6106_, lean_object* v___y_6107_){
_start:
{
uint8_t v___x_1950__boxed_6108_; lean_object* v_res_6109_; 
v___x_1950__boxed_6108_ = lean_unbox(v___x_6104_);
v_res_6109_ = l_Std_Async_Async_raceAll___redArg___lam__2(v_x_6101_, v_prio_6102_, v___f_6103_, v___x_1950__boxed_6108_, v___f_6105_, v_x_6106_);
return v_res_6109_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__5(lean_object* v___f_6114_, lean_object* v___f_6115_, lean_object* v_prio_6116_, lean_object* v___f_6117_, lean_object* v_a_6118_, lean_object* v_x_6119_){
_start:
{
uint8_t v___x_6121_; lean_object* v___x_6122_; lean_object* v___f_6123_; lean_object* v___x_6124_; lean_object* v___f_6125_; lean_object* v___x_6126_; lean_object* v___x_6127_; lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6130_; 
v___x_6121_ = 0;
v___x_6122_ = lean_box(v___x_6121_);
v___f_6123_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__4___boxed), 5, 3);
lean_closure_set(v___f_6123_, 0, v___f_6114_);
lean_closure_set(v___f_6123_, 1, v___f_6115_);
lean_closure_set(v___f_6123_, 2, v___x_6122_);
v___x_6124_ = lean_box(v___x_6121_);
v___f_6125_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__2___boxed), 7, 5);
lean_closure_set(v___f_6125_, 0, v_x_6119_);
lean_closure_set(v___f_6125_, 1, v_prio_6116_);
lean_closure_set(v___f_6125_, 2, v___f_6117_);
lean_closure_set(v___f_6125_, 3, v___x_6124_);
lean_closure_set(v___f_6125_, 4, v___f_6123_);
v___x_6126_ = lean_unsigned_to_nat(0u);
v___x_6127_ = lean_box(v___x_6121_);
v___x_6128_ = lean_st_ref_swap(v_a_6118_, v___x_6127_);
lean_dec(v___x_6128_);
v___x_6129_ = ((lean_object*)(l_Std_Async_Async_raceAll___redArg___lam__5___closed__1));
v___x_6130_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6126_, v___x_6121_, v___x_6129_, v___f_6125_);
return v___x_6130_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__5___boxed(lean_object* v___f_6131_, lean_object* v___f_6132_, lean_object* v_prio_6133_, lean_object* v___f_6134_, lean_object* v_a_6135_, lean_object* v_x_6136_, lean_object* v___y_6137_){
_start:
{
lean_object* v_res_6138_; 
v_res_6138_ = l_Std_Async_Async_raceAll___redArg___lam__5(v___f_6131_, v___f_6132_, v_prio_6133_, v___f_6134_, v_a_6135_, v_x_6136_);
lean_dec(v_a_6135_);
return v_res_6138_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__6(lean_object* v_a_6139_, lean_object* v___f_6140_, lean_object* v_x_6141_){
_start:
{
if (lean_ptr_tag(v_x_6141_) == 0)
{
lean_object* v_a_6143_; lean_object* v___x_6145_; uint8_t v_isShared_6146_; uint8_t v_isSharedCheck_6151_; 
lean_dec_ref(v___f_6140_);
v_a_6143_ = lean_ctor_get(v_x_6141_, 0);
v_isSharedCheck_6151_ = !lean_is_exclusive(v_x_6141_);
if (v_isSharedCheck_6151_ == 0)
{
v___x_6145_ = v_x_6141_;
v_isShared_6146_ = v_isSharedCheck_6151_;
goto v_resetjp_6144_;
}
else
{
lean_inc(v_a_6143_);
lean_dec(v_x_6141_);
v___x_6145_ = lean_box(0);
v_isShared_6146_ = v_isSharedCheck_6151_;
goto v_resetjp_6144_;
}
v_resetjp_6144_:
{
lean_object* v___x_6148_; 
if (v_isShared_6146_ == 0)
{
v___x_6148_ = v___x_6145_;
goto v_reusejp_6147_;
}
else
{
lean_object* v_reuseFailAlloc_6150_; 
v_reuseFailAlloc_6150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6150_, 0, v_a_6143_);
v___x_6148_ = v_reuseFailAlloc_6150_;
goto v_reusejp_6147_;
}
v_reusejp_6147_:
{
lean_object* v___x_6149_; 
v___x_6149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6149_, 0, v___x_6148_);
return v___x_6149_;
}
}
}
else
{
lean_object* v___x_6153_; uint8_t v_isShared_6154_; uint8_t v_isSharedCheck_6163_; 
v_isSharedCheck_6163_ = !lean_is_exclusive(v_x_6141_);
if (v_isSharedCheck_6163_ == 0)
{
lean_object* v_unused_6164_; 
v_unused_6164_ = lean_ctor_get(v_x_6141_, 0);
lean_dec(v_unused_6164_);
v___x_6153_ = v_x_6141_;
v_isShared_6154_ = v_isSharedCheck_6163_;
goto v_resetjp_6152_;
}
else
{
lean_dec(v_x_6141_);
v___x_6153_ = lean_box(0);
v_isShared_6154_ = v_isSharedCheck_6163_;
goto v_resetjp_6152_;
}
v_resetjp_6152_:
{
lean_object* v___x_6155_; uint8_t v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6159_; 
v___x_6155_ = lean_unsigned_to_nat(0u);
v___x_6156_ = 0;
v___x_6157_ = lean_st_ref_get(v_a_6139_);
if (v_isShared_6154_ == 0)
{
lean_ctor_set(v___x_6153_, 0, v___x_6157_);
v___x_6159_ = v___x_6153_;
goto v_reusejp_6158_;
}
else
{
lean_object* v_reuseFailAlloc_6162_; 
v_reuseFailAlloc_6162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6162_, 0, v___x_6157_);
v___x_6159_ = v_reuseFailAlloc_6162_;
goto v_reusejp_6158_;
}
v_reusejp_6158_:
{
lean_object* v___x_6160_; lean_object* v___x_6161_; 
v___x_6160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6160_, 0, v___x_6159_);
v___x_6161_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6155_, v___x_6156_, v___x_6160_, v___f_6140_);
return v___x_6161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__6___boxed(lean_object* v_a_6165_, lean_object* v___f_6166_, lean_object* v_x_6167_, lean_object* v___y_6168_){
_start:
{
lean_object* v_res_6169_; 
v_res_6169_ = l_Std_Async_Async_raceAll___redArg___lam__6(v_a_6165_, v___f_6166_, v_x_6167_);
lean_dec(v_a_6165_);
return v_res_6169_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__7(lean_object* v___f_6170_, lean_object* v___f_6171_, lean_object* v_prio_6172_, lean_object* v___f_6173_, lean_object* v___f_6174_, lean_object* v_inst_6175_, lean_object* v_xs_6176_, lean_object* v_x_6177_){
_start:
{
if (lean_ptr_tag(v_x_6177_) == 0)
{
lean_object* v_a_6179_; lean_object* v___x_6181_; uint8_t v_isShared_6182_; uint8_t v_isSharedCheck_6187_; 
lean_dec(v_xs_6176_);
lean_dec_ref(v_inst_6175_);
lean_dec_ref(v___f_6174_);
lean_dec_ref(v___f_6173_);
lean_dec(v_prio_6172_);
lean_dec_ref(v___f_6171_);
lean_dec(v___f_6170_);
v_a_6179_ = lean_ctor_get(v_x_6177_, 0);
v_isSharedCheck_6187_ = !lean_is_exclusive(v_x_6177_);
if (v_isSharedCheck_6187_ == 0)
{
v___x_6181_ = v_x_6177_;
v_isShared_6182_ = v_isSharedCheck_6187_;
goto v_resetjp_6180_;
}
else
{
lean_inc(v_a_6179_);
lean_dec(v_x_6177_);
v___x_6181_ = lean_box(0);
v_isShared_6182_ = v_isSharedCheck_6187_;
goto v_resetjp_6180_;
}
v_resetjp_6180_:
{
lean_object* v___x_6184_; 
if (v_isShared_6182_ == 0)
{
v___x_6184_ = v___x_6181_;
goto v_reusejp_6183_;
}
else
{
lean_object* v_reuseFailAlloc_6186_; 
v_reuseFailAlloc_6186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6186_, 0, v_a_6179_);
v___x_6184_ = v_reuseFailAlloc_6186_;
goto v_reusejp_6183_;
}
v_reusejp_6183_:
{
lean_object* v___x_6185_; 
v___x_6185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6185_, 0, v___x_6184_);
return v___x_6185_;
}
}
}
else
{
lean_object* v_a_6188_; lean_object* v___f_6189_; lean_object* v___f_6190_; lean_object* v___x_6191_; uint8_t v___x_6192_; lean_object* v___x_6193_; lean_object* v___x_6194_; 
v_a_6188_ = lean_ctor_get(v_x_6177_, 0);
lean_inc_n(v_a_6188_, 2);
lean_dec_ref_known(v_x_6177_, 1);
v___f_6189_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__5___boxed), 7, 5);
lean_closure_set(v___f_6189_, 0, v___f_6170_);
lean_closure_set(v___f_6189_, 1, v___f_6171_);
lean_closure_set(v___f_6189_, 2, v_prio_6172_);
lean_closure_set(v___f_6189_, 3, v___f_6173_);
lean_closure_set(v___f_6189_, 4, v_a_6188_);
v___f_6190_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__6___boxed), 4, 2);
lean_closure_set(v___f_6190_, 0, v_a_6188_);
lean_closure_set(v___f_6190_, 1, v___f_6174_);
v___x_6191_ = lean_unsigned_to_nat(0u);
v___x_6192_ = 0;
v___x_6193_ = lean_apply_3(v_inst_6175_, v_xs_6176_, v___f_6189_, lean_box(0));
v___x_6194_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6191_, v___x_6192_, v___x_6193_, v___f_6190_);
return v___x_6194_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__7___boxed(lean_object* v___f_6195_, lean_object* v___f_6196_, lean_object* v_prio_6197_, lean_object* v___f_6198_, lean_object* v___f_6199_, lean_object* v_inst_6200_, lean_object* v_xs_6201_, lean_object* v_x_6202_, lean_object* v___y_6203_){
_start:
{
lean_object* v_res_6204_; 
v_res_6204_ = l_Std_Async_Async_raceAll___redArg___lam__7(v___f_6195_, v___f_6196_, v_prio_6197_, v___f_6198_, v___f_6199_, v_inst_6200_, v_xs_6201_, v_x_6202_);
return v_res_6204_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__8(lean_object* v___f_6205_, lean_object* v___f_6206_, lean_object* v___f_6207_, lean_object* v_prio_6208_, lean_object* v___f_6209_, lean_object* v_inst_6210_, lean_object* v_xs_6211_, lean_object* v_x_6212_){
_start:
{
if (lean_ptr_tag(v_x_6212_) == 0)
{
lean_object* v_a_6214_; lean_object* v___x_6216_; uint8_t v_isShared_6217_; uint8_t v_isSharedCheck_6222_; 
lean_dec(v_xs_6211_);
lean_dec_ref(v_inst_6210_);
lean_dec_ref(v___f_6209_);
lean_dec(v_prio_6208_);
lean_dec(v___f_6207_);
lean_dec_ref(v___f_6206_);
lean_dec_ref(v___f_6205_);
v_a_6214_ = lean_ctor_get(v_x_6212_, 0);
v_isSharedCheck_6222_ = !lean_is_exclusive(v_x_6212_);
if (v_isSharedCheck_6222_ == 0)
{
v___x_6216_ = v_x_6212_;
v_isShared_6217_ = v_isSharedCheck_6222_;
goto v_resetjp_6215_;
}
else
{
lean_inc(v_a_6214_);
lean_dec(v_x_6212_);
v___x_6216_ = lean_box(0);
v_isShared_6217_ = v_isSharedCheck_6222_;
goto v_resetjp_6215_;
}
v_resetjp_6215_:
{
lean_object* v___x_6219_; 
if (v_isShared_6217_ == 0)
{
v___x_6219_ = v___x_6216_;
goto v_reusejp_6218_;
}
else
{
lean_object* v_reuseFailAlloc_6221_; 
v_reuseFailAlloc_6221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6221_, 0, v_a_6214_);
v___x_6219_ = v_reuseFailAlloc_6221_;
goto v_reusejp_6218_;
}
v_reusejp_6218_:
{
lean_object* v___x_6220_; 
v___x_6220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6220_, 0, v___x_6219_);
return v___x_6220_;
}
}
}
else
{
lean_object* v_a_6223_; lean_object* v___x_6225_; uint8_t v_isShared_6226_; uint8_t v_isSharedCheck_6242_; 
v_a_6223_ = lean_ctor_get(v_x_6212_, 0);
v_isSharedCheck_6242_ = !lean_is_exclusive(v_x_6212_);
if (v_isSharedCheck_6242_ == 0)
{
v___x_6225_ = v_x_6212_;
v_isShared_6226_ = v_isSharedCheck_6242_;
goto v_resetjp_6224_;
}
else
{
lean_inc(v_a_6223_);
lean_dec(v_x_6212_);
v___x_6225_ = lean_box(0);
v_isShared_6226_ = v_isSharedCheck_6242_;
goto v_resetjp_6224_;
}
v_resetjp_6224_:
{
lean_object* v___f_6227_; lean_object* v___f_6228_; lean_object* v___f_6229_; lean_object* v___f_6230_; lean_object* v___f_6231_; uint8_t v___x_6232_; lean_object* v___x_6233_; uint8_t v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; lean_object* v___x_6238_; 
lean_inc(v_a_6223_);
v___f_6227_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__3___boxed), 5, 3);
lean_closure_set(v___f_6227_, 0, v_a_6223_);
lean_closure_set(v___f_6227_, 1, v___f_6205_);
lean_closure_set(v___f_6227_, 2, v___f_6206_);
lean_inc_ref(v___f_6227_);
v___f_6228_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_6228_, 0, v___f_6227_);
v___f_6229_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_6229_, 0, v___f_6227_);
lean_closure_set(v___f_6229_, 1, v___f_6228_);
v___f_6230_ = lean_alloc_closure((void*)(l_Std_Async_Async_race___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_6230_, 0, v_a_6223_);
v___f_6231_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__7___boxed), 9, 7);
lean_closure_set(v___f_6231_, 0, v___f_6207_);
lean_closure_set(v___f_6231_, 1, v___f_6230_);
lean_closure_set(v___f_6231_, 2, v_prio_6208_);
lean_closure_set(v___f_6231_, 3, v___f_6209_);
lean_closure_set(v___f_6231_, 4, v___f_6229_);
lean_closure_set(v___f_6231_, 5, v_inst_6210_);
lean_closure_set(v___f_6231_, 6, v_xs_6211_);
v___x_6232_ = 1;
v___x_6233_ = lean_unsigned_to_nat(0u);
v___x_6234_ = 0;
v___x_6235_ = lean_box(v___x_6232_);
v___x_6236_ = lean_st_mk_ref(v___x_6235_);
if (v_isShared_6226_ == 0)
{
lean_ctor_set(v___x_6225_, 0, v___x_6236_);
v___x_6238_ = v___x_6225_;
goto v_reusejp_6237_;
}
else
{
lean_object* v_reuseFailAlloc_6241_; 
v_reuseFailAlloc_6241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6241_, 0, v___x_6236_);
v___x_6238_ = v_reuseFailAlloc_6241_;
goto v_reusejp_6237_;
}
v_reusejp_6237_:
{
lean_object* v___x_6239_; lean_object* v___x_6240_; 
v___x_6239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6239_, 0, v___x_6238_);
v___x_6240_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6233_, v___x_6234_, v___x_6239_, v___f_6231_);
return v___x_6240_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___lam__8___boxed(lean_object* v___f_6243_, lean_object* v___f_6244_, lean_object* v___f_6245_, lean_object* v_prio_6246_, lean_object* v___f_6247_, lean_object* v_inst_6248_, lean_object* v_xs_6249_, lean_object* v_x_6250_, lean_object* v___y_6251_){
_start:
{
lean_object* v_res_6252_; 
v_res_6252_ = l_Std_Async_Async_raceAll___redArg___lam__8(v___f_6243_, v___f_6244_, v___f_6245_, v_prio_6246_, v___f_6247_, v_inst_6248_, v_xs_6249_, v_x_6250_);
return v_res_6252_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg(lean_object* v_inst_6253_, lean_object* v_xs_6254_, lean_object* v_prio_6255_){
_start:
{
lean_object* v___f_6257_; lean_object* v___f_6258_; lean_object* v___f_6259_; lean_object* v___f_6260_; lean_object* v___f_6261_; lean_object* v___x_6262_; uint8_t v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; lean_object* v___x_6266_; lean_object* v___x_6267_; 
v___f_6257_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_6258_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_6259_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_6260_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_6261_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_6261_, 0, v___f_6259_);
lean_closure_set(v___f_6261_, 1, v___f_6258_);
lean_closure_set(v___f_6261_, 2, v___f_6260_);
lean_closure_set(v___f_6261_, 3, v_prio_6255_);
lean_closure_set(v___f_6261_, 4, v___f_6257_);
lean_closure_set(v___f_6261_, 5, v_inst_6253_);
lean_closure_set(v___f_6261_, 6, v_xs_6254_);
v___x_6262_ = lean_unsigned_to_nat(0u);
v___x_6263_ = 0;
v___x_6264_ = lean_io_promise_new();
v___x_6265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6265_, 0, v___x_6264_);
v___x_6266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6266_, 0, v___x_6265_);
v___x_6267_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6262_, v___x_6263_, v___x_6266_, v___f_6261_);
return v___x_6267_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___redArg___boxed(lean_object* v_inst_6268_, lean_object* v_xs_6269_, lean_object* v_prio_6270_, lean_object* v_a_6271_){
_start:
{
lean_object* v_res_6272_; 
v_res_6272_ = l_Std_Async_Async_raceAll___redArg(v_inst_6268_, v_xs_6269_, v_prio_6270_);
return v_res_6272_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll(lean_object* v_c_6273_, lean_object* v_00_u03b1_6274_, lean_object* v_inst_6275_, lean_object* v_xs_6276_, lean_object* v_prio_6277_){
_start:
{
lean_object* v___f_6279_; lean_object* v___f_6280_; lean_object* v___f_6281_; lean_object* v___f_6282_; lean_object* v___f_6283_; lean_object* v___x_6284_; uint8_t v___x_6285_; lean_object* v___x_6286_; lean_object* v___x_6287_; lean_object* v___x_6288_; lean_object* v___x_6289_; 
v___f_6279_ = ((lean_object*)(l_Std_Async_EAsync_instMonadAsyncAsyncTaskError___closed__0));
v___f_6280_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__0));
v___f_6281_ = ((lean_object*)(l_Std_Async_Async_race___redArg___closed__1));
v___f_6282_ = ((lean_object*)(l_Std_Async_BaseAsync_race___redArg___closed__0));
v___f_6283_ = lean_alloc_closure((void*)(l_Std_Async_Async_raceAll___redArg___lam__8___boxed), 9, 7);
lean_closure_set(v___f_6283_, 0, v___f_6281_);
lean_closure_set(v___f_6283_, 1, v___f_6280_);
lean_closure_set(v___f_6283_, 2, v___f_6282_);
lean_closure_set(v___f_6283_, 3, v_prio_6277_);
lean_closure_set(v___f_6283_, 4, v___f_6279_);
lean_closure_set(v___f_6283_, 5, v_inst_6275_);
lean_closure_set(v___f_6283_, 6, v_xs_6276_);
v___x_6284_ = lean_unsigned_to_nat(0u);
v___x_6285_ = 0;
v___x_6286_ = lean_io_promise_new();
v___x_6287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6287_, 0, v___x_6286_);
v___x_6288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6288_, 0, v___x_6287_);
v___x_6289_ = l___private_Std_Async_Basic_0__Std_Async_BaseAsync_bind_bindAsyncTask___redArg(v___x_6284_, v___x_6285_, v___x_6288_, v___f_6283_);
return v___x_6289_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_Async_raceAll___boxed(lean_object* v_c_6290_, lean_object* v_00_u03b1_6291_, lean_object* v_inst_6292_, lean_object* v_xs_6293_, lean_object* v_prio_6294_, lean_object* v_a_6295_){
_start:
{
lean_object* v_res_6296_; 
v_res_6296_ = l_Std_Async_Async_raceAll(v_c_6290_, v_00_u03b1_6291_, v_inst_6292_, v_xs_6293_, v_prio_6294_);
return v_res_6296_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_background___redArg(lean_object* v_inst_6297_, lean_object* v_inst_6298_, lean_object* v_action_6299_, lean_object* v_prio_6300_){
_start:
{
lean_object* v_toApplicative_6301_; lean_object* v_toFunctor_6302_; lean_object* v_mapConst_6303_; lean_object* v___x_6304_; lean_object* v___x_6305_; lean_object* v___x_6306_; 
v_toApplicative_6301_ = lean_ctor_get(v_inst_6297_, 0);
lean_inc_ref(v_toApplicative_6301_);
lean_dec_ref(v_inst_6297_);
v_toFunctor_6302_ = lean_ctor_get(v_toApplicative_6301_, 0);
lean_inc_ref(v_toFunctor_6302_);
lean_dec_ref(v_toApplicative_6301_);
v_mapConst_6303_ = lean_ctor_get(v_toFunctor_6302_, 1);
lean_inc(v_mapConst_6303_);
lean_dec_ref(v_toFunctor_6302_);
v___x_6304_ = lean_apply_3(v_inst_6298_, lean_box(0), v_action_6299_, v_prio_6300_);
v___x_6305_ = lean_box(0);
v___x_6306_ = lean_apply_4(v_mapConst_6303_, lean_box(0), lean_box(0), v___x_6305_, v___x_6304_);
return v___x_6306_;
}
}
LEAN_EXPORT lean_object* l_Std_Async_background(lean_object* v_m_6307_, lean_object* v_t_6308_, lean_object* v_00_u03b1_6309_, lean_object* v_inst_6310_, lean_object* v_inst_6311_, lean_object* v_action_6312_, lean_object* v_prio_6313_){
_start:
{
lean_object* v_toApplicative_6314_; lean_object* v_toFunctor_6315_; lean_object* v_mapConst_6316_; lean_object* v___x_6317_; lean_object* v___x_6318_; lean_object* v___x_6319_; 
v_toApplicative_6314_ = lean_ctor_get(v_inst_6310_, 0);
lean_inc_ref(v_toApplicative_6314_);
lean_dec_ref(v_inst_6310_);
v_toFunctor_6315_ = lean_ctor_get(v_toApplicative_6314_, 0);
lean_inc_ref(v_toFunctor_6315_);
lean_dec_ref(v_toApplicative_6314_);
v_mapConst_6316_ = lean_ctor_get(v_toFunctor_6315_, 1);
lean_inc(v_mapConst_6316_);
lean_dec_ref(v_toFunctor_6315_);
v___x_6317_ = lean_apply_3(v_inst_6311_, lean_box(0), v_action_6312_, v_prio_6313_);
v___x_6318_ = lean_box(0);
v___x_6319_ = lean_apply_4(v_mapConst_6316_, lean_box(0), lean_box(0), v___x_6318_, v___x_6317_);
return v___x_6319_;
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
