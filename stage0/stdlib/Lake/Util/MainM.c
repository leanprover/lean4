// Lean compiler output
// Module: Lake.Util.MainM
// Imports: public import Lake.Util.Log public import Lake.Util.Exit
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
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lake_OutStream_get(lean_object*);
uint8_t l_Lake_AnsiMode_isEnabled(lean_object*, uint8_t);
lean_object* l_Lake_logToStream(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lake_OutStream_logEntry(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_instMonadBaseIO;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lake_Log_maxLv(lean_object*);
uint8_t l_Lake_instOrdLogLevel_ord(uint8_t, uint8_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__13___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMonadMainM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadMainM___aux__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadMainM___closed__0 = (const lean_object*)&l_Lake_instMonadMainM___closed__0_value;
static const lean_closure_object l_Lake_instMonadMainM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadMainM___aux__3___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadMainM___closed__1 = (const lean_object*)&l_Lake_instMonadMainM___closed__1_value;
static const lean_ctor_object l_Lake_instMonadMainM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instMonadMainM___closed__0_value),((lean_object*)&l_Lake_instMonadMainM___closed__1_value)}};
static const lean_object* l_Lake_instMonadMainM___closed__2 = (const lean_object*)&l_Lake_instMonadMainM___closed__2_value;
static const lean_closure_object l_Lake_instMonadMainM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadMainM___aux__5___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadMainM___closed__3 = (const lean_object*)&l_Lake_instMonadMainM___closed__3_value;
static const lean_closure_object l_Lake_instMonadMainM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadMainM___aux__7___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadMainM___closed__4 = (const lean_object*)&l_Lake_instMonadMainM___closed__4_value;
static const lean_closure_object l_Lake_instMonadMainM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadMainM___aux__9___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadMainM___closed__5 = (const lean_object*)&l_Lake_instMonadMainM___closed__5_value;
static const lean_closure_object l_Lake_instMonadMainM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadMainM___aux__11___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadMainM___closed__6 = (const lean_object*)&l_Lake_instMonadMainM___closed__6_value;
static const lean_ctor_object l_Lake_instMonadMainM___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instMonadMainM___closed__2_value),((lean_object*)&l_Lake_instMonadMainM___closed__3_value),((lean_object*)&l_Lake_instMonadMainM___closed__4_value),((lean_object*)&l_Lake_instMonadMainM___closed__5_value),((lean_object*)&l_Lake_instMonadMainM___closed__6_value)}};
static const lean_object* l_Lake_instMonadMainM___closed__7 = (const lean_object*)&l_Lake_instMonadMainM___closed__7_value;
static const lean_closure_object l_Lake_instMonadMainM___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadMainM___aux__13___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadMainM___closed__8 = (const lean_object*)&l_Lake_instMonadMainM___closed__8_value;
static const lean_ctor_object l_Lake_instMonadMainM___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_instMonadMainM___closed__7_value),((lean_object*)&l_Lake_instMonadMainM___closed__8_value)}};
static const lean_object* l_Lake_instMonadMainM___closed__9 = (const lean_object*)&l_Lake_instMonadMainM___closed__9_value;
LEAN_EXPORT const lean_object* l_Lake_instMonadMainM = (const lean_object*)&l_Lake_instMonadMainM___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadFinallyMainM___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadFinallyMainM___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadFinallyMainM___aux__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadFinallyMainM___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMonadFinallyMainM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadFinallyMainM___aux__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadFinallyMainM___closed__0 = (const lean_object*)&l_Lake_instMonadFinallyMainM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMonadFinallyMainM = (const lean_object*)&l_Lake_instMonadFinallyMainM___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadLiftBaseIOMainM___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadLiftBaseIOMainM___aux__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadLiftBaseIOMainM___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadLiftBaseIOMainM___aux__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMonadLiftBaseIOMainM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadLiftBaseIOMainM___aux__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadLiftBaseIOMainM___closed__0 = (const lean_object*)&l_Lake_instMonadLiftBaseIOMainM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMonadLiftBaseIOMainM = (const lean_object*)&l_Lake_instMonadLiftBaseIOMainM___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_mk___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_mk___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_mk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_mk___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_toEIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_toEIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_toEIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_toEIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lake_MainM_run___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_run___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lake_MainM_run(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_run___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_exit___redArg(uint32_t);
LEAN_EXPORT lean_object* l_Lake_MainM_exit___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_exit(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lake_MainM_exit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_MainM_instMonadExit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_exit___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MainM_instMonadExit___closed__0 = (const lean_object*)&l_Lake_MainM_instMonadExit___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MainM_instMonadExit = (const lean_object*)&l_Lake_MainM_instMonadExit___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchExit___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchExit___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchExit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchExit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchError___redArg___boxed__const__1;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchError___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchError___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchError(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchError___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_failure___redArg___boxed__const__1;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_failure___redArg();
LEAN_EXPORT lean_object* l_Lake_MainM_failure___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_failure(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_failure___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_orElse___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_orElse___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_orElse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_orElse___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_failure___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__0 = (const lean_object*)&l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__0_value;
static const lean_closure_object l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_orElse___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__1 = (const lean_object*)&l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_instMonadLog___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_instMonadLog___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_MainM_instMonadLog___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_instMonadLog___lam__0___boxed, .m_arity = 5, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_MainM_instMonadLog___closed__0 = (const lean_object*)&l_Lake_MainM_instMonadLog___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MainM_instMonadLog = (const lean_object*)&l_Lake_MainM_instMonadLog___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_error___redArg(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lake_MainM_error___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_error(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lake_MainM_error___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_instMonadError___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_instMonadError___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_MainM_instMonadError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_instMonadError___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MainM_instMonadError___closed__0 = (const lean_object*)&l_Lake_MainM_instMonadError___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MainM_instMonadError = (const lean_object*)&l_Lake_MainM_instMonadError___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_instMonadLiftIO___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_instMonadLiftIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_MainM_instMonadLiftIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_instMonadLiftIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MainM_instMonadLiftIO___closed__0 = (const lean_object*)&l_Lake_MainM_instMonadLiftIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MainM_instMonadLiftIO = (const lean_object*)&l_Lake_MainM_instMonadLiftIO___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_MainM_runLogIO___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_MainM_runLogIO___redArg___closed__0 = (const lean_object*)&l_Lake_MainM_runLogIO___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLogIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLogIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_MainM_liftLogIO_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_MainM_liftLogIO_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLogIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_liftLogIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLogIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_liftLogIO___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_MainM_instMonadLiftLogIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_liftLogIO___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MainM_instMonadLiftLogIO___closed__0 = (const lean_object*)&l_Lake_MainM_instMonadLiftLogIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MainM_instMonadLiftLogIO = (const lean_object*)&l_Lake_MainM_instMonadLiftLogIO___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLoggerIO___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLoggerIO(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLoggerIO___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLoggerIO(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_MainM_instMonadLiftLoggerIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_MainM_liftLoggerIO___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_MainM_instMonadLiftLoggerIO___closed__0 = (const lean_object*)&l_Lake_MainM_instMonadLiftLoggerIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_MainM_instMonadLiftLoggerIO = (const lean_object*)&l_Lake_MainM_instMonadLiftLoggerIO___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__1___redArg(lean_object* v_a_1_, lean_object* v_a_2_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_apply_1(v_a_2_, lean_box(0));
if (lean_ptr_tag(v___x_4_) == 0)
{
lean_object* v_a_5_; lean_object* v___x_6_; uint8_t v_tag_7_; 
v_a_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc(v_a_5_);
lean_dec_ref_known(v___x_4_, 1);
v___x_6_ = lean_apply_1(v_a_1_, v_a_5_);
v_tag_7_ = 0;
struct lean_results_1 _res = {v___x_6_, v_tag_7_};
return _res;
}
else
{
lean_object* v_a_8_; uint8_t v_tag_9_; 
lean_dec(v_a_1_);
v_a_8_ = lean_ctor_get(v___x_4_, 0);
lean_inc(v_a_8_);
lean_dec_ref_known(v___x_4_, 1);
v_tag_9_ = 1;
struct lean_results_1 _res = {v_a_8_, v_tag_9_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__1___redArg___boxed(lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v_res_13_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__1___redArg(v_a_10_, v_a_11_);
v_res_13_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_13_, 0, _res.v0);
}
return v_res_13_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__1(lean_object* v_00_u03b1_14_, lean_object* v_00_u03b2_15_, lean_object* v_a_16_, lean_object* v_a_17_){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = lean_apply_1(v_a_17_, lean_box(0));
if (lean_ptr_tag(v___x_19_) == 0)
{
lean_object* v_a_20_; lean_object* v___x_21_; uint8_t v_tag_22_; 
v_a_20_ = lean_ctor_get(v___x_19_, 0);
lean_inc(v_a_20_);
lean_dec_ref_known(v___x_19_, 1);
v___x_21_ = lean_apply_1(v_a_16_, v_a_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v___x_21_, v_tag_22_};
return _res;
}
else
{
lean_object* v_a_23_; uint8_t v_tag_24_; 
lean_dec(v_a_16_);
v_a_23_ = lean_ctor_get(v___x_19_, 0);
lean_inc(v_a_23_);
lean_dec_ref_known(v___x_19_, 1);
v_tag_24_ = 1;
struct lean_results_1 _res = {v_a_23_, v_tag_24_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__1___boxed(lean_object* v_00_u03b1_25_, lean_object* v_00_u03b2_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__1(v_00_u03b1_25_, v_00_u03b2_26_, v_a_27_, v_a_28_);
v_res_30_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_30_, 0, _res.v0);
}
return v_res_30_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__3___redArg(lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = lean_apply_1(v_a_32_, lean_box(0));
if (lean_ptr_tag(v___x_34_) == 0)
{
uint8_t v_tag_35_; 
lean_dec_ref_known(v___x_34_, 1);
v_tag_35_ = 0;
struct lean_results_1 _res = {v_a_31_, v_tag_35_};
return _res;
}
else
{
lean_object* v_a_36_; uint8_t v_tag_37_; 
lean_dec(v_a_31_);
v_a_36_ = lean_ctor_get(v___x_34_, 0);
lean_inc(v_a_36_);
lean_dec_ref_known(v___x_34_, 1);
v_tag_37_ = 1;
struct lean_results_1 _res = {v_a_36_, v_tag_37_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__3___redArg___boxed(lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__3___redArg(v_a_38_, v_a_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__3(lean_object* v_00_u03b1_42_, lean_object* v_00_u03b2_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = lean_apply_1(v_a_45_, lean_box(0));
if (lean_ptr_tag(v___x_47_) == 0)
{
uint8_t v_tag_48_; 
lean_dec_ref_known(v___x_47_, 1);
v_tag_48_ = 0;
struct lean_results_1 _res = {v_a_44_, v_tag_48_};
return _res;
}
else
{
lean_object* v_a_49_; uint8_t v_tag_50_; 
lean_dec(v_a_44_);
v_a_49_ = lean_ctor_get(v___x_47_, 0);
lean_inc(v_a_49_);
lean_dec_ref_known(v___x_47_, 1);
v_tag_50_ = 1;
struct lean_results_1 _res = {v_a_49_, v_tag_50_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__3___boxed(lean_object* v_00_u03b1_51_, lean_object* v_00_u03b2_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__3(v_00_u03b1_51_, v_00_u03b2_52_, v_a_53_, v_a_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__5___redArg(lean_object* v_a_57_){
_start:
{
uint8_t v_tag_59_; 
v_tag_59_ = 0;
struct lean_results_1 _res = {v_a_57_, v_tag_59_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__5___redArg___boxed(lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_res_62_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__5___redArg(v_a_60_);
v_res_62_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_62_, 0, _res.v0);
}
return v_res_62_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__5(lean_object* v_00_u03b1_63_, lean_object* v_a_64_){
_start:
{
uint8_t v_tag_66_; 
v_tag_66_ = 0;
struct lean_results_1 _res = {v_a_64_, v_tag_66_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__5___boxed(lean_object* v_00_u03b1_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__5(v_00_u03b1_67_, v_a_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__7___redArg(lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_apply_1(v_a_71_, lean_box(0));
if (lean_ptr_tag(v___x_74_) == 0)
{
lean_object* v_a_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v_a_75_ = lean_ctor_get(v___x_74_, 0);
lean_inc(v_a_75_);
lean_dec_ref_known(v___x_74_, 1);
v___x_76_ = lean_box(0);
v___x_77_ = lean_apply_2(v_a_72_, v___x_76_, lean_box(0));
if (lean_ptr_tag(v___x_77_) == 0)
{
lean_object* v_a_78_; lean_object* v___x_79_; uint8_t v_tag_80_; 
v_a_78_ = lean_ctor_get(v___x_77_, 0);
lean_inc(v_a_78_);
lean_dec_ref_known(v___x_77_, 1);
v___x_79_ = lean_apply_1(v_a_75_, v_a_78_);
v_tag_80_ = 0;
struct lean_results_1 _res = {v___x_79_, v_tag_80_};
return _res;
}
else
{
lean_object* v_a_81_; uint8_t v_tag_82_; 
lean_dec(v_a_75_);
v_a_81_ = lean_ctor_get(v___x_77_, 0);
lean_inc(v_a_81_);
lean_dec_ref_known(v___x_77_, 1);
v_tag_82_ = 1;
struct lean_results_1 _res = {v_a_81_, v_tag_82_};
return _res;
}
}
else
{
lean_object* v_a_83_; uint8_t v_tag_84_; 
lean_dec_ref(v_a_72_);
v_a_83_ = lean_ctor_get(v___x_74_, 0);
lean_inc(v_a_83_);
lean_dec_ref_known(v___x_74_, 1);
v_tag_84_ = 1;
struct lean_results_1 _res = {v_a_83_, v_tag_84_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__7___redArg___boxed(lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__7___redArg(v_a_85_, v_a_86_);
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
return v_res_88_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__7(lean_object* v_00_u03b1_89_, lean_object* v_00_u03b2_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = lean_apply_1(v_a_91_, lean_box(0));
if (lean_ptr_tag(v___x_94_) == 0)
{
lean_object* v_a_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v_a_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_a_95_);
lean_dec_ref_known(v___x_94_, 1);
v___x_96_ = lean_box(0);
v___x_97_ = lean_apply_2(v_a_92_, v___x_96_, lean_box(0));
if (lean_ptr_tag(v___x_97_) == 0)
{
lean_object* v_a_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
v_a_98_ = lean_ctor_get(v___x_97_, 0);
lean_inc(v_a_98_);
lean_dec_ref_known(v___x_97_, 1);
v___x_99_ = lean_apply_1(v_a_95_, v_a_98_);
v_tag_100_ = 0;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
else
{
lean_object* v_a_101_; uint8_t v_tag_102_; 
lean_dec(v_a_95_);
v_a_101_ = lean_ctor_get(v___x_97_, 0);
lean_inc(v_a_101_);
lean_dec_ref_known(v___x_97_, 1);
v_tag_102_ = 1;
struct lean_results_1 _res = {v_a_101_, v_tag_102_};
return _res;
}
}
else
{
lean_object* v_a_103_; uint8_t v_tag_104_; 
lean_dec_ref(v_a_92_);
v_a_103_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_a_103_);
lean_dec_ref_known(v___x_94_, 1);
v_tag_104_ = 1;
struct lean_results_1 _res = {v_a_103_, v_tag_104_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__7___boxed(lean_object* v_00_u03b1_105_, lean_object* v_00_u03b2_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__7(v_00_u03b1_105_, v_00_u03b2_106_, v_a_107_, v_a_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__9___redArg(lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = lean_apply_1(v_a_111_, lean_box(0));
if (lean_ptr_tag(v___x_114_) == 0)
{
lean_object* v_a_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v_a_115_ = lean_ctor_get(v___x_114_, 0);
lean_inc(v_a_115_);
lean_dec_ref_known(v___x_114_, 1);
v___x_116_ = lean_box(0);
v___x_117_ = lean_apply_2(v_a_112_, v___x_116_, lean_box(0));
if (lean_ptr_tag(v___x_117_) == 0)
{
uint8_t v_tag_118_; 
lean_dec_ref_known(v___x_117_, 1);
v_tag_118_ = 0;
struct lean_results_1 _res = {v_a_115_, v_tag_118_};
return _res;
}
else
{
lean_object* v_a_119_; uint8_t v_tag_120_; 
lean_dec(v_a_115_);
v_a_119_ = lean_ctor_get(v___x_117_, 0);
lean_inc(v_a_119_);
lean_dec_ref_known(v___x_117_, 1);
v_tag_120_ = 1;
struct lean_results_1 _res = {v_a_119_, v_tag_120_};
return _res;
}
}
else
{
lean_dec_ref(v_a_112_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_114_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_114_);
lean_dec_ref(v___x_114_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__9___redArg___boxed(lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v_res_124_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__9___redArg(v_a_121_, v_a_122_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
return v_res_124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__9(lean_object* v_00_u03b1_125_, lean_object* v_00_u03b2_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = lean_apply_1(v_a_127_, lean_box(0));
if (lean_ptr_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc(v_a_131_);
lean_dec_ref_known(v___x_130_, 1);
v___x_132_ = lean_box(0);
v___x_133_ = lean_apply_2(v_a_128_, v___x_132_, lean_box(0));
if (lean_ptr_tag(v___x_133_) == 0)
{
uint8_t v_tag_134_; 
lean_dec_ref_known(v___x_133_, 1);
v_tag_134_ = 0;
struct lean_results_1 _res = {v_a_131_, v_tag_134_};
return _res;
}
else
{
lean_object* v_a_135_; uint8_t v_tag_136_; 
lean_dec(v_a_131_);
v_a_135_ = lean_ctor_get(v___x_133_, 0);
lean_inc(v_a_135_);
lean_dec_ref_known(v___x_133_, 1);
v_tag_136_ = 1;
struct lean_results_1 _res = {v_a_135_, v_tag_136_};
return _res;
}
}
else
{
lean_dec_ref(v_a_128_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_130_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_130_);
lean_dec_ref(v___x_130_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__9___boxed(lean_object* v_00_u03b1_137_, lean_object* v_00_u03b2_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__9(v_00_u03b1_137_, v_00_u03b2_138_, v_a_139_, v_a_140_);
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
return v_res_142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__11___redArg(lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = lean_apply_1(v_a_143_, lean_box(0));
if (lean_ptr_tag(v___x_146_) == 0)
{
lean_object* v___x_147_; lean_object* v___x_148_; 
lean_dec_ref_known(v___x_146_, 1);
v___x_147_ = lean_box(0);
v___x_148_ = lean_apply_2(v_a_144_, v___x_147_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_148_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_148_);
lean_dec_ref(v___x_148_);
return _res;
}
else
{
lean_object* v_a_149_; uint8_t v_tag_150_; 
lean_dec_ref(v_a_144_);
v_a_149_ = lean_ctor_get(v___x_146_, 0);
lean_inc(v_a_149_);
lean_dec_ref_known(v___x_146_, 1);
v_tag_150_ = 1;
struct lean_results_1 _res = {v_a_149_, v_tag_150_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__11___redArg___boxed(lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_res_154_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__11___redArg(v_a_151_, v_a_152_);
v_res_154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_154_, 0, _res.v0);
}
return v_res_154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__11(lean_object* v_00_u03b1_155_, lean_object* v_00_u03b2_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = lean_apply_1(v_a_157_, lean_box(0));
if (lean_ptr_tag(v___x_160_) == 0)
{
lean_object* v___x_161_; lean_object* v___x_162_; 
lean_dec_ref_known(v___x_160_, 1);
v___x_161_ = lean_box(0);
v___x_162_ = lean_apply_2(v_a_158_, v___x_161_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_162_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_162_);
lean_dec_ref(v___x_162_);
return _res;
}
else
{
lean_object* v_a_163_; uint8_t v_tag_164_; 
lean_dec_ref(v_a_158_);
v_a_163_ = lean_ctor_get(v___x_160_, 0);
lean_inc(v_a_163_);
lean_dec_ref_known(v___x_160_, 1);
v_tag_164_ = 1;
struct lean_results_1 _res = {v_a_163_, v_tag_164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__11___boxed(lean_object* v_00_u03b1_165_, lean_object* v_00_u03b2_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__11(v_00_u03b1_165_, v_00_u03b2_166_, v_a_167_, v_a_168_);
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__13___redArg(lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = lean_apply_1(v_a_171_, lean_box(0));
if (lean_ptr_tag(v___x_174_) == 0)
{
lean_object* v_a_175_; lean_object* v___x_176_; 
v_a_175_ = lean_ctor_get(v___x_174_, 0);
lean_inc(v_a_175_);
lean_dec_ref_known(v___x_174_, 1);
v___x_176_ = lean_apply_2(v_a_172_, v_a_175_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_176_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_176_);
lean_dec_ref(v___x_176_);
return _res;
}
else
{
lean_object* v_a_177_; uint8_t v_tag_178_; 
lean_dec_ref(v_a_172_);
v_a_177_ = lean_ctor_get(v___x_174_, 0);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_174_, 1);
v_tag_178_ = 1;
struct lean_results_1 _res = {v_a_177_, v_tag_178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__13___redArg___boxed(lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v_res_182_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__13___redArg(v_a_179_, v_a_180_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
return v_res_182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadMainM___aux__13(lean_object* v_00_u03b1_183_, lean_object* v_00_u03b2_184_, lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_apply_1(v_a_185_, lean_box(0));
if (lean_ptr_tag(v___x_188_) == 0)
{
lean_object* v_a_189_; lean_object* v___x_190_; 
v_a_189_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_a_189_);
lean_dec_ref_known(v___x_188_, 1);
v___x_190_ = lean_apply_2(v_a_186_, v_a_189_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_190_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_190_);
lean_dec_ref(v___x_190_);
return _res;
}
else
{
lean_object* v_a_191_; uint8_t v_tag_192_; 
lean_dec_ref(v_a_186_);
v_a_191_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_a_191_);
lean_dec_ref_known(v___x_188_, 1);
v_tag_192_ = 1;
struct lean_results_1 _res = {v_a_191_, v_tag_192_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadMainM___aux__13___boxed(lean_object* v_00_u03b1_193_, lean_object* v_00_u03b2_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lake_instMonadMainM___aux__13(v_00_u03b1_193_, v_00_u03b2_194_, v_a_195_, v_a_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
return v_res_198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadFinallyMainM___aux__1___redArg(lean_object* v_x_219_, lean_object* v_f_220_){
_start:
{
lean_object* v_r_222_; 
v_r_222_ = lean_apply_1(v_x_219_, lean_box(0));
if (lean_ptr_tag(v_r_222_) == 0)
{
lean_object* v_a_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_236_; 
v_a_223_ = lean_ctor_get(v_r_222_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v_r_222_);
if (v_isSharedCheck_236_ == 0)
{
v___x_225_ = v_r_222_;
v_isShared_226_ = v_isSharedCheck_236_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_a_223_);
lean_dec(v_r_222_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_236_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v___x_228_; 
lean_inc(v_a_223_);
if (v_isShared_226_ == 0)
{
lean_ctor_set_tag(v___x_225_, 1);
v___x_228_ = v___x_225_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v_a_223_);
v___x_228_ = v_reuseFailAlloc_235_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_229_; 
v___x_229_ = lean_apply_2(v_f_220_, v___x_228_, lean_box(0));
if (lean_ptr_tag(v___x_229_) == 0)
{
lean_object* v_a_230_; lean_object* v___x_231_; uint8_t v_tag_232_; 
v_a_230_ = lean_ctor_get(v___x_229_, 0);
lean_inc(v_a_230_);
lean_dec_ref_known(v___x_229_, 1);
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v_a_223_);
lean_ctor_set(v___x_231_, 1, v_a_230_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
else
{
lean_object* v_a_233_; uint8_t v_tag_234_; 
lean_dec(v_a_223_);
v_a_233_ = lean_ctor_get(v___x_229_, 0);
lean_inc(v_a_233_);
lean_dec_ref_known(v___x_229_, 1);
v_tag_234_ = 1;
struct lean_results_1 _res = {v_a_233_, v_tag_234_};
return _res;
}
}
}
}
else
{
lean_object* v_a_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v_a_237_ = lean_ctor_get(v_r_222_, 0);
lean_inc(v_a_237_);
lean_dec_ref_known(v_r_222_, 1);
v___x_238_ = lean_box(0);
v___x_239_ = lean_apply_2(v_f_220_, v___x_238_, lean_box(0));
if (lean_ptr_tag(v___x_239_) == 0)
{
uint8_t v_tag_240_; 
lean_dec_ref_known(v___x_239_, 1);
v_tag_240_ = 1;
struct lean_results_1 _res = {v_a_237_, v_tag_240_};
return _res;
}
else
{
lean_object* v_a_241_; uint8_t v_tag_242_; 
lean_dec(v_a_237_);
v_a_241_ = lean_ctor_get(v___x_239_, 0);
lean_inc(v_a_241_);
lean_dec_ref_known(v___x_239_, 1);
v_tag_242_ = 1;
struct lean_results_1 _res = {v_a_241_, v_tag_242_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadFinallyMainM___aux__1___redArg___boxed(lean_object* v_x_243_, lean_object* v_f_244_, lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l_Lake_instMonadFinallyMainM___aux__1___redArg(v_x_243_, v_f_244_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
return v_res_246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadFinallyMainM___aux__1(lean_object* v_00_u03b1_247_, lean_object* v_00_u03b2_248_, lean_object* v_x_249_, lean_object* v_f_250_){
_start:
{
lean_object* v_r_252_; 
v_r_252_ = lean_apply_1(v_x_249_, lean_box(0));
if (lean_ptr_tag(v_r_252_) == 0)
{
lean_object* v_a_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_266_; 
v_a_253_ = lean_ctor_get(v_r_252_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v_r_252_);
if (v_isSharedCheck_266_ == 0)
{
v___x_255_ = v_r_252_;
v_isShared_256_ = v_isSharedCheck_266_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_a_253_);
lean_dec(v_r_252_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_266_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v___x_258_; 
lean_inc(v_a_253_);
if (v_isShared_256_ == 0)
{
lean_ctor_set_tag(v___x_255_, 1);
v___x_258_ = v___x_255_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_a_253_);
v___x_258_ = v_reuseFailAlloc_265_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_object* v___x_259_; 
v___x_259_ = lean_apply_2(v_f_250_, v___x_258_, lean_box(0));
if (lean_ptr_tag(v___x_259_) == 0)
{
lean_object* v_a_260_; lean_object* v___x_261_; uint8_t v_tag_262_; 
v_a_260_ = lean_ctor_get(v___x_259_, 0);
lean_inc(v_a_260_);
lean_dec_ref_known(v___x_259_, 1);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v_a_253_);
lean_ctor_set(v___x_261_, 1, v_a_260_);
v_tag_262_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
else
{
lean_object* v_a_263_; uint8_t v_tag_264_; 
lean_dec(v_a_253_);
v_a_263_ = lean_ctor_get(v___x_259_, 0);
lean_inc(v_a_263_);
lean_dec_ref_known(v___x_259_, 1);
v_tag_264_ = 1;
struct lean_results_1 _res = {v_a_263_, v_tag_264_};
return _res;
}
}
}
}
else
{
lean_object* v_a_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v_a_267_ = lean_ctor_get(v_r_252_, 0);
lean_inc(v_a_267_);
lean_dec_ref_known(v_r_252_, 1);
v___x_268_ = lean_box(0);
v___x_269_ = lean_apply_2(v_f_250_, v___x_268_, lean_box(0));
if (lean_ptr_tag(v___x_269_) == 0)
{
uint8_t v_tag_270_; 
lean_dec_ref_known(v___x_269_, 1);
v_tag_270_ = 1;
struct lean_results_1 _res = {v_a_267_, v_tag_270_};
return _res;
}
else
{
lean_object* v_a_271_; uint8_t v_tag_272_; 
lean_dec(v_a_267_);
v_a_271_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_a_271_);
lean_dec_ref_known(v___x_269_, 1);
v_tag_272_ = 1;
struct lean_results_1 _res = {v_a_271_, v_tag_272_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadFinallyMainM___aux__1___boxed(lean_object* v_00_u03b1_273_, lean_object* v_00_u03b2_274_, lean_object* v_x_275_, lean_object* v_f_276_, lean_object* v_a_277_){
_start:
{
lean_object* v_res_278_; 
{
struct lean_results_1 _res = l_Lake_instMonadFinallyMainM___aux__1(v_00_u03b1_273_, v_00_u03b2_274_, v_x_275_, v_f_276_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadLiftBaseIOMainM___aux__1___redArg(lean_object* v_act_281_){
_start:
{
lean_object* v___x_283_; uint8_t v_tag_284_; 
v___x_283_ = lean_apply_1(v_act_281_, lean_box(0));
v_tag_284_ = 0;
struct lean_results_1 _res = {v___x_283_, v_tag_284_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadLiftBaseIOMainM___aux__1___redArg___boxed(lean_object* v_act_285_, lean_object* v_a_286_){
_start:
{
lean_object* v_res_287_; 
{
struct lean_results_1 _res = l_Lake_instMonadLiftBaseIOMainM___aux__1___redArg(v_act_285_);
v_res_287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_287_, 0, _res.v0);
}
return v_res_287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadLiftBaseIOMainM___aux__1(lean_object* v_00_u03b1_288_, lean_object* v_act_289_){
_start:
{
lean_object* v___x_291_; uint8_t v_tag_292_; 
v___x_291_ = lean_apply_1(v_act_289_, lean_box(0));
v_tag_292_ = 0;
struct lean_results_1 _res = {v___x_291_, v_tag_292_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadLiftBaseIOMainM___aux__1___boxed(lean_object* v_00_u03b1_293_, lean_object* v_act_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
{
struct lean_results_1 _res = l_Lake_instMonadLiftBaseIOMainM___aux__1(v_00_u03b1_293_, v_act_294_);
v_res_296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_296_, 0, _res.v0);
}
return v_res_296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_mk___redArg(lean_object* v_x_299_){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = lean_apply_1(v_x_299_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_301_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_301_);
lean_dec_ref(v___x_301_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_mk___redArg___boxed(lean_object* v_x_302_, lean_object* v_a_303_){
_start:
{
lean_object* v_res_304_; 
{
struct lean_results_1 _res = l_Lake_MainM_mk___redArg(v_x_302_);
v_res_304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_304_, 0, _res.v0);
}
return v_res_304_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_mk(lean_object* v_00_u03b1_305_, lean_object* v_x_306_){
_start:
{
lean_object* v___x_308_; 
v___x_308_ = lean_apply_1(v_x_306_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_308_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_308_);
lean_dec_ref(v___x_308_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_mk___boxed(lean_object* v_00_u03b1_309_, lean_object* v_x_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_Lake_MainM_mk(v_00_u03b1_309_, v_x_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_toEIO___redArg(lean_object* v_self_313_){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = lean_apply_1(v_self_313_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_315_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_315_);
lean_dec_ref(v___x_315_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_toEIO___redArg___boxed(lean_object* v_self_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
{
struct lean_results_1 _res = l_Lake_MainM_toEIO___redArg(v_self_316_);
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
return v_res_318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_toEIO(lean_object* v_00_u03b1_319_, lean_object* v_self_320_){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = lean_apply_1(v_self_320_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_322_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_322_);
lean_dec_ref(v___x_322_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_toEIO___boxed(lean_object* v_00_u03b1_323_, lean_object* v_self_324_, lean_object* v_a_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lake_MainM_toEIO(v_00_u03b1_323_, v_self_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO___redArg(lean_object* v_self_327_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = lean_apply_1(v_self_327_, lean_box(0));
if (lean_ptr_tag(v___x_329_) == 0)
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_337_; 
v_a_330_ = lean_ctor_get(v___x_329_, 0);
v_isSharedCheck_337_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_337_ == 0)
{
v___x_332_ = v___x_329_;
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v___x_329_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_335_; 
if (v_isShared_333_ == 0)
{
lean_ctor_set_tag(v___x_332_, 1);
v___x_335_ = v___x_332_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_a_330_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
else
{
lean_object* v_a_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_345_; 
v_a_338_ = lean_ctor_get(v___x_329_, 0);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_345_ == 0)
{
v___x_340_ = v___x_329_;
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_a_338_);
lean_dec(v___x_329_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_343_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set_tag(v___x_340_, 0);
v___x_343_ = v___x_340_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v_a_338_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO___redArg___boxed(lean_object* v_self_346_, lean_object* v_a_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Lake_MainM_toBaseIO___redArg(v_self_346_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO(lean_object* v_00_u03b1_349_, lean_object* v_self_350_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = lean_apply_1(v_self_350_, lean_box(0));
if (lean_ptr_tag(v___x_352_) == 0)
{
lean_object* v_a_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_360_; 
v_a_353_ = lean_ctor_get(v___x_352_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_352_);
if (v_isSharedCheck_360_ == 0)
{
v___x_355_ = v___x_352_;
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_a_353_);
lean_dec(v___x_352_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_360_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_358_; 
if (v_isShared_356_ == 0)
{
lean_ctor_set_tag(v___x_355_, 1);
v___x_358_ = v___x_355_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_a_353_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
else
{
lean_object* v_a_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_368_; 
v_a_361_ = lean_ctor_get(v___x_352_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_352_);
if (v_isSharedCheck_368_ == 0)
{
v___x_363_ = v___x_352_;
v_isShared_364_ = v_isSharedCheck_368_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_a_361_);
lean_dec(v___x_352_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_368_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_366_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set_tag(v___x_363_, 0);
v___x_366_ = v___x_363_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_a_361_);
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
}
LEAN_EXPORT lean_object* l_Lake_MainM_toBaseIO___boxed(lean_object* v_00_u03b1_369_, lean_object* v_self_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lake_MainM_toBaseIO(v_00_u03b1_369_, v_self_370_);
return v_res_372_;
}
}
LEAN_EXPORT uint32_t l_Lake_MainM_run___redArg(lean_object* v_self_373_){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = lean_apply_1(v_self_373_, lean_box(0));
if (lean_ptr_tag(v___x_375_) == 0)
{
uint32_t v___x_376_; 
lean_dec_ref_known(v___x_375_, 1);
v___x_376_ = 0;
return v___x_376_;
}
else
{
lean_object* v_a_377_; uint32_t v___x_378_; 
v_a_377_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_a_377_);
lean_dec_ref_known(v___x_375_, 1);
v___x_378_ = lean_unbox_uint32(v_a_377_);
lean_dec(v_a_377_);
return v___x_378_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_run___redArg___boxed(lean_object* v_self_379_, lean_object* v_a_380_){
_start:
{
uint32_t v_res_381_; lean_object* v_r_382_; 
v_res_381_ = l_Lake_MainM_run___redArg(v_self_379_);
v_r_382_ = lean_box_uint32(v_res_381_);
return v_r_382_;
}
}
LEAN_EXPORT uint32_t l_Lake_MainM_run(lean_object* v_00_u03b1_383_, lean_object* v_self_384_){
_start:
{
lean_object* v___x_386_; 
v___x_386_ = lean_apply_1(v_self_384_, lean_box(0));
if (lean_ptr_tag(v___x_386_) == 0)
{
uint32_t v___x_387_; 
lean_dec_ref_known(v___x_386_, 1);
v___x_387_ = 0;
return v___x_387_;
}
else
{
lean_object* v_a_388_; uint32_t v___x_389_; 
v_a_388_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_a_388_);
lean_dec_ref_known(v___x_386_, 1);
v___x_389_ = lean_unbox_uint32(v_a_388_);
lean_dec(v_a_388_);
return v___x_389_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_run___boxed(lean_object* v_00_u03b1_390_, lean_object* v_self_391_, lean_object* v_a_392_){
_start:
{
uint32_t v_res_393_; lean_object* v_r_394_; 
v_res_393_ = l_Lake_MainM_run(v_00_u03b1_390_, v_self_391_);
v_r_394_ = lean_box_uint32(v_res_393_);
return v_r_394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_exit___redArg(uint32_t v_rc_395_){
_start:
{
uint8_t v_tag_397_; lean_object* v___x_398_; 
v_tag_397_ = 1;
v___x_398_ = lean_box_uint32(v_rc_395_);
struct lean_results_1 _res = {v___x_398_, v_tag_397_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_exit___redArg___boxed(lean_object* v_rc_399_, lean_object* v_a_400_){
_start:
{
uint32_t v_rc_boxed_401_; lean_object* v_res_402_; 
v_rc_boxed_401_ = lean_unbox_uint32(v_rc_399_);
lean_dec(v_rc_399_);
{
struct lean_results_1 _res = l_Lake_MainM_exit___redArg(v_rc_boxed_401_);
v_res_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_402_, 0, _res.v0);
}
return v_res_402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_exit(lean_object* v_00_u03b1_403_, uint32_t v_rc_404_){
_start:
{
uint8_t v_tag_406_; lean_object* v___x_407_; 
v_tag_406_ = 1;
v___x_407_ = lean_box_uint32(v_rc_404_);
struct lean_results_1 _res = {v___x_407_, v_tag_406_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_exit___boxed(lean_object* v_00_u03b1_408_, lean_object* v_rc_409_, lean_object* v_a_410_){
_start:
{
uint32_t v_rc_boxed_411_; lean_object* v_res_412_; 
v_rc_boxed_411_ = lean_unbox_uint32(v_rc_409_);
lean_dec(v_rc_409_);
{
struct lean_results_1 _res = l_Lake_MainM_exit(v_00_u03b1_408_, v_rc_boxed_411_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
return v_res_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchExit___redArg(lean_object* v_f_415_, lean_object* v_self_416_){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = lean_apply_1(v_self_416_, lean_box(0));
if (lean_ptr_tag(v___x_418_) == 0)
{
lean_dec_ref(v_f_415_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_418_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_418_);
lean_dec_ref(v___x_418_);
return _res;
}
else
{
lean_object* v_a_419_; lean_object* v___x_420_; 
v_a_419_ = lean_ctor_get(v___x_418_, 0);
lean_inc(v_a_419_);
lean_dec_ref_known(v___x_418_, 1);
v___x_420_ = lean_apply_2(v_f_415_, v_a_419_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_420_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_420_);
lean_dec_ref(v___x_420_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchExit___redArg___boxed(lean_object* v_f_421_, lean_object* v_self_422_, lean_object* v_a_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Lake_MainM_tryCatchExit___redArg(v_f_421_, v_self_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
return v_res_424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchExit(lean_object* v_00_u03b1_425_, lean_object* v_f_426_, lean_object* v_self_427_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = lean_apply_1(v_self_427_, lean_box(0));
if (lean_ptr_tag(v___x_429_) == 0)
{
lean_dec_ref(v_f_426_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_429_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_429_);
lean_dec_ref(v___x_429_);
return _res;
}
else
{
lean_object* v_a_430_; lean_object* v___x_431_; 
v_a_430_ = lean_ctor_get(v___x_429_, 0);
lean_inc(v_a_430_);
lean_dec_ref_known(v___x_429_, 1);
v___x_431_ = lean_apply_2(v_f_426_, v_a_430_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_431_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_431_);
lean_dec_ref(v___x_431_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchExit___boxed(lean_object* v_00_u03b1_432_, lean_object* v_f_433_, lean_object* v_self_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l_Lake_MainM_tryCatchExit(v_00_u03b1_432_, v_f_433_, v_self_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
return v_res_436_;
}
}
static lean_object* _init_l_Lake_MainM_tryCatchError___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_437_; lean_object* v___x_438_; 
v___x_437_ = 0;
v___x_438_ = lean_box_uint32(v___x_437_);
return v___x_438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchError___redArg(lean_object* v_f_439_, lean_object* v_self_440_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = lean_apply_1(v_self_440_, lean_box(0));
if (lean_ptr_tag(v___x_442_) == 0)
{
lean_dec_ref(v_f_439_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_442_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_442_);
lean_dec_ref(v___x_442_);
return _res;
}
else
{
lean_object* v_a_443_; uint32_t v___x_444_; uint32_t v___x_445_; uint8_t v___x_446_; 
v_a_443_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_a_443_);
lean_dec_ref_known(v___x_442_, 1);
v___x_444_ = 0;
v___x_445_ = lean_unbox_uint32(v_a_443_);
v___x_446_ = lean_uint32_dec_eq(v___x_445_, v___x_444_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; 
v___x_447_ = lean_apply_2(v_f_439_, v_a_443_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_447_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_447_);
lean_dec_ref(v___x_447_);
return _res;
}
else
{
uint8_t v_tag_448_; lean_object* v___x_449_; 
lean_dec(v_a_443_);
lean_dec_ref(v_f_439_);
v_tag_448_ = 1;
v___x_449_ = l_Lake_MainM_tryCatchError___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_449_, v_tag_448_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchError___redArg___boxed(lean_object* v_f_450_, lean_object* v_self_451_, lean_object* v_a_452_){
_start:
{
lean_object* v_res_453_; 
{
struct lean_results_1 _res = l_Lake_MainM_tryCatchError___redArg(v_f_450_, v_self_451_);
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
return v_res_453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_tryCatchError(lean_object* v_00_u03b1_454_, lean_object* v_f_455_, lean_object* v_self_456_){
_start:
{
lean_object* v___x_458_; 
v___x_458_ = lean_apply_1(v_self_456_, lean_box(0));
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_dec_ref(v_f_455_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_458_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_458_);
lean_dec_ref(v___x_458_);
return _res;
}
else
{
lean_object* v_a_459_; uint32_t v___x_460_; uint32_t v___x_461_; uint8_t v___x_462_; 
v_a_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc(v_a_459_);
lean_dec_ref_known(v___x_458_, 1);
v___x_460_ = 0;
v___x_461_ = lean_unbox_uint32(v_a_459_);
v___x_462_ = lean_uint32_dec_eq(v___x_461_, v___x_460_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; 
v___x_463_ = lean_apply_2(v_f_455_, v_a_459_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_463_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_463_);
lean_dec_ref(v___x_463_);
return _res;
}
else
{
uint8_t v_tag_464_; lean_object* v___x_465_; 
lean_dec(v_a_459_);
lean_dec_ref(v_f_455_);
v_tag_464_ = 1;
v___x_465_ = l_Lake_MainM_tryCatchError___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_465_, v_tag_464_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_tryCatchError___boxed(lean_object* v_00_u03b1_466_, lean_object* v_f_467_, lean_object* v_self_468_, lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
{
struct lean_results_1 _res = l_Lake_MainM_tryCatchError(v_00_u03b1_466_, v_f_467_, v_self_468_);
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
return v_res_470_;
}
}
static lean_object* _init_l_Lake_MainM_failure___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_471_; lean_object* v___x_472_; 
v___x_471_ = 1;
v___x_472_ = lean_box_uint32(v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_failure___redArg(){
_start:
{
uint8_t v_tag_474_; lean_object* v___x_475_; 
v_tag_474_ = 1;
v___x_475_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_475_, v_tag_474_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_failure___redArg___boxed(lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l_Lake_MainM_failure___redArg();
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_failure(lean_object* v_00_u03b1_478_){
_start:
{
uint8_t v_tag_480_; lean_object* v___x_481_; 
v_tag_480_ = 1;
v___x_481_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_481_, v_tag_480_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_failure___boxed(lean_object* v_00_u03b1_482_, lean_object* v_a_483_){
_start:
{
lean_object* v_res_484_; 
{
struct lean_results_1 _res = l_Lake_MainM_failure(v_00_u03b1_482_);
v_res_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_484_, 0, _res.v0);
}
return v_res_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_orElse___redArg(lean_object* v_self_485_, lean_object* v_other_486_){
_start:
{
lean_object* v___x_488_; 
v___x_488_ = lean_apply_1(v_self_485_, lean_box(0));
if (lean_ptr_tag(v___x_488_) == 0)
{
lean_dec_ref(v_other_486_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_488_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_488_);
lean_dec_ref(v___x_488_);
return _res;
}
else
{
lean_object* v_a_489_; uint32_t v___x_490_; uint32_t v___x_491_; uint8_t v___x_492_; 
v_a_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_488_, 1);
v___x_490_ = 0;
v___x_491_ = lean_unbox_uint32(v_a_489_);
lean_dec(v_a_489_);
v___x_492_ = lean_uint32_dec_eq(v___x_491_, v___x_490_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = lean_box(0);
v___x_494_ = lean_apply_2(v_other_486_, v___x_493_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_494_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_494_);
lean_dec_ref(v___x_494_);
return _res;
}
else
{
uint8_t v_tag_495_; lean_object* v___x_496_; 
lean_dec_ref(v_other_486_);
v_tag_495_ = 1;
v___x_496_ = l_Lake_MainM_tryCatchError___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_496_, v_tag_495_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_orElse___redArg___boxed(lean_object* v_self_497_, lean_object* v_other_498_, lean_object* v_a_499_){
_start:
{
lean_object* v_res_500_; 
{
struct lean_results_1 _res = l_Lake_MainM_orElse___redArg(v_self_497_, v_other_498_);
v_res_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_500_, 0, _res.v0);
}
return v_res_500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_orElse(lean_object* v_00_u03b1_501_, lean_object* v_self_502_, lean_object* v_other_503_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = lean_apply_1(v_self_502_, lean_box(0));
if (lean_ptr_tag(v___x_505_) == 0)
{
lean_dec_ref(v_other_503_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_505_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_505_);
lean_dec_ref(v___x_505_);
return _res;
}
else
{
lean_object* v_a_506_; uint32_t v___x_507_; uint32_t v___x_508_; uint8_t v___x_509_; 
v_a_506_ = lean_ctor_get(v___x_505_, 0);
lean_inc(v_a_506_);
lean_dec_ref_known(v___x_505_, 1);
v___x_507_ = 0;
v___x_508_ = lean_unbox_uint32(v_a_506_);
lean_dec(v_a_506_);
v___x_509_ = lean_uint32_dec_eq(v___x_508_, v___x_507_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_510_ = lean_box(0);
v___x_511_ = lean_apply_2(v_other_503_, v___x_510_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_511_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_511_);
lean_dec_ref(v___x_511_);
return _res;
}
else
{
uint8_t v_tag_512_; lean_object* v___x_513_; 
lean_dec_ref(v_other_503_);
v_tag_512_ = 1;
v___x_513_ = l_Lake_MainM_tryCatchError___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_513_, v_tag_512_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_orElse___boxed(lean_object* v_00_u03b1_514_, lean_object* v_self_515_, lean_object* v_other_516_, lean_object* v_a_517_){
_start:
{
lean_object* v_res_518_; 
{
struct lean_results_1 _res = l_Lake_MainM_orElse(v_00_u03b1_514_, v_self_515_, v_other_516_);
v_res_518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_518_, 0, _res.v0);
}
return v_res_518_;
}
}
static lean_object* _init_l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative(void){
_start:
{
lean_object* v___x_521_; lean_object* v_toApplicative_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_521_ = ((lean_object*)(l_Lake_instMonadMainM));
v_toApplicative_522_ = lean_ctor_get(v___x_521_, 0);
v___x_523_ = ((lean_object*)(l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__0));
v___x_524_ = ((lean_object*)(l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative___closed__1));
lean_inc_ref(v_toApplicative_522_);
v___x_525_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_525_, 0, v_toApplicative_522_);
lean_ctor_set(v___x_525_, 1, v___x_523_);
lean_ctor_set(v___x_525_, 2, v___x_524_);
return v___x_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_instMonadLog___lam__0(lean_object* v___x_526_, uint8_t v___x_527_, uint8_t v___x_528_, lean_object* v_e_529_){
_start:
{
lean_object* v___x_531_; uint8_t v_tag_532_; 
v___x_531_ = l_Lake_OutStream_logEntry(v___x_526_, v_e_529_, v___x_527_, v___x_528_);
v_tag_532_ = 0;
struct lean_results_1 _res = {v___x_531_, v_tag_532_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_instMonadLog___lam__0___boxed(lean_object* v___x_533_, lean_object* v___x_534_, lean_object* v___x_535_, lean_object* v_e_536_, lean_object* v___y_537_){
_start:
{
uint8_t v___x_38__boxed_538_; uint8_t v___x_39__boxed_539_; lean_object* v_res_540_; 
v___x_38__boxed_538_ = lean_unbox(v___x_534_);
v___x_39__boxed_539_ = lean_unbox(v___x_535_);
{
struct lean_results_1 _res = l_Lake_MainM_instMonadLog___lam__0(v___x_533_, v___x_38__boxed_538_, v___x_39__boxed_539_, v_e_536_);
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
lean_dec_ref(v_e_536_);
lean_dec(v___x_533_);
return v_res_540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_error___redArg(lean_object* v_msg_548_, uint32_t v_rc_549_){
_start:
{
uint8_t v___x_551_; uint8_t v___x_552_; lean_object* v___x_553_; uint8_t v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v_tag_557_; lean_object* v___x_558_; 
v___x_551_ = 1;
v___x_552_ = 0;
v___x_553_ = lean_box(1);
v___x_554_ = 3;
v___x_555_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_555_, 0, v_msg_548_);
lean_ctor_set_uint8(v___x_555_, sizeof(void*)*1, v___x_554_);
v___x_556_ = l_Lake_OutStream_logEntry(v___x_553_, v___x_555_, v___x_551_, v___x_552_);
lean_dec_ref_known(v___x_555_, 1);
v_tag_557_ = 1;
v___x_558_ = lean_box_uint32(v_rc_549_);
struct lean_results_1 _res = {v___x_558_, v_tag_557_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_error___redArg___boxed(lean_object* v_msg_559_, lean_object* v_rc_560_, lean_object* v_a_561_){
_start:
{
uint32_t v_rc_boxed_562_; lean_object* v_res_563_; 
v_rc_boxed_562_ = lean_unbox_uint32(v_rc_560_);
lean_dec(v_rc_560_);
{
struct lean_results_1 _res = l_Lake_MainM_error___redArg(v_msg_559_, v_rc_boxed_562_);
v_res_563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_563_, 0, _res.v0);
}
return v_res_563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_error(lean_object* v_00_u03b1_564_, lean_object* v_msg_565_, uint32_t v_rc_566_){
_start:
{
uint8_t v___x_568_; uint8_t v___x_569_; lean_object* v___x_570_; uint8_t v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v_tag_574_; lean_object* v___x_575_; 
v___x_568_ = 1;
v___x_569_ = 0;
v___x_570_ = lean_box(1);
v___x_571_ = 3;
v___x_572_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_572_, 0, v_msg_565_);
lean_ctor_set_uint8(v___x_572_, sizeof(void*)*1, v___x_571_);
v___x_573_ = l_Lake_OutStream_logEntry(v___x_570_, v___x_572_, v___x_568_, v___x_569_);
lean_dec_ref_known(v___x_572_, 1);
v_tag_574_ = 1;
v___x_575_ = lean_box_uint32(v_rc_566_);
struct lean_results_1 _res = {v___x_575_, v_tag_574_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_error___boxed(lean_object* v_00_u03b1_576_, lean_object* v_msg_577_, lean_object* v_rc_578_, lean_object* v_a_579_){
_start:
{
uint32_t v_rc_boxed_580_; lean_object* v_res_581_; 
v_rc_boxed_580_ = lean_unbox_uint32(v_rc_578_);
lean_dec(v_rc_578_);
{
struct lean_results_1 _res = l_Lake_MainM_error(v_00_u03b1_576_, v_msg_577_, v_rc_boxed_580_);
v_res_581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_581_, 0, _res.v0);
}
return v_res_581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_instMonadError___lam__0(lean_object* v_00_u03b1_582_, lean_object* v_msg_583_){
_start:
{
uint8_t v___x_585_; uint8_t v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; uint8_t v_tag_591_; lean_object* v___x_592_; 
v___x_585_ = 1;
v___x_586_ = 0;
v___x_587_ = lean_box(1);
v___x_588_ = 3;
v___x_589_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_589_, 0, v_msg_583_);
lean_ctor_set_uint8(v___x_589_, sizeof(void*)*1, v___x_588_);
v___x_590_ = l_Lake_OutStream_logEntry(v___x_587_, v___x_589_, v___x_585_, v___x_586_);
lean_dec_ref_known(v___x_589_, 1);
v_tag_591_ = 1;
v___x_592_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_592_, v_tag_591_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_instMonadError___lam__0___boxed(lean_object* v_00_u03b1_593_, lean_object* v_msg_594_, lean_object* v___y_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l_Lake_MainM_instMonadError___lam__0(v_00_u03b1_593_, v_msg_594_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_instMonadLiftIO___lam__0(lean_object* v_00_u03b1_599_, lean_object* v___y_600_){
_start:
{
lean_object* v___x_602_; 
v___x_602_ = lean_apply_1(v___y_600_, lean_box(0));
if (lean_ptr_tag(v___x_602_) == 0)
{
lean_object* v_a_603_; uint8_t v_tag_604_; 
v_a_603_ = lean_ctor_get(v___x_602_, 0);
lean_inc(v_a_603_);
lean_dec_ref_known(v___x_602_, 1);
v_tag_604_ = 0;
struct lean_results_1 _res = {v_a_603_, v_tag_604_};
return _res;
}
else
{
lean_object* v_a_605_; lean_object* v___x_606_; uint8_t v___x_607_; uint8_t v___x_608_; lean_object* v___x_609_; uint8_t v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; uint8_t v_tag_613_; lean_object* v___x_614_; 
v_a_605_ = lean_ctor_get(v___x_602_, 0);
lean_inc(v_a_605_);
lean_dec_ref_known(v___x_602_, 1);
v___x_606_ = lean_io_error_to_string(v_a_605_);
v___x_607_ = 1;
v___x_608_ = 0;
v___x_609_ = lean_box(1);
v___x_610_ = 3;
v___x_611_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_611_, 0, v___x_606_);
lean_ctor_set_uint8(v___x_611_, sizeof(void*)*1, v___x_610_);
v___x_612_ = l_Lake_OutStream_logEntry(v___x_609_, v___x_611_, v___x_607_, v___x_608_);
lean_dec_ref_known(v___x_611_, 1);
v_tag_613_ = 1;
v___x_614_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_614_, v_tag_613_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_instMonadLiftIO___lam__0___boxed(lean_object* v_00_u03b1_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_res_618_; 
{
struct lean_results_1 _res = l_Lake_MainM_instMonadLiftIO___lam__0(v_00_u03b1_615_, v___y_616_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___redArg___lam__0(lean_object* v_val_621_, uint8_t v___y_622_, uint8_t v_val_623_, lean_object* v_x_624_, lean_object* v___y_625_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Lake_logToStream(v___y_625_, v_val_621_, v___y_622_, v_val_623_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___redArg___lam__0___boxed(lean_object* v_val_628_, lean_object* v___y_629_, lean_object* v_val_630_, lean_object* v_x_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
uint8_t v___y_358__boxed_634_; uint8_t v_val_359__boxed_635_; lean_object* v_res_636_; 
v___y_358__boxed_634_ = lean_unbox(v___y_629_);
v_val_359__boxed_635_ = lean_unbox(v_val_630_);
v_res_636_ = l_Lake_MainM_runLogIO___redArg___lam__0(v_val_628_, v___y_358__boxed_634_, v_val_359__boxed_635_, v_x_631_, v___y_632_);
lean_dec_ref(v___y_632_);
return v_res_636_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLogIO___redArg(lean_object* v_x_639_, lean_object* v_cfg_640_){
_start:
{
uint8_t v___y_646_; lean_object* v___y_647_; lean_object* v___x_650_; uint8_t v___y_652_; lean_object* v___y_653_; lean_object* v___y_654_; uint8_t v___y_655_; lean_object* v___y_672_; lean_object* v___y_673_; uint8_t v___y_674_; lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_650_ = l_instMonadBaseIO;
v___x_676_ = ((lean_object*)(l_Lake_MainM_runLogIO___redArg___closed__0));
v___x_677_ = lean_apply_2(v_x_639_, v___x_676_, lean_box(0));
if (lean_ptr_tag(v___x_677_) == 0)
{
lean_object* v_a_678_; lean_object* v_a_679_; uint8_t v_failLv_680_; uint8_t v_outLv_681_; lean_object* v___x_682_; uint8_t v___x_683_; uint8_t v___x_684_; 
v_a_678_ = lean_ctor_get(v___x_677_, 0);
lean_inc(v_a_678_);
v_a_679_ = lean_ctor_get(v___x_677_, 1);
lean_inc(v_a_679_);
lean_dec_ref_known(v___x_677_, 2);
v_failLv_680_ = lean_ctor_get_uint8(v_cfg_640_, sizeof(void*)*1);
v_outLv_681_ = lean_ctor_get_uint8(v_cfg_640_, sizeof(void*)*1 + 1);
v___x_682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_682_, 0, v_a_678_);
v___x_683_ = l_Lake_Log_maxLv(v_a_679_);
v___x_684_ = l_Lake_instOrdLogLevel_ord(v_failLv_680_, v___x_683_);
if (v___x_684_ == 2)
{
uint8_t v___x_685_; 
v___x_685_ = 0;
v___y_652_ = v___x_685_;
v___y_653_ = v___x_682_;
v___y_654_ = v_a_679_;
v___y_655_ = v_outLv_681_;
goto v___jp_651_;
}
else
{
uint8_t v___x_686_; 
v___x_686_ = 1;
v___y_672_ = v_a_679_;
v___y_673_ = v___x_682_;
v___y_674_ = v___x_686_;
goto v___jp_671_;
}
}
else
{
lean_object* v_a_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v_a_687_ = lean_ctor_get(v___x_677_, 1);
lean_inc(v_a_687_);
lean_dec_ref_known(v___x_677_, 2);
v___x_688_ = lean_box(0);
v___x_689_ = 1;
v___y_672_ = v_a_687_;
v___y_673_ = v___x_688_;
v___y_674_ = v___x_689_;
goto v___jp_671_;
}
v___jp_642_:
{
uint8_t v_tag_643_; lean_object* v___x_644_; 
v_tag_643_ = 1;
v___x_644_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_644_, v_tag_643_};
return _res;
}
v___jp_645_:
{
if (v___y_646_ == 0)
{
if (!lean_is_scalar(v___y_647_))
{
lean_object* v_val_648_; uint8_t v_tag_649_; 
v_val_648_ = lean_ctor_get(v___y_647_, 0);
lean_inc(v_val_648_);
lean_dec_ref_known(v___y_647_, 1);
v_tag_649_ = 0;
struct lean_results_1 _res = {v_val_648_, v_tag_649_};
return _res;
}
else
{
goto v___jp_642_;
}
}
else
{
lean_dec(v___y_647_);
goto v___jp_642_;
}
}
v___jp_651_:
{
uint8_t v_ansiMode_656_; lean_object* v_out_657_; lean_object* v___x_658_; uint8_t v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v_ansiMode_656_ = lean_ctor_get_uint8(v_cfg_640_, sizeof(void*)*1 + 2);
v_out_657_ = lean_ctor_get(v_cfg_640_, 0);
v___x_658_ = l_Lake_OutStream_get(v_out_657_);
lean_inc_ref(v___x_658_);
v___x_659_ = l_Lake_AnsiMode_isEnabled(v___x_658_, v_ansiMode_656_);
v___x_660_ = lean_unsigned_to_nat(0u);
v___x_661_ = lean_array_get_size(v___y_654_);
v___x_662_ = lean_nat_dec_lt(v___x_660_, v___x_661_);
if (v___x_662_ == 0)
{
lean_dec_ref(v___x_658_);
lean_dec_ref(v___y_654_);
v___y_646_ = v___y_652_;
v___y_647_ = v___y_653_;
goto v___jp_645_;
}
else
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___f_665_; lean_object* v___x_666_; size_t v___x_667_; size_t v___x_668_; lean_object* v___x_105__overap_669_; lean_object* v___x_670_; 
v___x_663_ = lean_box(v___y_655_);
v___x_664_ = lean_box(v___x_659_);
v___f_665_ = lean_alloc_closure((void*)(l_Lake_MainM_runLogIO___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_665_, 0, v___x_658_);
lean_closure_set(v___f_665_, 1, v___x_663_);
lean_closure_set(v___f_665_, 2, v___x_664_);
v___x_666_ = lean_box(0);
v___x_667_ = ((size_t)0ULL);
v___x_668_ = lean_usize_of_nat(v___x_661_);
v___x_105__overap_669_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_650_, v___f_665_, v___y_654_, v___x_667_, v___x_668_, v___x_666_);
v___x_670_ = lean_apply_1(v___x_105__overap_669_, lean_box(0));
v___y_646_ = v___y_652_;
v___y_647_ = v___y_653_;
goto v___jp_645_;
}
}
v___jp_671_:
{
uint8_t v___x_675_; 
v___x_675_ = 0;
v___y_652_ = v___y_674_;
v___y_653_ = v___y_673_;
v___y_654_ = v___y_672_;
v___y_655_ = v___x_675_;
goto v___jp_651_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___redArg___boxed(lean_object* v_x_690_, lean_object* v_cfg_691_, lean_object* v_a_692_){
_start:
{
lean_object* v_res_693_; 
{
struct lean_results_1 _res = l_Lake_MainM_runLogIO___redArg(v_x_690_, v_cfg_691_);
v_res_693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_693_, 0, _res.v0);
}
lean_dec_ref(v_cfg_691_);
return v_res_693_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLogIO(lean_object* v_00_u03b1_694_, lean_object* v_x_695_, lean_object* v_cfg_696_){
_start:
{
uint8_t v___y_702_; lean_object* v___y_703_; lean_object* v___x_706_; uint8_t v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; uint8_t v___y_711_; lean_object* v___y_728_; lean_object* v___y_729_; uint8_t v___y_730_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_706_ = l_instMonadBaseIO;
v___x_732_ = ((lean_object*)(l_Lake_MainM_runLogIO___redArg___closed__0));
v___x_733_ = lean_apply_2(v_x_695_, v___x_732_, lean_box(0));
if (lean_ptr_tag(v___x_733_) == 0)
{
lean_object* v_a_734_; lean_object* v_a_735_; uint8_t v_failLv_736_; uint8_t v_outLv_737_; lean_object* v___x_738_; uint8_t v___x_739_; uint8_t v___x_740_; 
v_a_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_a_734_);
v_a_735_ = lean_ctor_get(v___x_733_, 1);
lean_inc(v_a_735_);
lean_dec_ref_known(v___x_733_, 2);
v_failLv_736_ = lean_ctor_get_uint8(v_cfg_696_, sizeof(void*)*1);
v_outLv_737_ = lean_ctor_get_uint8(v_cfg_696_, sizeof(void*)*1 + 1);
v___x_738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_738_, 0, v_a_734_);
v___x_739_ = l_Lake_Log_maxLv(v_a_735_);
v___x_740_ = l_Lake_instOrdLogLevel_ord(v_failLv_736_, v___x_739_);
if (v___x_740_ == 2)
{
uint8_t v___x_741_; 
v___x_741_ = 0;
v___y_708_ = v___x_741_;
v___y_709_ = v___x_738_;
v___y_710_ = v_a_735_;
v___y_711_ = v_outLv_737_;
goto v___jp_707_;
}
else
{
uint8_t v___x_742_; 
v___x_742_ = 1;
v___y_728_ = v_a_735_;
v___y_729_ = v___x_738_;
v___y_730_ = v___x_742_;
goto v___jp_727_;
}
}
else
{
lean_object* v_a_743_; lean_object* v___x_744_; uint8_t v___x_745_; 
v_a_743_ = lean_ctor_get(v___x_733_, 1);
lean_inc(v_a_743_);
lean_dec_ref_known(v___x_733_, 2);
v___x_744_ = lean_box(0);
v___x_745_ = 1;
v___y_728_ = v_a_743_;
v___y_729_ = v___x_744_;
v___y_730_ = v___x_745_;
goto v___jp_727_;
}
v___jp_698_:
{
uint8_t v_tag_699_; lean_object* v___x_700_; 
v_tag_699_ = 1;
v___x_700_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_700_, v_tag_699_};
return _res;
}
v___jp_701_:
{
if (v___y_702_ == 0)
{
if (!lean_is_scalar(v___y_703_))
{
lean_object* v_val_704_; uint8_t v_tag_705_; 
v_val_704_ = lean_ctor_get(v___y_703_, 0);
lean_inc(v_val_704_);
lean_dec_ref_known(v___y_703_, 1);
v_tag_705_ = 0;
struct lean_results_1 _res = {v_val_704_, v_tag_705_};
return _res;
}
else
{
goto v___jp_698_;
}
}
else
{
lean_dec(v___y_703_);
goto v___jp_698_;
}
}
v___jp_707_:
{
uint8_t v_ansiMode_712_; lean_object* v_out_713_; lean_object* v___x_714_; uint8_t v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v_ansiMode_712_ = lean_ctor_get_uint8(v_cfg_696_, sizeof(void*)*1 + 2);
v_out_713_ = lean_ctor_get(v_cfg_696_, 0);
v___x_714_ = l_Lake_OutStream_get(v_out_713_);
lean_inc_ref(v___x_714_);
v___x_715_ = l_Lake_AnsiMode_isEnabled(v___x_714_, v_ansiMode_712_);
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = lean_array_get_size(v___y_710_);
v___x_718_ = lean_nat_dec_lt(v___x_716_, v___x_717_);
if (v___x_718_ == 0)
{
lean_dec_ref(v___x_714_);
lean_dec_ref(v___y_710_);
v___y_702_ = v___y_708_;
v___y_703_ = v___y_709_;
goto v___jp_701_;
}
else
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___f_721_; lean_object* v___x_722_; size_t v___x_723_; size_t v___x_724_; lean_object* v___x_283__overap_725_; lean_object* v___x_726_; 
v___x_719_ = lean_box(v___y_711_);
v___x_720_ = lean_box(v___x_715_);
v___f_721_ = lean_alloc_closure((void*)(l_Lake_MainM_runLogIO___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_721_, 0, v___x_714_);
lean_closure_set(v___f_721_, 1, v___x_719_);
lean_closure_set(v___f_721_, 2, v___x_720_);
v___x_722_ = lean_box(0);
v___x_723_ = ((size_t)0ULL);
v___x_724_ = lean_usize_of_nat(v___x_717_);
v___x_283__overap_725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_706_, v___f_721_, v___y_710_, v___x_723_, v___x_724_, v___x_722_);
v___x_726_ = lean_apply_1(v___x_283__overap_725_, lean_box(0));
v___y_702_ = v___y_708_;
v___y_703_ = v___y_709_;
goto v___jp_701_;
}
}
v___jp_727_:
{
uint8_t v___x_731_; 
v___x_731_ = 0;
v___y_708_ = v___y_730_;
v___y_709_ = v___y_729_;
v___y_710_ = v___y_728_;
v___y_711_ = v___x_731_;
goto v___jp_707_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLogIO___boxed(lean_object* v_00_u03b1_746_, lean_object* v_x_747_, lean_object* v_cfg_748_, lean_object* v_a_749_){
_start:
{
lean_object* v_res_750_; 
{
struct lean_results_1 _res = l_Lake_MainM_runLogIO(v_00_u03b1_746_, v_x_747_, v_cfg_748_);
v_res_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_750_, 0, _res.v0);
}
lean_dec_ref(v_cfg_748_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_MainM_liftLogIO_spec__0(lean_object* v_val_751_, uint8_t v___y_752_, uint8_t v_val_753_, lean_object* v_as_754_, size_t v_i_755_, size_t v_stop_756_, lean_object* v_b_757_){
_start:
{
uint8_t v___x_759_; 
v___x_759_ = lean_usize_dec_eq(v_i_755_, v_stop_756_);
if (v___x_759_ == 0)
{
lean_object* v___x_760_; lean_object* v___x_761_; size_t v___x_762_; size_t v___x_763_; 
v___x_760_ = lean_array_uget_borrowed(v_as_754_, v_i_755_);
lean_inc_ref(v_val_751_);
v___x_761_ = l_Lake_logToStream(v___x_760_, v_val_751_, v___y_752_, v_val_753_);
v___x_762_ = ((size_t)1ULL);
v___x_763_ = lean_usize_add(v_i_755_, v___x_762_);
v_i_755_ = v___x_763_;
v_b_757_ = v___x_761_;
goto _start;
}
else
{
lean_dec_ref(v_val_751_);
return v_b_757_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_MainM_liftLogIO_spec__0___boxed(lean_object* v_val_765_, lean_object* v___y_766_, lean_object* v_val_767_, lean_object* v_as_768_, lean_object* v_i_769_, lean_object* v_stop_770_, lean_object* v_b_771_, lean_object* v___y_772_){
_start:
{
uint8_t v___y_228__boxed_773_; uint8_t v_val_229__boxed_774_; size_t v_i_boxed_775_; size_t v_stop_boxed_776_; lean_object* v_res_777_; 
v___y_228__boxed_773_ = lean_unbox(v___y_766_);
v_val_229__boxed_774_ = lean_unbox(v_val_767_);
v_i_boxed_775_ = lean_unbox_usize(v_i_769_);
lean_dec(v_i_769_);
v_stop_boxed_776_ = lean_unbox_usize(v_stop_770_);
lean_dec(v_stop_770_);
v_res_777_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_MainM_liftLogIO_spec__0(v_val_765_, v___y_228__boxed_773_, v_val_229__boxed_774_, v_as_768_, v_i_boxed_775_, v_stop_boxed_776_, v_b_771_);
lean_dec_ref(v_as_768_);
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLogIO___redArg(lean_object* v_x_778_){
_start:
{
lean_object* v___y_784_; uint8_t v___y_785_; uint8_t v___x_788_; uint8_t v___x_789_; uint8_t v___x_790_; lean_object* v___x_791_; lean_object* v___y_793_; lean_object* v___y_794_; uint8_t v___y_795_; uint8_t v___y_796_; lean_object* v___y_807_; lean_object* v___y_808_; uint8_t v___y_809_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_788_ = 3;
v___x_789_ = 1;
v___x_790_ = 0;
v___x_791_ = lean_box(1);
v___x_811_ = ((lean_object*)(l_Lake_MainM_runLogIO___redArg___closed__0));
v___x_812_ = lean_apply_2(v_x_778_, v___x_811_, lean_box(0));
if (lean_ptr_tag(v___x_812_) == 0)
{
lean_object* v_a_813_; lean_object* v_a_814_; lean_object* v___x_815_; uint8_t v___x_816_; uint8_t v___x_817_; 
v_a_813_ = lean_ctor_get(v___x_812_, 0);
lean_inc(v_a_813_);
v_a_814_ = lean_ctor_get(v___x_812_, 1);
lean_inc(v_a_814_);
lean_dec_ref_known(v___x_812_, 2);
v___x_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_815_, 0, v_a_813_);
v___x_816_ = l_Lake_Log_maxLv(v_a_814_);
v___x_817_ = l_Lake_instOrdLogLevel_ord(v___x_788_, v___x_816_);
if (v___x_817_ == 2)
{
uint8_t v___x_818_; 
v___x_818_ = 0;
v___y_793_ = v___x_815_;
v___y_794_ = v_a_814_;
v___y_795_ = v___x_818_;
v___y_796_ = v___x_789_;
goto v___jp_792_;
}
else
{
uint8_t v___x_819_; 
v___x_819_ = 1;
v___y_807_ = v___x_815_;
v___y_808_ = v_a_814_;
v___y_809_ = v___x_819_;
goto v___jp_806_;
}
}
else
{
lean_object* v_a_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v_a_820_ = lean_ctor_get(v___x_812_, 1);
lean_inc(v_a_820_);
lean_dec_ref_known(v___x_812_, 2);
v___x_821_ = lean_box(0);
v___x_822_ = 1;
v___y_807_ = v___x_821_;
v___y_808_ = v_a_820_;
v___y_809_ = v___x_822_;
goto v___jp_806_;
}
v___jp_780_:
{
uint8_t v_tag_781_; lean_object* v___x_782_; 
v_tag_781_ = 1;
v___x_782_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_782_, v_tag_781_};
return _res;
}
v___jp_783_:
{
if (v___y_785_ == 0)
{
if (!lean_is_scalar(v___y_784_))
{
lean_object* v_val_786_; uint8_t v_tag_787_; 
v_val_786_ = lean_ctor_get(v___y_784_, 0);
lean_inc(v_val_786_);
lean_dec_ref_known(v___y_784_, 1);
v_tag_787_ = 0;
struct lean_results_1 _res = {v_val_786_, v_tag_787_};
return _res;
}
else
{
goto v___jp_780_;
}
}
else
{
lean_dec(v___y_784_);
goto v___jp_780_;
}
}
v___jp_792_:
{
lean_object* v___x_797_; uint8_t v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; 
v___x_797_ = l_Lake_OutStream_get(v___x_791_);
lean_inc_ref(v___x_797_);
v___x_798_ = l_Lake_AnsiMode_isEnabled(v___x_797_, v___x_790_);
v___x_799_ = lean_unsigned_to_nat(0u);
v___x_800_ = lean_array_get_size(v___y_794_);
v___x_801_ = lean_nat_dec_lt(v___x_799_, v___x_800_);
if (v___x_801_ == 0)
{
lean_dec_ref(v___x_797_);
lean_dec_ref(v___y_794_);
v___y_784_ = v___y_793_;
v___y_785_ = v___y_795_;
goto v___jp_783_;
}
else
{
lean_object* v___x_802_; size_t v___x_803_; size_t v___x_804_; lean_object* v___x_805_; 
v___x_802_ = lean_box(0);
v___x_803_ = ((size_t)0ULL);
v___x_804_ = lean_usize_of_nat(v___x_800_);
v___x_805_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_MainM_liftLogIO_spec__0(v___x_797_, v___y_796_, v___x_798_, v___y_794_, v___x_803_, v___x_804_, v___x_802_);
lean_dec_ref(v___y_794_);
v___y_784_ = v___y_793_;
v___y_785_ = v___y_795_;
goto v___jp_783_;
}
}
v___jp_806_:
{
uint8_t v___x_810_; 
v___x_810_ = 0;
v___y_793_ = v___y_807_;
v___y_794_ = v___y_808_;
v___y_795_ = v___y_809_;
v___y_796_ = v___x_810_;
goto v___jp_792_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_liftLogIO___redArg___boxed(lean_object* v_x_823_, lean_object* v_a_824_){
_start:
{
lean_object* v_res_825_; 
{
struct lean_results_1 _res = l_Lake_MainM_liftLogIO___redArg(v_x_823_);
v_res_825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_825_, 0, _res.v0);
}
return v_res_825_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLogIO(lean_object* v_00_u03b1_826_, lean_object* v_x_827_){
_start:
{
return l_Lake_MainM_liftLogIO___redArg(v_x_827_);
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_liftLogIO___boxed(lean_object* v_00_u03b1_831_, lean_object* v_x_832_, lean_object* v_a_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l_Lake_MainM_liftLogIO(v_00_u03b1_831_, v_x_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
return v_res_834_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___redArg___lam__0(lean_object* v_val_837_, uint8_t v_outLv_838_, uint8_t v_val_839_, lean_object* v_e_840_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Lake_logToStream(v_e_840_, v_val_837_, v_outLv_838_, v_val_839_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___redArg___lam__0___boxed(lean_object* v_val_843_, lean_object* v_outLv_844_, lean_object* v_val_845_, lean_object* v_e_846_, lean_object* v___y_847_){
_start:
{
uint8_t v_outLv_boxed_848_; uint8_t v_val_163__boxed_849_; lean_object* v_res_850_; 
v_outLv_boxed_848_ = lean_unbox(v_outLv_844_);
v_val_163__boxed_849_ = lean_unbox(v_val_845_);
v_res_850_ = l_Lake_MainM_runLoggerIO___redArg___lam__0(v_val_843_, v_outLv_boxed_848_, v_val_163__boxed_849_, v_e_846_);
lean_dec_ref(v_e_846_);
return v_res_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLoggerIO___redArg(lean_object* v_x_851_, lean_object* v_cfg_852_){
_start:
{
uint8_t v_outLv_854_; uint8_t v_ansiMode_855_; lean_object* v_out_856_; lean_object* v___x_857_; uint8_t v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___f_861_; lean_object* v___x_862_; 
v_outLv_854_ = lean_ctor_get_uint8(v_cfg_852_, sizeof(void*)*1 + 1);
v_ansiMode_855_ = lean_ctor_get_uint8(v_cfg_852_, sizeof(void*)*1 + 2);
v_out_856_ = lean_ctor_get(v_cfg_852_, 0);
v___x_857_ = l_Lake_OutStream_get(v_out_856_);
lean_inc_ref(v___x_857_);
v___x_858_ = l_Lake_AnsiMode_isEnabled(v___x_857_, v_ansiMode_855_);
v___x_859_ = lean_box(v_outLv_854_);
v___x_860_ = lean_box(v___x_858_);
v___f_861_ = lean_alloc_closure((void*)(l_Lake_MainM_runLoggerIO___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_861_, 0, v___x_857_);
lean_closure_set(v___f_861_, 1, v___x_859_);
lean_closure_set(v___f_861_, 2, v___x_860_);
v___x_862_ = lean_apply_2(v_x_851_, v___f_861_, lean_box(0));
if (lean_ptr_tag(v___x_862_) == 0)
{
lean_object* v_a_863_; uint8_t v_tag_864_; 
v_a_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_a_863_);
lean_dec_ref_known(v___x_862_, 1);
v_tag_864_ = 0;
struct lean_results_1 _res = {v_a_863_, v_tag_864_};
return _res;
}
else
{
uint8_t v_tag_865_; lean_object* v___x_866_; 
lean_dec_ref_known(v___x_862_, 1);
v_tag_865_ = 1;
v___x_866_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_866_, v_tag_865_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___redArg___boxed(lean_object* v_x_867_, lean_object* v_cfg_868_, lean_object* v_a_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l_Lake_MainM_runLoggerIO___redArg(v_x_867_, v_cfg_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec_ref(v_cfg_868_);
return v_res_870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_runLoggerIO(lean_object* v_00_u03b1_871_, lean_object* v_x_872_, lean_object* v_cfg_873_){
_start:
{
uint8_t v_outLv_875_; uint8_t v_ansiMode_876_; lean_object* v_out_877_; lean_object* v___x_878_; uint8_t v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___f_882_; lean_object* v___x_883_; 
v_outLv_875_ = lean_ctor_get_uint8(v_cfg_873_, sizeof(void*)*1 + 1);
v_ansiMode_876_ = lean_ctor_get_uint8(v_cfg_873_, sizeof(void*)*1 + 2);
v_out_877_ = lean_ctor_get(v_cfg_873_, 0);
v___x_878_ = l_Lake_OutStream_get(v_out_877_);
lean_inc_ref(v___x_878_);
v___x_879_ = l_Lake_AnsiMode_isEnabled(v___x_878_, v_ansiMode_876_);
v___x_880_ = lean_box(v_outLv_875_);
v___x_881_ = lean_box(v___x_879_);
v___f_882_ = lean_alloc_closure((void*)(l_Lake_MainM_runLoggerIO___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_882_, 0, v___x_878_);
lean_closure_set(v___f_882_, 1, v___x_880_);
lean_closure_set(v___f_882_, 2, v___x_881_);
v___x_883_ = lean_apply_2(v_x_872_, v___f_882_, lean_box(0));
if (lean_ptr_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; uint8_t v_tag_885_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___x_883_, 1);
v_tag_885_ = 0;
struct lean_results_1 _res = {v_a_884_, v_tag_885_};
return _res;
}
else
{
uint8_t v_tag_886_; lean_object* v___x_887_; 
lean_dec_ref_known(v___x_883_, 1);
v_tag_886_ = 1;
v___x_887_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_887_, v_tag_886_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_runLoggerIO___boxed(lean_object* v_00_u03b1_888_, lean_object* v_x_889_, lean_object* v_cfg_890_, lean_object* v_a_891_){
_start:
{
lean_object* v_res_892_; 
{
struct lean_results_1 _res = l_Lake_MainM_runLoggerIO(v_00_u03b1_888_, v_x_889_, v_cfg_890_);
v_res_892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_892_, 0, _res.v0);
}
lean_dec_ref(v_cfg_890_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___redArg___lam__0(lean_object* v_val_893_, uint8_t v___x_894_, uint8_t v_val_895_, lean_object* v_e_896_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = l_Lake_logToStream(v_e_896_, v_val_893_, v___x_894_, v_val_895_);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___redArg___lam__0___boxed(lean_object* v_val_899_, lean_object* v___x_900_, lean_object* v_val_901_, lean_object* v_e_902_, lean_object* v___y_903_){
_start:
{
uint8_t v___x_38__boxed_904_; uint8_t v_val_39__boxed_905_; lean_object* v_res_906_; 
v___x_38__boxed_904_ = lean_unbox(v___x_900_);
v_val_39__boxed_905_ = lean_unbox(v_val_901_);
v_res_906_ = l_Lake_MainM_liftLoggerIO___redArg___lam__0(v_val_899_, v___x_38__boxed_904_, v_val_39__boxed_905_, v_e_902_);
lean_dec_ref(v_e_902_);
return v_res_906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLoggerIO___redArg(lean_object* v_x_907_){
_start:
{
uint8_t v___x_909_; uint8_t v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; uint8_t v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___f_916_; lean_object* v___x_917_; 
v___x_909_ = 1;
v___x_910_ = 0;
v___x_911_ = lean_box(1);
v___x_912_ = l_Lake_OutStream_get(v___x_911_);
lean_inc_ref(v___x_912_);
v___x_913_ = l_Lake_AnsiMode_isEnabled(v___x_912_, v___x_910_);
v___x_914_ = lean_box(v___x_909_);
v___x_915_ = lean_box(v___x_913_);
v___f_916_ = lean_alloc_closure((void*)(l_Lake_MainM_liftLoggerIO___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_916_, 0, v___x_912_);
lean_closure_set(v___f_916_, 1, v___x_914_);
lean_closure_set(v___f_916_, 2, v___x_915_);
v___x_917_ = lean_apply_2(v_x_907_, v___f_916_, lean_box(0));
if (lean_ptr_tag(v___x_917_) == 0)
{
lean_object* v_a_918_; uint8_t v_tag_919_; 
v_a_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_a_918_);
lean_dec_ref_known(v___x_917_, 1);
v_tag_919_ = 0;
struct lean_results_1 _res = {v_a_918_, v_tag_919_};
return _res;
}
else
{
uint8_t v_tag_920_; lean_object* v___x_921_; 
lean_dec_ref_known(v___x_917_, 1);
v_tag_920_ = 1;
v___x_921_ = l_Lake_MainM_failure___redArg___boxed__const__1;
struct lean_results_1 _res = {v___x_921_, v_tag_920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___redArg___boxed(lean_object* v_x_922_, lean_object* v_a_923_){
_start:
{
lean_object* v_res_924_; 
{
struct lean_results_1 _res = l_Lake_MainM_liftLoggerIO___redArg(v_x_922_);
v_res_924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_924_, 0, _res.v0);
}
return v_res_924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_MainM_liftLoggerIO(lean_object* v_00_u03b1_925_, lean_object* v_x_926_){
_start:
{
return l_Lake_MainM_liftLoggerIO___redArg(v_x_926_);
}
}
LEAN_EXPORT lean_object* l_Lake_MainM_liftLoggerIO___boxed(lean_object* v_00_u03b1_930_, lean_object* v_x_931_, lean_object* v_a_932_){
_start:
{
lean_object* v_res_933_; 
{
struct lean_results_1 _res = l_Lake_MainM_liftLoggerIO(v_00_u03b1_930_, v_x_931_);
v_res_933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_933_, 0, _res.v0);
}
return v_res_933_;
}
}
lean_object* runtime_initialize_Lake_Util_Log(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Exit(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_MainM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Exit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_MainM_tryCatchError___redArg___boxed__const__1 = _init_l_Lake_MainM_tryCatchError___redArg___boxed__const__1();
lean_mark_persistent(l_Lake_MainM_tryCatchError___redArg___boxed__const__1);
l_Lake_MainM_failure___redArg___boxed__const__1 = _init_l_Lake_MainM_failure___redArg___boxed__const__1();
lean_mark_persistent(l_Lake_MainM_failure___redArg___boxed__const__1);
l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative = _init_l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative();
lean_mark_persistent(l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_MainM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Util_Log(uint8_t builtin);
lean_object* initialize_Lake_Util_Exit(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_MainM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Exit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_MainM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_MainM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_MainM(builtin);
}
#ifdef __cplusplus
}
#endif
