// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.InlineCandidate
// Imports: public import Lean.Compiler.LCNF.Simp.SimpM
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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_instantiateParamsLevelParams(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_instantiateValueLevelParams(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_instantiateTypeLevelParams___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInline___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_isCasesOnParam_x3f___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_getArity___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_inBasePhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_isInstance___redArg(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
uint8_t l_Lean_Compiler_LCNF_Decl_inlineIfReduceAttr___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Decl_alwaysInlineAttr___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Decl_inlineAttr___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Decl_noinlineAttr___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isSmall___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getLocalDeclAt_x3f___redArg(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity___boxed(lean_object*);
static lean_once_cell_t l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__1 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__2 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__3 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__4 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___lam__0(lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__0_value;
static const lean_closure_object l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__0_value;
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__1_value;
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__2 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_override"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "inline"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__1_value;
static const lean_array_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "`inline` applied to non-local declaration '"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__3_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__4;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "' is invalid"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "`inline` applied to constructor '"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__7_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__8;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Compiler.LCNF.Simp.InlineCandidate"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__9_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Compiler.LCNF.Simp.inlineCandidate\?"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__10_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 121, .m_capacity = 121, .m_length = 120, .m_data = "assertion violation: ( __do_lift._@.Lean.Compiler.LCNF.Simp.InlineCandidate.450150219._hygCtx._hyg.340.0 ).isSome\n      "};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__11_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__12;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "`inline` applied to parameters is invalid"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__13_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__14;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(5, 122, 96, 221, 209, 205, 68, 156)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value_aux_1),((lean_object*)&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(186, 182, 14, 42, 67, 101, 187, 98)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Simp"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(65, 104, 221, 94, 203, 189, 176, 167)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "InlineCandidate"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(204, 189, 245, 204, 189, 57, 91, 44)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(205, 24, 147, 136, 109, 69, 105, 125)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(184, 141, 161, 237, 187, 152, 47, 223)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(146, 100, 105, 35, 144, 92, 153, 253)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 251, 144, 255, 136, 239, 26, 27)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(123, 121, 5, 69, 12, 122, 72, 166)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(202, 124, 205, 76, 48, 189, 94, 107)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(35, 5, 164, 203, 90, 240, 32, 95)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(110, 174, 208, 245, 188, 159, 42, 16)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(76, 214, 115, 185, 35, 209, 42, 75)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(141, 210, 134, 178, 101, 107, 79, 160)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(101, 132, 0, 16, 135, 249, 121, 4)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 86, 216, 181, 78, 83, 157, 191)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1449551352) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(40, 111, 212, 97, 188, 2, 254, 12)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__30_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(143, 181, 10, 223, 32, 170, 74, 213)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__30_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__30_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__31_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__31_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__31_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__32_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__30_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__31_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(119, 22, 140, 58, 145, 25, 234, 208)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__32_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__32_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__33_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__32_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(98, 140, 124, 200, 122, 12, 67, 204)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__33_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__33_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity(lean_object* v_x_1_){
_start:
{
lean_object* v_params_2_; lean_object* v___x_3_; 
v_params_2_ = lean_ctor_get(v_x_1_, 0);
v___x_3_ = lean_array_get_size(v_params_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity___boxed(lean_object* v_x_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = l_Lean_Compiler_LCNF_Simp_InlineCandidateInfo_arity(v_x_4_);
lean_dec_ref(v_x_4_);
return v_res_5_;
}
}
static lean_object* _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_6_;
}
}
static lean_object* _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__0, &l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__0_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__0);
v___x_8_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_8_, 0, v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__1, &l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__1_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__1);
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
lean_ctor_set(v___x_11_, 1, v___x_10_);
lean_ctor_set(v___x_11_, 2, v___x_10_);
lean_ctor_set(v___x_11_, 3, v___x_10_);
lean_ctor_set(v___x_11_, 4, v___x_9_);
lean_ctor_set(v___x_11_, 5, v___x_9_);
lean_ctor_set(v___x_11_, 6, v___x_9_);
lean_ctor_set(v___x_11_, 7, v___x_9_);
lean_ctor_set(v___x_11_, 8, v___x_9_);
lean_ctor_set(v___x_11_, 9, v___x_9_);
lean_ctor_set(v___x_11_, 10, v___x_9_);
return v___x_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg(lean_object* v_msg_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v_ref_18_; uint32_t v_idx_19_; lean_object* v_env_20_; lean_object* v___x_21_; lean_object* v___y_22_; uint8_t v___y_23_; 
v_ref_18_ = lean_ctor_get(v___y_15_, 2);
v_idx_19_ = 0;
v_env_20_ = lean_st_ref_get_field(v___y_16_, v_idx_19_);
v___x_21_ = lean_st_ref_get(v___y_14_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_13_);
v___y_22_ = _res.v0;
v___y_23_ = _res.v1;
}
if (v___y_23_ == 0)
{
lean_object* v_lctx_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_38_; 
v_lctx_24_ = lean_ctor_get(v___x_21_, 0);
v_isSharedCheck_38_ = !lean_is_exclusive(v___x_21_);
if (v_isSharedCheck_38_ == 0)
{
lean_object* v_unused_39_; 
v_unused_39_ = lean_ctor_get(v___x_21_, 1);
lean_dec(v_unused_39_);
v___x_26_ = v___x_21_;
v_isShared_27_ = v_isSharedCheck_38_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_lctx_24_);
lean_dec(v___x_21_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_38_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
uint8_t v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_34_; 
v___x_28_ = lean_unbox(v___y_22_);
lean_dec(v___y_22_);
v___x_29_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_24_, v___x_28_);
lean_dec_ref(v_lctx_24_);
v___x_30_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_15_);
v___x_31_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__2, &l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__2_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___closed__2);
v___x_32_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_32_, 0, v_env_20_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
lean_ctor_set(v___x_32_, 2, v___x_29_);
lean_ctor_set(v___x_32_, 3, v___x_30_);
if (v_isShared_27_ == 0)
{
lean_ctor_set_tag(v___x_26_, 4);
lean_ctor_set(v___x_26_, 1, v_msg_12_);
lean_ctor_set(v___x_26_, 0, v___x_32_);
v___x_34_ = v___x_26_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v___x_32_);
lean_ctor_set(v_reuseFailAlloc_37_, 1, v_msg_12_);
v___x_34_ = v_reuseFailAlloc_37_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
lean_object* v___x_35_; uint8_t v_tag_36_; 
lean_inc(v_ref_18_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_18_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
}
else
{
uint8_t v_tag_40_; 
lean_dec(v___x_21_);
lean_dec_ref(v_env_20_);
lean_dec_ref(v_msg_12_);
v_tag_40_ = 1;
struct lean_results_1 _res = {v___y_22_, v_tag_40_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg___boxed(lean_object* v_msg_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg(v_msg_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_43_);
lean_dec_ref(v___y_42_);
return v_res_47_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1(lean_object* v_00_u03b1_48_, lean_object* v_msg_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg(v_msg_49_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___boxed(lean_object* v_00_u03b1_60_, lean_object* v_msg_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1(v_00_u03b1_60_, v_msg_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
return v_res_70_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0(void){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_instMonadEIO___redArg();
return v___x_71_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2(lean_object* v_msg_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v_toApplicative_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_151_; 
v___x_85_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0);
v___x_86_ = l_StateRefT_x27_instMonad___redArg(v___x_85_);
v_toApplicative_87_ = lean_ctor_get(v___x_86_, 0);
v_isSharedCheck_151_ = !lean_is_exclusive(v___x_86_);
if (v_isSharedCheck_151_ == 0)
{
lean_object* v_unused_152_; 
v_unused_152_ = lean_ctor_get(v___x_86_, 1);
lean_dec(v_unused_152_);
v___x_89_ = v___x_86_;
v_isShared_90_ = v_isSharedCheck_151_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_toApplicative_87_);
lean_dec(v___x_86_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_151_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v_toFunctor_91_; lean_object* v_toSeq_92_; lean_object* v_toSeqLeft_93_; lean_object* v_toSeqRight_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_149_; 
v_toFunctor_91_ = lean_ctor_get(v_toApplicative_87_, 0);
v_toSeq_92_ = lean_ctor_get(v_toApplicative_87_, 2);
v_toSeqLeft_93_ = lean_ctor_get(v_toApplicative_87_, 3);
v_toSeqRight_94_ = lean_ctor_get(v_toApplicative_87_, 4);
v_isSharedCheck_149_ = !lean_is_exclusive(v_toApplicative_87_);
if (v_isSharedCheck_149_ == 0)
{
lean_object* v_unused_150_; 
v_unused_150_ = lean_ctor_get(v_toApplicative_87_, 1);
lean_dec(v_unused_150_);
v___x_96_ = v_toApplicative_87_;
v_isShared_97_ = v_isSharedCheck_149_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_toSeqRight_94_);
lean_inc(v_toSeqLeft_93_);
lean_inc(v_toSeq_92_);
lean_inc(v_toFunctor_91_);
lean_dec(v_toApplicative_87_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_149_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v___f_98_; lean_object* v___f_99_; lean_object* v___f_100_; lean_object* v___f_101_; lean_object* v___x_102_; lean_object* v___f_103_; lean_object* v___f_104_; lean_object* v___f_105_; lean_object* v___x_107_; 
v___f_98_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__1));
v___f_99_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__2));
lean_inc_ref(v_toFunctor_91_);
v___f_100_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_100_, 0, v_toFunctor_91_);
v___f_101_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_101_, 0, v_toFunctor_91_);
v___x_102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_102_, 0, v___f_100_);
lean_ctor_set(v___x_102_, 1, v___f_101_);
v___f_103_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_103_, 0, v_toSeqRight_94_);
v___f_104_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_104_, 0, v_toSeqLeft_93_);
v___f_105_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_105_, 0, v_toSeq_92_);
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 4, v___f_103_);
lean_ctor_set(v___x_96_, 3, v___f_104_);
lean_ctor_set(v___x_96_, 2, v___f_105_);
lean_ctor_set(v___x_96_, 1, v___f_98_);
lean_ctor_set(v___x_96_, 0, v___x_102_);
v___x_107_ = v___x_96_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_102_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v___f_98_);
lean_ctor_set(v_reuseFailAlloc_148_, 2, v___f_105_);
lean_ctor_set(v_reuseFailAlloc_148_, 3, v___f_104_);
lean_ctor_set(v_reuseFailAlloc_148_, 4, v___f_103_);
v___x_107_ = v_reuseFailAlloc_148_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
lean_object* v___x_109_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 1, v___f_99_);
lean_ctor_set(v___x_89_, 0, v___x_107_);
v___x_109_ = v___x_89_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_107_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v___f_99_);
v___x_109_ = v_reuseFailAlloc_147_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
lean_object* v___x_110_; lean_object* v_toApplicative_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_145_; 
v___x_110_ = l_StateRefT_x27_instMonad___redArg(v___x_109_);
v_toApplicative_111_ = lean_ctor_get(v___x_110_, 0);
v_isSharedCheck_145_ = !lean_is_exclusive(v___x_110_);
if (v_isSharedCheck_145_ == 0)
{
lean_object* v_unused_146_; 
v_unused_146_ = lean_ctor_get(v___x_110_, 1);
lean_dec(v_unused_146_);
v___x_113_ = v___x_110_;
v_isShared_114_ = v_isSharedCheck_145_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_toApplicative_111_);
lean_dec(v___x_110_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_145_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v_toFunctor_115_; lean_object* v_toSeq_116_; lean_object* v_toSeqLeft_117_; lean_object* v_toSeqRight_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_143_; 
v_toFunctor_115_ = lean_ctor_get(v_toApplicative_111_, 0);
v_toSeq_116_ = lean_ctor_get(v_toApplicative_111_, 2);
v_toSeqLeft_117_ = lean_ctor_get(v_toApplicative_111_, 3);
v_toSeqRight_118_ = lean_ctor_get(v_toApplicative_111_, 4);
v_isSharedCheck_143_ = !lean_is_exclusive(v_toApplicative_111_);
if (v_isSharedCheck_143_ == 0)
{
lean_object* v_unused_144_; 
v_unused_144_ = lean_ctor_get(v_toApplicative_111_, 1);
lean_dec(v_unused_144_);
v___x_120_ = v_toApplicative_111_;
v_isShared_121_ = v_isSharedCheck_143_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_toSeqRight_118_);
lean_inc(v_toSeqLeft_117_);
lean_inc(v_toSeq_116_);
lean_inc(v_toFunctor_115_);
lean_dec(v_toApplicative_111_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_143_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___f_122_; lean_object* v___f_123_; lean_object* v___f_124_; lean_object* v___f_125_; lean_object* v___x_126_; lean_object* v___f_127_; lean_object* v___f_128_; lean_object* v___f_129_; lean_object* v___x_131_; 
v___f_122_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__3));
v___f_123_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__4));
lean_inc_ref(v_toFunctor_115_);
v___f_124_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_124_, 0, v_toFunctor_115_);
v___f_125_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_125_, 0, v_toFunctor_115_);
v___x_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_126_, 0, v___f_124_);
lean_ctor_set(v___x_126_, 1, v___f_125_);
v___f_127_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_127_, 0, v_toSeqRight_118_);
v___f_128_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_128_, 0, v_toSeqLeft_117_);
v___f_129_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_129_, 0, v_toSeq_116_);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 4, v___f_127_);
lean_ctor_set(v___x_120_, 3, v___f_128_);
lean_ctor_set(v___x_120_, 2, v___f_129_);
lean_ctor_set(v___x_120_, 1, v___f_122_);
lean_ctor_set(v___x_120_, 0, v___x_126_);
v___x_131_ = v___x_120_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v___x_126_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v___f_122_);
lean_ctor_set(v_reuseFailAlloc_142_, 2, v___f_129_);
lean_ctor_set(v_reuseFailAlloc_142_, 3, v___f_128_);
lean_ctor_set(v_reuseFailAlloc_142_, 4, v___f_127_);
v___x_131_ = v_reuseFailAlloc_142_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_133_; 
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 1, v___f_123_);
lean_ctor_set(v___x_113_, 0, v___x_131_);
v___x_133_ = v___x_113_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v___x_131_);
lean_ctor_set(v_reuseFailAlloc_141_, 1, v___f_123_);
v___x_133_ = v_reuseFailAlloc_141_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___f_138_; lean_object* v___x_13140__overap_139_; lean_object* v___x_140_; 
v___x_134_ = l_ReaderT_instMonad___redArg(v___x_133_);
v___x_135_ = l_StateRefT_x27_instMonad___redArg(v___x_134_);
v___x_136_ = lean_box(0);
v___x_137_ = l_instInhabitedOfMonad___redArg(v___x_135_, v___x_136_);
v___f_138_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_138_, 0, v___x_137_);
v___x_13140__overap_139_ = lean_panic_fn_borrowed(v___f_138_, v_msg_76_);
lean_dec_ref(v___f_138_);
lean_inc(v___y_83_);
lean_inc_ref(v___y_82_);
lean_inc(v___y_81_);
lean_inc_ref(v___y_80_);
lean_inc_ref(v___y_79_);
lean_inc(v___y_78_);
lean_inc_ref(v___y_77_);
v___x_140_ = lean_apply_8(v___x_13140__overap_139_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_140_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_140_);
lean_dec_ref(v___x_140_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___boxed(lean_object* v_msg_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
lean_object* v_res_162_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2(v_msg_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_);
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
lean_dec_ref(v___y_156_);
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
return v_res_162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___lam__0(lean_object* v_val_163_, uint8_t v___x_164_, lean_object* v_code_165_, uint8_t v_mustInline_166_, uint8_t v_inlineDefs_167_, lean_object* v_____r_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
uint8_t v___x_177_; 
v___x_177_ = l_Lean_Compiler_LCNF_Decl_alwaysInlineAttr___redArg(v_val_163_);
if (v___x_177_ == 0)
{
uint8_t v___x_178_; 
v___x_178_ = l_Lean_Compiler_LCNF_Decl_inlineAttr___redArg(v_val_163_);
if (v___x_178_ == 0)
{
if (v___x_164_ == 0)
{
uint8_t v___x_179_; 
v___x_179_ = l_Lean_Compiler_LCNF_Decl_noinlineAttr___redArg(v_val_163_);
if (v___x_179_ == 0)
{
return l_Lean_Compiler_LCNF_Simp_isSmall___redArg(v_code_165_, v___y_172_);
}
else
{
uint8_t v_tag_182_; lean_object* v___x_183_; 
v_tag_182_ = 0;
v___x_183_ = lean_box(v_mustInline_166_);
struct lean_results_1 _res = {v___x_183_, v_tag_182_};
return _res;
}
}
else
{
uint8_t v_tag_184_; lean_object* v___x_185_; 
v_tag_184_ = 0;
v___x_185_ = lean_box(v_inlineDefs_167_);
struct lean_results_1 _res = {v___x_185_, v_tag_184_};
return _res;
}
}
else
{
uint8_t v_tag_186_; lean_object* v___x_187_; 
v_tag_186_ = 0;
v___x_187_ = lean_box(v_inlineDefs_167_);
struct lean_results_1 _res = {v___x_187_, v_tag_186_};
return _res;
}
}
else
{
uint8_t v_tag_188_; lean_object* v___x_189_; 
v_tag_188_ = 0;
v___x_189_ = lean_box(v_inlineDefs_167_);
struct lean_results_1 _res = {v___x_189_, v_tag_188_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___lam__0___boxed(lean_object* v_val_190_, lean_object* v___x_191_, lean_object* v_code_192_, lean_object* v_mustInline_193_, lean_object* v_inlineDefs_194_, lean_object* v_____r_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
uint8_t v___x_13784__boxed_204_; uint8_t v_mustInline_boxed_205_; uint8_t v_inlineDefs_boxed_206_; lean_object* v_res_207_; 
v___x_13784__boxed_204_ = lean_unbox(v___x_191_);
v_mustInline_boxed_205_ = lean_unbox(v_mustInline_193_);
v_inlineDefs_boxed_206_ = lean_unbox(v_inlineDefs_194_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___lam__0(v_val_190_, v___x_13784__boxed_204_, v_code_192_, v_mustInline_boxed_205_, v_inlineDefs_boxed_206_, v_____r_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_);
v_res_207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_207_, 0, _res.v0);
}
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
lean_dec_ref(v___y_198_);
lean_dec(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v_code_192_);
lean_dec_ref(v_val_190_);
return v_res_207_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0(lean_object* v_msg_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v_toApplicative_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_313_; 
v___x_219_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__0);
v___x_220_ = l_StateRefT_x27_instMonad___redArg(v___x_219_);
v_toApplicative_221_ = lean_ctor_get(v___x_220_, 0);
v_isSharedCheck_313_ = !lean_is_exclusive(v___x_220_);
if (v_isSharedCheck_313_ == 0)
{
lean_object* v_unused_314_; 
v_unused_314_ = lean_ctor_get(v___x_220_, 1);
lean_dec(v_unused_314_);
v___x_223_ = v___x_220_;
v_isShared_224_ = v_isSharedCheck_313_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_toApplicative_221_);
lean_dec(v___x_220_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_313_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v_toFunctor_225_; lean_object* v_toSeq_226_; lean_object* v_toSeqLeft_227_; lean_object* v_toSeqRight_228_; lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_311_; 
v_toFunctor_225_ = lean_ctor_get(v_toApplicative_221_, 0);
v_toSeq_226_ = lean_ctor_get(v_toApplicative_221_, 2);
v_toSeqLeft_227_ = lean_ctor_get(v_toApplicative_221_, 3);
v_toSeqRight_228_ = lean_ctor_get(v_toApplicative_221_, 4);
v_isSharedCheck_311_ = !lean_is_exclusive(v_toApplicative_221_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; 
v_unused_312_ = lean_ctor_get(v_toApplicative_221_, 1);
lean_dec(v_unused_312_);
v___x_230_ = v_toApplicative_221_;
v_isShared_231_ = v_isSharedCheck_311_;
goto v_resetjp_229_;
}
else
{
lean_inc(v_toSeqRight_228_);
lean_inc(v_toSeqLeft_227_);
lean_inc(v_toSeq_226_);
lean_inc(v_toFunctor_225_);
lean_dec(v_toApplicative_221_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_311_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v___f_232_; lean_object* v___f_233_; lean_object* v___f_234_; lean_object* v___f_235_; lean_object* v___x_236_; lean_object* v___f_237_; lean_object* v___f_238_; lean_object* v___f_239_; lean_object* v___x_241_; 
v___f_232_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__1));
v___f_233_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__2));
lean_inc_ref(v_toFunctor_225_);
v___f_234_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_234_, 0, v_toFunctor_225_);
v___f_235_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_235_, 0, v_toFunctor_225_);
v___x_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_236_, 0, v___f_234_);
lean_ctor_set(v___x_236_, 1, v___f_235_);
v___f_237_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_237_, 0, v_toSeqRight_228_);
v___f_238_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_238_, 0, v_toSeqLeft_227_);
v___f_239_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_239_, 0, v_toSeq_226_);
if (v_isShared_231_ == 0)
{
lean_ctor_set(v___x_230_, 4, v___f_237_);
lean_ctor_set(v___x_230_, 3, v___f_238_);
lean_ctor_set(v___x_230_, 2, v___f_239_);
lean_ctor_set(v___x_230_, 1, v___f_232_);
lean_ctor_set(v___x_230_, 0, v___x_236_);
v___x_241_ = v___x_230_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v___f_232_);
lean_ctor_set(v_reuseFailAlloc_310_, 2, v___f_239_);
lean_ctor_set(v_reuseFailAlloc_310_, 3, v___f_238_);
lean_ctor_set(v_reuseFailAlloc_310_, 4, v___f_237_);
v___x_241_ = v_reuseFailAlloc_310_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
lean_object* v___x_243_; 
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___f_233_);
lean_ctor_set(v___x_223_, 0, v___x_241_);
v___x_243_ = v___x_223_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_241_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v___f_233_);
v___x_243_ = v_reuseFailAlloc_309_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
lean_object* v___x_244_; lean_object* v_toApplicative_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_307_; 
v___x_244_ = l_StateRefT_x27_instMonad___redArg(v___x_243_);
v_toApplicative_245_ = lean_ctor_get(v___x_244_, 0);
v_isSharedCheck_307_ = !lean_is_exclusive(v___x_244_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; 
v_unused_308_ = lean_ctor_get(v___x_244_, 1);
lean_dec(v_unused_308_);
v___x_247_ = v___x_244_;
v_isShared_248_ = v_isSharedCheck_307_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_toApplicative_245_);
lean_dec(v___x_244_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_307_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v_toFunctor_249_; lean_object* v_toSeq_250_; lean_object* v_toSeqLeft_251_; lean_object* v_toSeqRight_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_305_; 
v_toFunctor_249_ = lean_ctor_get(v_toApplicative_245_, 0);
v_toSeq_250_ = lean_ctor_get(v_toApplicative_245_, 2);
v_toSeqLeft_251_ = lean_ctor_get(v_toApplicative_245_, 3);
v_toSeqRight_252_ = lean_ctor_get(v_toApplicative_245_, 4);
v_isSharedCheck_305_ = !lean_is_exclusive(v_toApplicative_245_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; 
v_unused_306_ = lean_ctor_get(v_toApplicative_245_, 1);
lean_dec(v_unused_306_);
v___x_254_ = v_toApplicative_245_;
v_isShared_255_ = v_isSharedCheck_305_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_toSeqRight_252_);
lean_inc(v_toSeqLeft_251_);
lean_inc(v_toSeq_250_);
lean_inc(v_toFunctor_249_);
lean_dec(v_toApplicative_245_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_305_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___f_256_; lean_object* v___f_257_; lean_object* v___f_258_; lean_object* v___f_259_; lean_object* v___x_260_; lean_object* v___f_261_; lean_object* v___f_262_; lean_object* v___f_263_; lean_object* v___x_265_; 
v___f_256_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__3));
v___f_257_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2___closed__4));
lean_inc_ref(v_toFunctor_249_);
v___f_258_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_258_, 0, v_toFunctor_249_);
v___f_259_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_259_, 0, v_toFunctor_249_);
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v___f_258_);
lean_ctor_set(v___x_260_, 1, v___f_259_);
v___f_261_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_261_, 0, v_toSeqRight_252_);
v___f_262_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_262_, 0, v_toSeqLeft_251_);
v___f_263_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_263_, 0, v_toSeq_250_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 4, v___f_261_);
lean_ctor_set(v___x_254_, 3, v___f_262_);
lean_ctor_set(v___x_254_, 2, v___f_263_);
lean_ctor_set(v___x_254_, 1, v___f_256_);
lean_ctor_set(v___x_254_, 0, v___x_260_);
v___x_265_ = v___x_254_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v___f_256_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v___f_263_);
lean_ctor_set(v_reuseFailAlloc_304_, 3, v___f_262_);
lean_ctor_set(v_reuseFailAlloc_304_, 4, v___f_261_);
v___x_265_ = v_reuseFailAlloc_304_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_267_; 
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 1, v___f_257_);
lean_ctor_set(v___x_247_, 0, v___x_265_);
v___x_267_ = v___x_247_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v___f_257_);
v___x_267_ = v_reuseFailAlloc_303_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v_toApplicative_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_301_; 
v___x_268_ = l_ReaderT_instMonad___redArg(v___x_267_);
v___x_269_ = l_StateRefT_x27_instMonad___redArg(v___x_268_);
v_toApplicative_270_ = lean_ctor_get(v___x_269_, 0);
v_isSharedCheck_301_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; 
v_unused_302_ = lean_ctor_get(v___x_269_, 1);
lean_dec(v_unused_302_);
v___x_272_ = v___x_269_;
v_isShared_273_ = v_isSharedCheck_301_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_toApplicative_270_);
lean_dec(v___x_269_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_301_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v_toFunctor_274_; lean_object* v_toSeq_275_; lean_object* v_toSeqLeft_276_; lean_object* v_toSeqRight_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_299_; 
v_toFunctor_274_ = lean_ctor_get(v_toApplicative_270_, 0);
v_toSeq_275_ = lean_ctor_get(v_toApplicative_270_, 2);
v_toSeqLeft_276_ = lean_ctor_get(v_toApplicative_270_, 3);
v_toSeqRight_277_ = lean_ctor_get(v_toApplicative_270_, 4);
v_isSharedCheck_299_ = !lean_is_exclusive(v_toApplicative_270_);
if (v_isSharedCheck_299_ == 0)
{
lean_object* v_unused_300_; 
v_unused_300_ = lean_ctor_get(v_toApplicative_270_, 1);
lean_dec(v_unused_300_);
v___x_279_ = v_toApplicative_270_;
v_isShared_280_ = v_isSharedCheck_299_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_toSeqRight_277_);
lean_inc(v_toSeqLeft_276_);
lean_inc(v_toSeq_275_);
lean_inc(v_toFunctor_274_);
lean_dec(v_toApplicative_270_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_299_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___f_281_; lean_object* v___f_282_; lean_object* v___f_283_; lean_object* v___f_284_; lean_object* v___x_285_; lean_object* v___f_286_; lean_object* v___f_287_; lean_object* v___f_288_; lean_object* v___x_290_; 
v___f_281_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__0));
v___f_282_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___closed__1));
lean_inc_ref(v_toFunctor_274_);
v___f_283_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_283_, 0, v_toFunctor_274_);
v___f_284_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_284_, 0, v_toFunctor_274_);
v___x_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_285_, 0, v___f_283_);
lean_ctor_set(v___x_285_, 1, v___f_284_);
v___f_286_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_286_, 0, v_toSeqRight_277_);
v___f_287_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_287_, 0, v_toSeqLeft_276_);
v___f_288_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_288_, 0, v_toSeq_275_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v___f_286_);
lean_ctor_set(v___x_279_, 3, v___f_287_);
lean_ctor_set(v___x_279_, 2, v___f_288_);
lean_ctor_set(v___x_279_, 1, v___f_281_);
lean_ctor_set(v___x_279_, 0, v___x_285_);
v___x_290_ = v___x_279_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v___f_281_);
lean_ctor_set(v_reuseFailAlloc_298_, 2, v___f_288_);
lean_ctor_set(v_reuseFailAlloc_298_, 3, v___f_287_);
lean_ctor_set(v_reuseFailAlloc_298_, 4, v___f_286_);
v___x_290_ = v_reuseFailAlloc_298_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
lean_object* v___x_292_; 
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 1, v___f_282_);
lean_ctor_set(v___x_272_, 0, v___x_290_);
v___x_292_ = v___x_272_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___f_282_);
v___x_292_ = v_reuseFailAlloc_297_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_13161__overap_295_; lean_object* v___x_296_; 
v___x_293_ = lean_box(0);
v___x_294_ = l_instInhabitedOfMonad___redArg(v___x_292_, v___x_293_);
v___x_13161__overap_295_ = lean_panic_fn_borrowed(v___x_294_, v_msg_210_);
lean_dec(v___x_294_);
lean_inc(v___y_217_);
lean_inc_ref(v___y_216_);
lean_inc(v___y_215_);
lean_inc_ref(v___y_214_);
lean_inc_ref(v___y_213_);
lean_inc(v___y_212_);
lean_inc_ref(v___y_211_);
v___x_296_ = lean_apply_8(v___x_13161__overap_295_, v___y_211_, v___y_212_, v___y_213_, v___y_214_, v___y_215_, v___y_216_, v___y_217_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_296_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_296_);
lean_dec_ref(v___x_296_);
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
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0___boxed(lean_object* v_msg_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0(v_msg_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
return v_res_324_;
}
}
static lean_object* _init_l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__3(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_328_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__2));
v___x_329_ = lean_unsigned_to_nat(11u);
v___x_330_ = lean_unsigned_to_nat(122u);
v___x_331_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__1));
v___x_332_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__0));
v___x_333_ = l_mkPanicMessageWithDecl(v___x_332_, v___x_331_, v___x_330_, v___x_329_, v___x_328_);
return v___x_333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0(lean_object* v_constName_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
lean_object* v___x_343_; lean_object* v_env_347_; uint8_t v___x_348_; lean_object* v___x_349_; 
v___x_343_ = lean_st_ref_get(v___y_341_);
v_env_347_ = lean_ctor_get(v___x_343_, 0);
lean_inc_ref(v_env_347_);
lean_dec(v___x_343_);
v___x_348_ = 0;
v___x_349_ = l_Lean_Environment_findAsync_x3f(v_env_347_, v_constName_334_, v___x_348_);
lean_dec_ref(v_env_347_);
if (lean_obj_tag(v___x_349_) == 1)
{
lean_object* v_val_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_364_; 
v_val_350_ = lean_ctor_get(v___x_349_, 0);
v_isSharedCheck_364_ = !lean_is_exclusive(v___x_349_);
if (v_isSharedCheck_364_ == 0)
{
v___x_352_ = v___x_349_;
v_isShared_353_ = v_isSharedCheck_364_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_val_350_);
lean_dec(v___x_349_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_364_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
uint8_t v_kind_354_; 
v_kind_354_ = lean_ctor_get_uint8(v_val_350_, sizeof(void*)*3);
if (v_kind_354_ == 6)
{
lean_object* v___x_355_; 
v___x_355_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_350_);
if (lean_ptr_tag(v___x_355_) == 6)
{
lean_object* v_val_356_; lean_object* v___x_358_; 
v_val_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc_ref(v_val_356_);
lean_dec_ref_known(v___x_355_, 1);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 0, v_val_356_);
v___x_358_ = v___x_352_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_val_356_);
v___x_358_ = v_reuseFailAlloc_360_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
uint8_t v_tag_359_; 
v_tag_359_ = 0;
struct lean_results_1 _res = {v___x_358_, v_tag_359_};
return _res;
}
}
else
{
lean_object* v___x_361_; 
lean_dec_ref(v___x_355_);
lean_del_object(v___x_352_);
v___x_361_ = lean_obj_once(&l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__3, &l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__3_once, _init_l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___closed__3);
return l_panic___at___00Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0_spec__0(v___x_361_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_);
}
}
else
{
lean_del_object(v___x_352_);
lean_dec(v_val_350_);
goto v___jp_344_;
}
}
}
else
{
lean_dec(v___x_349_);
goto v___jp_344_;
}
v___jp_344_:
{
lean_object* v___x_345_; uint8_t v_tag_346_; 
v___x_345_ = lean_box(0);
v_tag_346_ = 0;
struct lean_results_1 _res = {v___x_345_, v_tag_346_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0___boxed(lean_object* v_constName_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_){
_start:
{
lean_object* v_res_374_; 
{
struct lean_results_1 _res = l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0(v_constName_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v_constName_365_);
return v_res_374_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__4(void){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__3));
v___x_381_ = l_Lean_stringToMessageData(v___x_380_);
return v___x_381_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__5));
v___x_384_ = l_Lean_stringToMessageData(v___x_383_);
return v___x_384_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__8(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_386_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__7));
v___x_387_ = l_Lean_stringToMessageData(v___x_386_);
return v___x_387_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__12(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_391_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__11));
v___x_392_ = lean_unsigned_to_nat(6u);
v___x_393_ = lean_unsigned_to_nat(54u);
v___x_394_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__10));
v___x_395_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__9));
v___x_396_ = l_mkPanicMessageWithDecl(v___x_395_, v___x_394_, v___x_393_, v___x_392_, v___x_391_);
return v___x_396_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__14(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_398_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__13));
v___x_399_ = l_Lean_stringToMessageData(v___x_398_);
return v___x_399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f(lean_object* v_e_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
uint8_t v_mustInline_415_; uint8_t v___y_417_; uint8_t v___y_418_; lean_object* v___y_419_; lean_object* v___y_420_; lean_object* v___y_421_; lean_object* v___y_422_; uint8_t v___y_423_; lean_object* v___y_424_; lean_object* v___y_425_; lean_object* v___y_437_; lean_object* v___y_438_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_441_; uint8_t v___y_442_; lean_object* v___y_443_; uint8_t v___y_444_; lean_object* v___y_445_; uint8_t v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v___y_468_; uint8_t v___y_469_; lean_object* v___y_470_; uint8_t v___y_471_; lean_object* v___y_472_; uint8_t v___y_473_; lean_object* v___y_474_; uint8_t v___y_475_; lean_object* v___y_476_; uint8_t v___y_477_; lean_object* v___y_478_; lean_object* v___y_479_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_493_; uint8_t v___y_494_; lean_object* v___y_495_; lean_object* v___y_496_; uint8_t v___y_497_; lean_object* v___y_498_; uint8_t v___y_499_; uint8_t v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; lean_object* v___y_505_; uint8_t v___y_506_; lean_object* v___y_507_; lean_object* v___y_508_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; lean_object* v___y_516_; uint8_t v___y_517_; lean_object* v___y_518_; uint8_t v___y_519_; lean_object* v___y_520_; uint8_t v___y_521_; uint8_t v___y_522_; lean_object* v___y_523_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; uint8_t v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v_declName_546_; lean_object* v_us_547_; lean_object* v_args_548_; uint8_t v_mustInline_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; uint8_t v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; uint8_t v___y_633_; lean_object* v___y_634_; lean_object* v_fvarId_643_; lean_object* v_args_644_; uint8_t v_mustInline_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v___y_648_; lean_object* v___y_649_; lean_object* v___y_650_; lean_object* v_e_665_; uint8_t v_mustInline_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; 
v_mustInline_415_ = 0;
if (lean_obj_tag(v_e_400_) == 3)
{
lean_object* v_declName_681_; 
v_declName_681_ = lean_ctor_get(v_e_400_, 0);
lean_inc(v_declName_681_);
if (lean_obj_tag(v_declName_681_) == 1)
{
lean_object* v_pre_682_; 
v_pre_682_ = lean_ctor_get(v_declName_681_, 0);
if (lean_obj_tag(v_pre_682_) == 0)
{
lean_object* v_us_683_; lean_object* v_args_684_; lean_object* v_str_685_; lean_object* v___x_686_; uint8_t v___x_687_; 
v_us_683_ = lean_ctor_get(v_e_400_, 1);
lean_inc(v_us_683_);
v_args_684_ = lean_ctor_get(v_e_400_, 2);
lean_inc_ref(v_args_684_);
lean_dec_ref_known(v_e_400_, 3);
v_str_685_ = lean_ctor_get(v_declName_681_, 1);
v___x_686_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__1));
v___x_687_ = lean_string_dec_eq(v_str_685_, v___x_686_);
if (v___x_687_ == 0)
{
v_declName_546_ = v_declName_681_;
v_us_547_ = v_us_683_;
v_args_548_ = v_args_684_;
v_mustInline_549_ = v_mustInline_415_;
v___y_550_ = v_a_401_;
v___y_551_ = v_a_402_;
v___y_552_ = v_a_403_;
v___y_553_ = v_a_404_;
v___y_554_ = v_a_405_;
v___y_555_ = v_a_406_;
v___y_556_ = v_a_407_;
goto v___jp_545_;
}
else
{
lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v_mustInline_690_; 
v___x_688_ = lean_array_get_size(v_args_684_);
v___x_689_ = lean_unsigned_to_nat(2u);
v_mustInline_690_ = lean_nat_dec_eq(v___x_688_, v___x_689_);
if (v_mustInline_690_ == 0)
{
v_declName_546_ = v_declName_681_;
v_us_547_ = v_us_683_;
v_args_548_ = v_args_684_;
v_mustInline_549_ = v_mustInline_415_;
v___y_550_ = v_a_401_;
v___y_551_ = v_a_402_;
v___y_552_ = v_a_403_;
v___y_553_ = v_a_404_;
v___y_554_ = v_a_405_;
v___y_555_ = v_a_406_;
v___y_556_ = v_a_407_;
goto v___jp_545_;
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_691_ = lean_unsigned_to_nat(1u);
v___x_692_ = lean_array_fget_borrowed(v_args_684_, v___x_691_);
if (lean_obj_tag(v___x_692_) == 1)
{
lean_object* v_fvarId_693_; uint8_t v___x_694_; lean_object* v___y_695_; uint8_t v___y_696_; 
lean_inc_ref(v___x_692_);
lean_dec_ref(v_args_684_);
lean_dec(v_us_683_);
lean_dec_ref_known(v_declName_681_, 2);
v_fvarId_693_ = lean_ctor_get(v___x_692_, 0);
lean_inc_n(v_fvarId_693_, 2);
lean_dec_ref_known(v___x_692_, 1);
v___x_694_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg(v___x_694_, v_fvarId_693_, v_a_405_);
v___y_695_ = _res.v0;
v___y_696_ = _res.v1;
}
if (v___y_696_ == 0)
{
if (lean_obj_tag(v___y_695_) == 1)
{
lean_object* v_val_697_; lean_object* v_fvarId_698_; lean_object* v___x_699_; 
lean_dec(v_fvarId_693_);
v_val_697_ = lean_ctor_get(v___y_695_, 0);
lean_inc(v_val_697_);
lean_dec_ref_known(v___y_695_, 1);
v_fvarId_698_ = lean_ctor_get(v_val_697_, 0);
lean_inc(v_fvarId_698_);
lean_dec(v_val_697_);
v___x_699_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__2));
v_fvarId_643_ = v_fvarId_698_;
v_args_644_ = v___x_699_;
v_mustInline_645_ = v_mustInline_690_;
v___y_646_ = v_a_402_;
v___y_647_ = v_a_404_;
v___y_648_ = v_a_405_;
v___y_649_ = v_a_406_;
v___y_650_ = v_a_407_;
goto v___jp_642_;
}
else
{
lean_object* v___y_700_; uint8_t v___y_701_; 
lean_dec(v___y_695_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_694_, v_fvarId_693_, v_a_405_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
if (v___y_701_ == 0)
{
if (lean_obj_tag(v___y_700_) == 1)
{
lean_object* v_val_702_; lean_object* v_value_703_; 
lean_dec(v_fvarId_693_);
v_val_702_ = lean_ctor_get(v___y_700_, 0);
lean_inc(v_val_702_);
lean_dec_ref_known(v___y_700_, 1);
v_value_703_ = lean_ctor_get(v_val_702_, 3);
lean_inc(v_value_703_);
lean_dec(v_val_702_);
if (lean_obj_tag(v_value_703_) == 3)
{
lean_object* v_declName_704_; lean_object* v_us_705_; lean_object* v_args_706_; lean_object* v___y_707_; uint8_t v___y_708_; 
v_declName_704_ = lean_ctor_get(v_value_703_, 0);
lean_inc(v_declName_704_);
v_us_705_ = lean_ctor_get(v_value_703_, 1);
lean_inc(v_us_705_);
v_args_706_ = lean_ctor_get(v_value_703_, 2);
lean_inc_ref(v_args_706_);
lean_dec_ref_known(v_value_703_, 3);
{
struct lean_results_1 _res = l_Lean_isCtor_x3f___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__0(v_declName_704_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
if (!lean_is_scalar(v___y_707_))
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___y_729_; uint8_t v___y_730_; uint8_t v_tag_731_; 
lean_dec_ref_known(v___y_707_, 1);
lean_dec_ref(v_args_706_);
lean_dec(v_us_705_);
v___x_724_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__8, &l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__8_once, _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__8);
v___x_725_ = l_Lean_MessageData_ofName(v_declName_704_);
v___x_726_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_724_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
v___x_727_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6, &l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6_once, _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6);
v___x_728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_726_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg(v___x_728_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
v___y_729_ = _res.v0;
v___y_730_ = _res.v1;
}
v_tag_731_ = 1;
struct lean_results_1 _res = {v___y_729_, v_tag_731_};
return _res;
}
else
{
lean_object* v___y_709_; uint8_t v___y_710_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_404_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
if (v___y_710_ == 0)
{
uint8_t v___x_711_; lean_object* v___y_712_; uint8_t v___y_713_; 
v___x_711_ = lean_unbox(v___y_709_);
lean_dec(v___y_709_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getLocalDeclAt_x3f___redArg(v_declName_704_, v___x_711_, v_a_407_);
v___y_712_ = _res.v0;
v___y_713_ = _res.v1;
}
if (v___y_713_ == 0)
{
if (lean_obj_tag(v___y_712_) == 1)
{
lean_dec_ref_known(v___y_712_, 1);
v_declName_546_ = v_declName_704_;
v_us_547_ = v_us_705_;
v_args_548_ = v_args_706_;
v_mustInline_549_ = v_mustInline_690_;
v___y_550_ = v_a_401_;
v___y_551_ = v_a_402_;
v___y_552_ = v_a_403_;
v___y_553_ = v_a_404_;
v___y_554_ = v_a_405_;
v___y_555_ = v_a_406_;
v___y_556_ = v_a_407_;
goto v___jp_545_;
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___y_719_; uint8_t v___y_720_; uint8_t v_tag_721_; 
lean_dec(v___y_712_);
lean_dec_ref(v_args_706_);
lean_dec(v_us_705_);
v___x_714_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__4, &l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__4_once, _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__4);
v___x_715_ = l_Lean_MessageData_ofName(v_declName_704_);
v___x_716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_716_, 0, v___x_714_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
v___x_717_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6, &l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6_once, _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__6);
v___x_718_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_718_, 0, v___x_716_);
lean_ctor_set(v___x_718_, 1, v___x_717_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg(v___x_718_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
v_tag_721_ = 1;
struct lean_results_1 _res = {v___y_719_, v_tag_721_};
return _res;
}
}
else
{
uint8_t v_tag_722_; 
lean_dec_ref(v_args_706_);
lean_dec(v_us_705_);
lean_dec(v_declName_704_);
v_tag_722_ = 1;
struct lean_results_1 _res = {v___y_712_, v_tag_722_};
return _res;
}
}
else
{
uint8_t v_tag_723_; 
lean_dec_ref(v_args_706_);
lean_dec(v_us_705_);
lean_dec(v_declName_704_);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___y_709_, v_tag_723_};
return _res;
}
}
}
else
{
uint8_t v_tag_732_; 
lean_dec_ref(v_args_706_);
lean_dec(v_us_705_);
lean_dec(v_declName_704_);
v_tag_732_ = 1;
struct lean_results_1 _res = {v___y_707_, v_tag_732_};
return _res;
}
}
else
{
v_e_665_ = v_value_703_;
v_mustInline_666_ = v_mustInline_690_;
v___y_667_ = v_a_401_;
v___y_668_ = v_a_402_;
v___y_669_ = v_a_403_;
v___y_670_ = v_a_404_;
v___y_671_ = v_a_405_;
v___y_672_ = v_a_406_;
v___y_673_ = v_a_407_;
goto v___jp_664_;
}
}
else
{
lean_object* v___y_733_; uint8_t v___y_734_; 
lean_dec(v___y_700_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v___x_694_, v_fvarId_693_, v_a_405_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
lean_dec(v_fvarId_693_);
if (v___y_734_ == 0)
{
if (!lean_is_scalar(v___y_733_))
{
lean_object* v___x_738_; lean_object* v___y_739_; uint8_t v___y_740_; uint8_t v_tag_741_; 
lean_dec_ref_known(v___y_733_, 1);
v___x_738_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__14, &l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__14_once, _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__14);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__1___redArg(v___x_738_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
v_tag_741_ = 1;
struct lean_results_1 _res = {v___y_739_, v_tag_741_};
return _res;
}
else
{
lean_object* v___x_735_; 
v___x_735_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__12, &l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__12_once, _init_l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__12);
return l_panic___at___00Lean_Compiler_LCNF_Simp_inlineCandidate_x3f_spec__2(v___x_735_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
}
}
else
{
uint8_t v_tag_742_; 
v_tag_742_ = 1;
struct lean_results_1 _res = {v___y_733_, v_tag_742_};
return _res;
}
}
}
else
{
uint8_t v_tag_743_; 
lean_dec(v_fvarId_693_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_700_, v_tag_743_};
return _res;
}
}
}
else
{
uint8_t v_tag_744_; 
lean_dec(v_fvarId_693_);
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_695_, v_tag_744_};
return _res;
}
}
else
{
v_declName_546_ = v_declName_681_;
v_us_547_ = v_us_683_;
v_args_548_ = v_args_684_;
v_mustInline_549_ = v_mustInline_415_;
v___y_550_ = v_a_401_;
v___y_551_ = v_a_402_;
v___y_552_ = v_a_403_;
v___y_553_ = v_a_404_;
v___y_554_ = v_a_405_;
v___y_555_ = v_a_406_;
v___y_556_ = v_a_407_;
goto v___jp_545_;
}
}
}
}
else
{
lean_object* v_us_745_; lean_object* v_args_746_; 
v_us_745_ = lean_ctor_get(v_e_400_, 1);
lean_inc(v_us_745_);
v_args_746_ = lean_ctor_get(v_e_400_, 2);
lean_inc_ref(v_args_746_);
lean_dec_ref_known(v_e_400_, 3);
v_declName_546_ = v_declName_681_;
v_us_547_ = v_us_745_;
v_args_548_ = v_args_746_;
v_mustInline_549_ = v_mustInline_415_;
v___y_550_ = v_a_401_;
v___y_551_ = v_a_402_;
v___y_552_ = v_a_403_;
v___y_553_ = v_a_404_;
v___y_554_ = v_a_405_;
v___y_555_ = v_a_406_;
v___y_556_ = v_a_407_;
goto v___jp_545_;
}
}
else
{
lean_object* v_us_747_; lean_object* v_args_748_; 
v_us_747_ = lean_ctor_get(v_e_400_, 1);
lean_inc(v_us_747_);
v_args_748_ = lean_ctor_get(v_e_400_, 2);
lean_inc_ref(v_args_748_);
lean_dec_ref_known(v_e_400_, 3);
v_declName_546_ = v_declName_681_;
v_us_547_ = v_us_747_;
v_args_548_ = v_args_748_;
v_mustInline_549_ = v_mustInline_415_;
v___y_550_ = v_a_401_;
v___y_551_ = v_a_402_;
v___y_552_ = v_a_403_;
v___y_553_ = v_a_404_;
v___y_554_ = v_a_405_;
v___y_555_ = v_a_406_;
v___y_556_ = v_a_407_;
goto v___jp_545_;
}
}
else
{
v_e_665_ = v_e_400_;
v_mustInline_666_ = v_mustInline_415_;
v___y_667_ = v_a_401_;
v___y_668_ = v_a_402_;
v___y_669_ = v_a_403_;
v___y_670_ = v_a_404_;
v___y_671_ = v_a_405_;
v___y_672_ = v_a_406_;
v___y_673_ = v_a_407_;
goto v___jp_664_;
}
v___jp_409_:
{
lean_object* v___x_410_; uint8_t v_tag_411_; 
v___x_410_ = lean_box(0);
v_tag_411_ = 0;
struct lean_results_1 _res = {v___x_410_, v_tag_411_};
return _res;
}
v___jp_412_:
{
lean_object* v___x_413_; uint8_t v_tag_414_; 
v___x_413_ = lean_box(0);
v_tag_414_ = 0;
struct lean_results_1 _res = {v___x_413_, v_tag_414_};
return _res;
}
v___jp_416_:
{
lean_object* v_levelParams_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___y_430_; uint8_t v___y_431_; 
v_levelParams_426_ = lean_ctor_get(v___y_424_, 1);
lean_inc(v_levelParams_426_);
lean_dec_ref(v___y_424_);
lean_inc_ref(v___y_421_);
v___x_427_ = l_Lean_Compiler_LCNF_Decl_instantiateParamsLevelParams(v___y_417_, v___y_421_, v___y_422_);
lean_inc(v___y_422_);
v___x_428_ = l_Lean_Compiler_LCNF_Code_instantiateValueLevelParams(v___y_420_, v_levelParams_426_, v___y_422_);
v___x_429_ = l_Lean_Compiler_LCNF_Decl_instantiateTypeLevelParams___redArg(v___y_421_, v___y_422_);
lean_dec(v___y_422_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incInline___redArg(v___y_425_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
if (v___y_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v_tag_434_; 
lean_dec(v___y_430_);
v___x_432_ = lean_alloc_ctor(0, 4, 3);
lean_ctor_set(v___x_432_, 0, v___x_427_);
lean_ctor_set(v___x_432_, 1, v___x_428_);
lean_ctor_set(v___x_432_, 2, v___x_429_);
lean_ctor_set(v___x_432_, 3, v___y_419_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*4, v_mustInline_415_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*4 + 1, v___y_423_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*4 + 2, v___y_418_);
v___x_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
v_tag_434_ = 0;
struct lean_results_1 _res = {v___x_433_, v_tag_434_};
return _res;
}
else
{
uint8_t v_tag_435_; 
lean_dec_ref(v___x_429_);
lean_dec_ref(v___x_428_);
lean_dec_ref(v___x_427_);
lean_dec_ref(v___y_419_);
v_tag_435_ = 1;
struct lean_results_1 _res = {v___y_430_, v_tag_435_};
return _res;
}
}
v___jp_436_:
{
if (v___y_442_ == 0)
{
v___y_417_ = v___y_444_;
v___y_418_ = v___y_446_;
v___y_419_ = v___y_447_;
v___y_420_ = v___y_439_;
v___y_421_ = v___y_440_;
v___y_422_ = v___y_441_;
v___y_423_ = v___y_442_;
v___y_424_ = v___y_443_;
v___y_425_ = v___y_445_;
goto v___jp_416_;
}
else
{
lean_object* v___x_449_; 
v___x_449_ = l_Lean_Compiler_LCNF_Decl_isCasesOnParam_x3f___redArg(v___y_440_);
if (lean_obj_tag(v___x_449_) == 1)
{
lean_object* v_val_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_val_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_val_450_);
lean_dec_ref_known(v___x_449_, 1);
v___x_451_ = lean_array_get_size(v___y_447_);
v___x_452_ = lean_nat_dec_lt(v_val_450_, v___x_451_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; uint8_t v_tag_454_; 
lean_dec(v_val_450_);
lean_dec_ref(v___y_447_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
lean_dec_ref(v___y_439_);
v___x_453_ = lean_box(0);
v_tag_454_ = 0;
struct lean_results_1 _res = {v___x_453_, v_tag_454_};
return _res;
}
else
{
lean_object* v___x_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
v___x_455_ = lean_array_get_borrowed(v___y_448_, v___y_447_, v_val_450_);
lean_dec(v_val_450_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(v___x_455_, v___y_438_, v___y_437_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
uint8_t v___x_458_; 
v___x_458_ = lean_unbox(v___y_456_);
lean_dec(v___y_456_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; uint8_t v_tag_460_; 
lean_dec_ref(v___y_447_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
lean_dec_ref(v___y_439_);
v___x_459_ = lean_box(0);
v_tag_460_ = 0;
struct lean_results_1 _res = {v___x_459_, v_tag_460_};
return _res;
}
else
{
v___y_417_ = v___y_444_;
v___y_418_ = v___y_446_;
v___y_419_ = v___y_447_;
v___y_420_ = v___y_439_;
v___y_421_ = v___y_440_;
v___y_422_ = v___y_441_;
v___y_423_ = v___y_442_;
v___y_424_ = v___y_443_;
v___y_425_ = v___y_445_;
goto v___jp_416_;
}
}
else
{
uint8_t v_tag_461_; 
lean_dec_ref(v___y_447_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
lean_dec_ref(v___y_439_);
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_456_, v_tag_461_};
return _res;
}
}
}
else
{
lean_object* v___x_462_; uint8_t v_tag_463_; 
lean_dec(v___x_449_);
lean_dec_ref(v___y_447_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
lean_dec_ref(v___y_439_);
v___x_462_ = lean_box(0);
v_tag_463_ = 0;
struct lean_results_1 _res = {v___x_462_, v_tag_463_};
return _res;
}
}
}
v___jp_464_:
{
if (lean_ptr_tag(v___y_479_) == 0)
{
lean_object* v_a_480_; uint8_t v___x_481_; 
v_a_480_ = lean_ctor_get(v___y_479_, 0);
lean_inc(v_a_480_);
lean_dec_ref_known(v___y_479_, 1);
v___x_481_ = lean_unbox(v_a_480_);
lean_dec(v_a_480_);
if (v___x_481_ == 0)
{
lean_dec_ref(v___y_476_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_468_);
lean_dec_ref(v___y_467_);
goto v___jp_412_;
}
else
{
if (v___y_477_ == 0)
{
if (v___y_469_ == 0)
{
lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_482_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v___y_468_);
v___x_483_ = lean_array_get_size(v___y_476_);
v___x_484_ = lean_nat_dec_lt(v___x_483_, v___x_482_);
lean_dec(v___x_482_);
if (v___x_484_ == 0)
{
v___y_437_ = v___y_465_;
v___y_438_ = v___y_466_;
v___y_439_ = v___y_467_;
v___y_440_ = v___y_468_;
v___y_441_ = v___y_470_;
v___y_442_ = v___y_471_;
v___y_443_ = v___y_472_;
v___y_444_ = v___y_473_;
v___y_445_ = v___y_474_;
v___y_446_ = v___y_475_;
v___y_447_ = v___y_476_;
v___y_448_ = v___y_478_;
goto v___jp_436_;
}
else
{
lean_object* v___x_485_; uint8_t v_tag_486_; 
lean_dec_ref(v___y_476_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_468_);
lean_dec_ref(v___y_467_);
v___x_485_ = lean_box(0);
v_tag_486_ = 0;
struct lean_results_1 _res = {v___x_485_, v_tag_486_};
return _res;
}
}
else
{
v___y_437_ = v___y_465_;
v___y_438_ = v___y_466_;
v___y_439_ = v___y_467_;
v___y_440_ = v___y_468_;
v___y_441_ = v___y_470_;
v___y_442_ = v___y_471_;
v___y_443_ = v___y_472_;
v___y_444_ = v___y_473_;
v___y_445_ = v___y_474_;
v___y_446_ = v___y_475_;
v___y_447_ = v___y_476_;
v___y_448_ = v___y_478_;
goto v___jp_436_;
}
}
else
{
v___y_437_ = v___y_465_;
v___y_438_ = v___y_466_;
v___y_439_ = v___y_467_;
v___y_440_ = v___y_468_;
v___y_441_ = v___y_470_;
v___y_442_ = v___y_471_;
v___y_443_ = v___y_472_;
v___y_444_ = v___y_473_;
v___y_445_ = v___y_474_;
v___y_446_ = v___y_475_;
v___y_447_ = v___y_476_;
v___y_448_ = v___y_478_;
goto v___jp_436_;
}
}
}
else
{
lean_object* v_a_487_; uint8_t v_tag_488_; 
lean_dec_ref(v___y_476_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_468_);
lean_dec_ref(v___y_467_);
v_a_487_ = lean_ctor_get(v___y_479_, 0);
lean_inc(v_a_487_);
lean_dec_ref_known(v___y_479_, 1);
v_tag_488_ = 1;
struct lean_results_1 _res = {v_a_487_, v_tag_488_};
return _res;
}
}
v___jp_489_:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = lean_box(0);
lean_inc(v___y_490_);
lean_inc_ref(v___y_508_);
lean_inc(v___y_491_);
lean_inc_ref(v___y_504_);
lean_inc_ref(v___y_503_);
lean_inc(v___y_501_);
lean_inc_ref(v___y_507_);
v___x_510_ = lean_apply_9(v___y_498_, v___x_509_, v___y_507_, v___y_501_, v___y_503_, v___y_504_, v___y_491_, v___y_508_, v___y_490_, lean_box(0));
v___y_465_ = v___y_490_;
v___y_466_ = v___y_491_;
v___y_467_ = v___y_492_;
v___y_468_ = v___y_493_;
v___y_469_ = v___y_494_;
v___y_470_ = v___y_495_;
v___y_471_ = v___y_497_;
v___y_472_ = v___y_496_;
v___y_473_ = v___y_499_;
v___y_474_ = v___y_501_;
v___y_475_ = v___y_500_;
v___y_476_ = v___y_502_;
v___y_477_ = v___y_506_;
v___y_478_ = v___y_505_;
v___y_479_ = v___x_510_;
goto v___jp_464_;
}
v___jp_511_:
{
if (v___y_528_ == 0)
{
lean_object* v___y_531_; uint8_t v___y_532_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_inBasePhase___redArg(v___y_526_);
v___y_531_ = _res.v0;
v___y_532_ = _res.v1;
}
if (v___y_532_ == 0)
{
uint8_t v___x_533_; 
v___x_533_ = lean_unbox(v___y_531_);
lean_dec(v___y_531_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_534_ = lean_box(0);
lean_inc(v___y_512_);
lean_inc_ref(v___y_530_);
lean_inc(v___y_513_);
lean_inc_ref(v___y_526_);
lean_inc_ref(v___y_525_);
lean_inc(v___y_523_);
lean_inc_ref(v___y_529_);
v___x_535_ = lean_apply_9(v___y_520_, v___x_534_, v___y_529_, v___y_523_, v___y_525_, v___y_526_, v___y_513_, v___y_530_, v___y_512_, lean_box(0));
v___y_465_ = v___y_512_;
v___y_466_ = v___y_513_;
v___y_467_ = v___y_514_;
v___y_468_ = v___y_515_;
v___y_469_ = v___y_517_;
v___y_470_ = v___y_516_;
v___y_471_ = v___y_519_;
v___y_472_ = v___y_518_;
v___y_473_ = v___y_521_;
v___y_474_ = v___y_523_;
v___y_475_ = v___y_522_;
v___y_476_ = v___y_524_;
v___y_477_ = v___y_528_;
v___y_478_ = v___y_527_;
v___y_479_ = v___x_535_;
goto v___jp_464_;
}
else
{
lean_object* v_name_536_; lean_object* v___y_537_; uint8_t v___y_538_; 
v_name_536_ = lean_ctor_get(v___y_518_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_isInstance___redArg(v_name_536_, v___y_512_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
uint8_t v___x_539_; 
v___x_539_ = lean_unbox(v___y_537_);
lean_dec(v___y_537_);
if (v___x_539_ == 0)
{
if (lean_obj_tag(v_name_536_) == 1)
{
lean_object* v_str_540_; lean_object* v___x_541_; uint8_t v___x_542_; 
v_str_540_ = lean_ctor_get(v_name_536_, 1);
v___x_541_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___closed__0));
v___x_542_ = lean_string_dec_eq(v_str_540_, v___x_541_);
if (v___x_542_ == 0)
{
v___y_490_ = v___y_512_;
v___y_491_ = v___y_513_;
v___y_492_ = v___y_514_;
v___y_493_ = v___y_515_;
v___y_494_ = v___y_517_;
v___y_495_ = v___y_516_;
v___y_496_ = v___y_518_;
v___y_497_ = v___y_519_;
v___y_498_ = v___y_520_;
v___y_499_ = v___y_521_;
v___y_500_ = v___y_522_;
v___y_501_ = v___y_523_;
v___y_502_ = v___y_524_;
v___y_503_ = v___y_525_;
v___y_504_ = v___y_526_;
v___y_505_ = v___y_527_;
v___y_506_ = v___y_528_;
v___y_507_ = v___y_529_;
v___y_508_ = v___y_530_;
goto v___jp_489_;
}
else
{
lean_dec_ref(v___y_524_);
lean_dec_ref(v___y_520_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec_ref(v___y_514_);
goto v___jp_412_;
}
}
else
{
v___y_490_ = v___y_512_;
v___y_491_ = v___y_513_;
v___y_492_ = v___y_514_;
v___y_493_ = v___y_515_;
v___y_494_ = v___y_517_;
v___y_495_ = v___y_516_;
v___y_496_ = v___y_518_;
v___y_497_ = v___y_519_;
v___y_498_ = v___y_520_;
v___y_499_ = v___y_521_;
v___y_500_ = v___y_522_;
v___y_501_ = v___y_523_;
v___y_502_ = v___y_524_;
v___y_503_ = v___y_525_;
v___y_504_ = v___y_526_;
v___y_505_ = v___y_527_;
v___y_506_ = v___y_528_;
v___y_507_ = v___y_529_;
v___y_508_ = v___y_530_;
goto v___jp_489_;
}
}
else
{
lean_dec_ref(v___y_524_);
lean_dec_ref(v___y_520_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec_ref(v___y_514_);
goto v___jp_412_;
}
}
else
{
uint8_t v_tag_543_; 
lean_dec_ref(v___y_524_);
lean_dec_ref(v___y_520_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec_ref(v___y_514_);
v_tag_543_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_543_};
return _res;
}
}
}
else
{
uint8_t v_tag_544_; 
lean_dec_ref(v___y_524_);
lean_dec_ref(v___y_520_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec_ref(v___y_514_);
v_tag_544_ = 1;
struct lean_results_1 _res = {v___y_531_, v_tag_544_};
return _res;
}
}
else
{
lean_dec_ref(v___y_520_);
v___y_437_ = v___y_512_;
v___y_438_ = v___y_513_;
v___y_439_ = v___y_514_;
v___y_440_ = v___y_515_;
v___y_441_ = v___y_516_;
v___y_442_ = v___y_519_;
v___y_443_ = v___y_518_;
v___y_444_ = v___y_521_;
v___y_445_ = v___y_523_;
v___y_446_ = v___y_522_;
v___y_447_ = v___y_524_;
v___y_448_ = v___y_527_;
goto v___jp_436_;
}
}
v___jp_545_:
{
lean_object* v_config_557_; uint8_t v_inlineDefs_558_; 
v_config_557_ = lean_ctor_get(v___y_550_, 1);
v_inlineDefs_558_ = lean_ctor_get_uint8(v_config_557_, 3);
if (v_inlineDefs_558_ == 0)
{
lean_object* v___x_559_; uint8_t v_tag_560_; 
lean_dec_ref(v_args_548_);
lean_dec(v_us_547_);
lean_dec(v_declName_546_);
v___x_559_ = lean_box(0);
v_tag_560_ = 0;
struct lean_results_1 _res = {v___x_559_, v_tag_560_};
return _res;
}
else
{
uint8_t v_inlinePartial_561_; lean_object* v___y_562_; uint8_t v___y_563_; 
v_inlinePartial_561_ = lean_ctor_get_uint8(v_config_557_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v___y_553_);
v___y_562_ = _res.v0;
v___y_563_ = _res.v1;
}
if (v___y_563_ == 0)
{
uint8_t v___x_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
v___x_564_ = lean_unbox(v___y_562_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_546_, v___x_564_, v___y_555_, v___y_556_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
if (lean_obj_tag(v___y_565_) == 1)
{
lean_object* v_val_567_; uint8_t v___x_568_; uint8_t v___x_569_; 
v_val_567_ = lean_ctor_get(v___y_565_, 0);
lean_inc(v_val_567_);
lean_dec_ref_known(v___y_565_, 1);
v___x_568_ = lean_unbox(v___y_562_);
lean_dec(v___y_562_);
v___x_569_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_568_);
if (v___x_569_ == 0)
{
lean_object* v_value_570_; 
v_value_570_ = lean_ctor_get(v_val_567_, 1);
if (lean_ptr_tag(v_value_570_) == 0)
{
lean_object* v_toSignature_571_; uint8_t v_recursive_572_; lean_object* v_code_573_; uint8_t v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___f_578_; 
v_toSignature_571_ = lean_ctor_get(v_val_567_, 0);
lean_inc_ref(v_toSignature_571_);
v_recursive_572_ = lean_ctor_get_uint8(v_val_567_, sizeof(void*)*3);
v_code_573_ = lean_ctor_get(v_value_570_, 0);
lean_inc_ref_n(v_code_573_, 2);
v___x_574_ = l_Lean_Compiler_LCNF_Decl_inlineIfReduceAttr___redArg(v_val_567_);
v___x_575_ = lean_box(v___x_574_);
v___x_576_ = lean_box(v_mustInline_415_);
v___x_577_ = lean_box(v_inlineDefs_558_);
lean_inc(v_val_567_);
v___f_578_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___lam__0___boxed), 14, 5);
lean_closure_set(v___f_578_, 0, v_val_567_);
lean_closure_set(v___f_578_, 1, v___x_575_);
lean_closure_set(v___f_578_, 2, v_code_573_);
lean_closure_set(v___f_578_, 3, v___x_576_);
lean_closure_set(v___f_578_, 4, v___x_577_);
if (v___x_574_ == 0)
{
if (v_recursive_572_ == 0)
{
lean_object* v___x_579_; 
v___x_579_ = lean_box(0);
v___y_512_ = v___y_556_;
v___y_513_ = v___y_554_;
v___y_514_ = v_code_573_;
v___y_515_ = v_val_567_;
v___y_516_ = v_us_547_;
v___y_517_ = v_inlinePartial_561_;
v___y_518_ = v_toSignature_571_;
v___y_519_ = v___x_574_;
v___y_520_ = v___f_578_;
v___y_521_ = v___x_569_;
v___y_522_ = v_recursive_572_;
v___y_523_ = v___y_551_;
v___y_524_ = v_args_548_;
v___y_525_ = v___y_552_;
v___y_526_ = v___y_553_;
v___y_527_ = v___x_579_;
v___y_528_ = v_mustInline_549_;
v___y_529_ = v___y_550_;
v___y_530_ = v___y_555_;
goto v___jp_511_;
}
else
{
lean_dec_ref(v___f_578_);
lean_dec_ref(v_code_573_);
lean_dec_ref(v_toSignature_571_);
lean_dec(v_val_567_);
lean_dec_ref(v_args_548_);
lean_dec(v_us_547_);
goto v___jp_412_;
}
}
else
{
lean_object* v___x_580_; 
v___x_580_ = lean_box(0);
v___y_512_ = v___y_556_;
v___y_513_ = v___y_554_;
v___y_514_ = v_code_573_;
v___y_515_ = v_val_567_;
v___y_516_ = v_us_547_;
v___y_517_ = v_inlinePartial_561_;
v___y_518_ = v_toSignature_571_;
v___y_519_ = v___x_574_;
v___y_520_ = v___f_578_;
v___y_521_ = v___x_569_;
v___y_522_ = v_recursive_572_;
v___y_523_ = v___y_551_;
v___y_524_ = v_args_548_;
v___y_525_ = v___y_552_;
v___y_526_ = v___y_553_;
v___y_527_ = v___x_580_;
v___y_528_ = v_mustInline_549_;
v___y_529_ = v___y_550_;
v___y_530_ = v___y_555_;
goto v___jp_511_;
}
}
else
{
lean_object* v___x_581_; uint8_t v_tag_582_; 
lean_dec(v_val_567_);
lean_dec_ref(v_args_548_);
lean_dec(v_us_547_);
v___x_581_ = lean_box(0);
v_tag_582_ = 0;
struct lean_results_1 _res = {v___x_581_, v_tag_582_};
return _res;
}
}
else
{
lean_dec(v_val_567_);
lean_dec_ref(v_args_548_);
lean_dec(v_us_547_);
goto v___jp_409_;
}
}
else
{
lean_dec(v___y_565_);
lean_dec(v___y_562_);
lean_dec_ref(v_args_548_);
lean_dec(v_us_547_);
goto v___jp_409_;
}
}
else
{
uint8_t v_tag_583_; 
lean_dec(v___y_562_);
lean_dec_ref(v_args_548_);
lean_dec(v_us_547_);
v_tag_583_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_583_};
return _res;
}
}
else
{
uint8_t v_tag_584_; 
lean_dec_ref(v_args_548_);
lean_dec(v_us_547_);
lean_dec(v_declName_546_);
v_tag_584_ = 1;
struct lean_results_1 _res = {v___y_562_, v_tag_584_};
return _res;
}
}
}
v___jp_585_:
{
lean_object* v___y_595_; uint8_t v___y_596_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg(v___y_590_);
v___y_595_ = _res.v0;
v___y_596_ = _res.v1;
}
if (v___y_596_ == 0)
{
lean_object* v___x_597_; lean_object* v_subst_598_; lean_object* v_used_599_; lean_object* v_binderRenaming_600_; lean_object* v_funDeclInfoMap_601_; uint8_t v_simplified_602_; lean_object* v_visited_603_; lean_object* v_inline_604_; lean_object* v_inlineLocal_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_623_; 
lean_dec(v___y_595_);
v___x_597_ = lean_st_ref_take(v___y_590_);
v_subst_598_ = lean_ctor_get(v___x_597_, 0);
v_used_599_ = lean_ctor_get(v___x_597_, 1);
v_binderRenaming_600_ = lean_ctor_get(v___x_597_, 2);
v_funDeclInfoMap_601_ = lean_ctor_get(v___x_597_, 3);
v_simplified_602_ = lean_ctor_get_uint8(v___x_597_, sizeof(void*)*7);
v_visited_603_ = lean_ctor_get(v___x_597_, 4);
v_inline_604_ = lean_ctor_get(v___x_597_, 5);
v_inlineLocal_605_ = lean_ctor_get(v___x_597_, 6);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_623_ == 0)
{
v___x_607_ = v___x_597_;
v_isShared_608_ = v_isSharedCheck_623_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_inlineLocal_605_);
lean_inc(v_inline_604_);
lean_inc(v_visited_603_);
lean_inc(v_funDeclInfoMap_601_);
lean_inc(v_binderRenaming_600_);
lean_inc(v_used_599_);
lean_inc(v_subst_598_);
lean_dec(v___x_597_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_623_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_612_; 
v___x_609_ = lean_unsigned_to_nat(1u);
v___x_610_ = lean_nat_add(v_inlineLocal_605_, v___x_609_);
lean_dec(v_inlineLocal_605_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 6, v___x_610_);
v___x_612_ = v___x_607_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_subst_598_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_used_599_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v_binderRenaming_600_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v_funDeclInfoMap_601_);
lean_ctor_set(v_reuseFailAlloc_622_, 4, v_visited_603_);
lean_ctor_set(v_reuseFailAlloc_622_, 5, v_inline_604_);
lean_ctor_set(v_reuseFailAlloc_622_, 6, v___x_610_);
lean_ctor_set_uint8(v_reuseFailAlloc_622_, sizeof(void*)*7, v_simplified_602_);
v___x_612_ = v_reuseFailAlloc_622_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
lean_object* v___x_613_; lean_object* v___y_614_; uint8_t v___y_615_; 
v___x_613_ = lean_st_ref_put(v___y_590_, v___x_612_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v___y_592_, v___y_588_, v___y_587_, v___y_586_, v___y_594_);
v___y_614_ = _res.v0;
v___y_615_ = _res.v1;
}
if (v___y_615_ == 0)
{
lean_object* v_params_616_; lean_object* v_value_617_; lean_object* v___x_618_; lean_object* v___x_619_; uint8_t v_tag_620_; 
v_params_616_ = lean_ctor_get(v___y_591_, 2);
lean_inc_ref(v_params_616_);
v_value_617_ = lean_ctor_get(v___y_591_, 4);
lean_inc_ref(v_value_617_);
lean_dec_ref(v___y_591_);
v___x_618_ = lean_alloc_ctor(0, 4, 3);
lean_ctor_set(v___x_618_, 0, v_params_616_);
lean_ctor_set(v___x_618_, 1, v_value_617_);
lean_ctor_set(v___x_618_, 2, v___y_614_);
lean_ctor_set(v___x_618_, 3, v___y_593_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*4, v___y_589_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*4 + 1, v_mustInline_415_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*4 + 2, v_mustInline_415_);
v___x_619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
v_tag_620_ = 0;
struct lean_results_1 _res = {v___x_619_, v_tag_620_};
return _res;
}
else
{
uint8_t v_tag_621_; 
lean_dec_ref(v___y_593_);
lean_dec_ref(v___y_591_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_614_, v_tag_621_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_624_; 
lean_dec_ref(v___y_593_);
lean_dec(v___y_592_);
lean_dec_ref(v___y_591_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_595_, v_tag_624_};
return _res;
}
}
v___jp_625_:
{
uint8_t v___x_635_; lean_object* v___y_636_; uint8_t v___y_637_; 
v___x_635_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(v___y_630_, v___y_629_, v___y_628_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
if (v___y_633_ == 0)
{
uint8_t v___x_638_; 
v___x_638_ = lean_unbox(v___y_636_);
lean_dec(v___y_636_);
if (v___x_638_ == 0)
{
lean_object* v___x_639_; uint8_t v_tag_640_; 
lean_dec_ref(v___y_632_);
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
v___x_639_ = lean_box(0);
v_tag_640_ = 0;
struct lean_results_1 _res = {v___x_639_, v_tag_640_};
return _res;
}
else
{
v___y_586_ = v___y_627_;
v___y_587_ = v___y_626_;
v___y_588_ = v___y_628_;
v___y_589_ = v___x_635_;
v___y_590_ = v___y_629_;
v___y_591_ = v___y_630_;
v___y_592_ = v___y_631_;
v___y_593_ = v___y_632_;
v___y_594_ = v___y_634_;
goto v___jp_585_;
}
}
else
{
lean_dec(v___y_636_);
v___y_586_ = v___y_627_;
v___y_587_ = v___y_626_;
v___y_588_ = v___y_628_;
v___y_589_ = v___x_635_;
v___y_590_ = v___y_629_;
v___y_591_ = v___y_630_;
v___y_592_ = v___y_631_;
v___y_593_ = v___y_632_;
v___y_594_ = v___y_634_;
goto v___jp_585_;
}
}
else
{
uint8_t v_tag_641_; 
lean_dec_ref(v___y_632_);
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
v_tag_641_ = 1;
struct lean_results_1 _res = {v___y_636_, v_tag_641_};
return _res;
}
}
v___jp_642_:
{
uint8_t v___x_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
v___x_651_ = 0;
lean_inc(v_fvarId_643_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findFunDecl_x27_x3f___redArg(v___x_651_, v_fvarId_643_, v___y_648_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
if (v___y_653_ == 0)
{
if (lean_obj_tag(v___y_652_) == 1)
{
if (v_mustInline_645_ == 0)
{
lean_object* v_val_654_; lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v_val_654_ = lean_ctor_get(v___y_652_, 0);
lean_inc(v_val_654_);
lean_dec_ref_known(v___y_652_, 1);
v___x_655_ = lean_unsigned_to_nat(0u);
v___x_656_ = lean_array_get_size(v_args_644_);
v___x_657_ = lean_nat_dec_lt(v___x_655_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; uint8_t v_tag_659_; 
lean_dec(v_val_654_);
lean_dec_ref(v_args_644_);
lean_dec(v_fvarId_643_);
v___x_658_ = lean_box(0);
v_tag_659_ = 0;
struct lean_results_1 _res = {v___x_658_, v_tag_659_};
return _res;
}
else
{
v___y_626_ = v___y_648_;
v___y_627_ = v___y_649_;
v___y_628_ = v___y_647_;
v___y_629_ = v___y_646_;
v___y_630_ = v_val_654_;
v___y_631_ = v_fvarId_643_;
v___y_632_ = v_args_644_;
v___y_633_ = v_mustInline_645_;
v___y_634_ = v___y_650_;
goto v___jp_625_;
}
}
else
{
lean_object* v_val_660_; 
v_val_660_ = lean_ctor_get(v___y_652_, 0);
lean_inc(v_val_660_);
lean_dec_ref_known(v___y_652_, 1);
v___y_626_ = v___y_648_;
v___y_627_ = v___y_649_;
v___y_628_ = v___y_647_;
v___y_629_ = v___y_646_;
v___y_630_ = v_val_660_;
v___y_631_ = v_fvarId_643_;
v___y_632_ = v_args_644_;
v___y_633_ = v_mustInline_645_;
v___y_634_ = v___y_650_;
goto v___jp_625_;
}
}
else
{
lean_object* v___x_661_; uint8_t v_tag_662_; 
lean_dec(v___y_652_);
lean_dec_ref(v_args_644_);
lean_dec(v_fvarId_643_);
v___x_661_ = lean_box(0);
v_tag_662_ = 0;
struct lean_results_1 _res = {v___x_661_, v_tag_662_};
return _res;
}
}
else
{
uint8_t v_tag_663_; 
lean_dec_ref(v_args_644_);
lean_dec(v_fvarId_643_);
v_tag_663_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_663_};
return _res;
}
}
v___jp_664_:
{
if (lean_obj_tag(v_e_665_) == 3)
{
lean_object* v_declName_674_; lean_object* v_us_675_; lean_object* v_args_676_; 
v_declName_674_ = lean_ctor_get(v_e_665_, 0);
lean_inc(v_declName_674_);
v_us_675_ = lean_ctor_get(v_e_665_, 1);
lean_inc(v_us_675_);
v_args_676_ = lean_ctor_get(v_e_665_, 2);
lean_inc_ref(v_args_676_);
lean_dec_ref_known(v_e_665_, 3);
v_declName_546_ = v_declName_674_;
v_us_547_ = v_us_675_;
v_args_548_ = v_args_676_;
v_mustInline_549_ = v_mustInline_666_;
v___y_550_ = v___y_667_;
v___y_551_ = v___y_668_;
v___y_552_ = v___y_669_;
v___y_553_ = v___y_670_;
v___y_554_ = v___y_671_;
v___y_555_ = v___y_672_;
v___y_556_ = v___y_673_;
goto v___jp_545_;
}
else
{
if (lean_obj_tag(v_e_665_) == 4)
{
lean_object* v_fvarId_677_; lean_object* v_args_678_; 
v_fvarId_677_ = lean_ctor_get(v_e_665_, 0);
lean_inc(v_fvarId_677_);
v_args_678_ = lean_ctor_get(v_e_665_, 1);
lean_inc_ref(v_args_678_);
lean_dec_ref_known(v_e_665_, 2);
v_fvarId_643_ = v_fvarId_677_;
v_args_644_ = v_args_678_;
v_mustInline_645_ = v_mustInline_666_;
v___y_646_ = v___y_668_;
v___y_647_ = v___y_670_;
v___y_648_ = v___y_671_;
v___y_649_ = v___y_672_;
v___y_650_ = v___y_673_;
goto v___jp_642_;
}
else
{
lean_object* v___x_679_; uint8_t v_tag_680_; 
lean_dec(v_e_665_);
v___x_679_ = lean_box(0);
v_tag_680_ = 0;
struct lean_results_1 _res = {v___x_679_, v_tag_680_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f___boxed(lean_object* v_e_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v_res_758_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineCandidate_x3f(v_e_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
lean_dec(v_a_756_);
lean_dec_ref(v_a_755_);
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
lean_dec_ref(v_a_752_);
lean_dec(v_a_751_);
lean_dec_ref(v_a_750_);
return v_res_758_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_841_; uint8_t v___x_842_; lean_object* v___x_843_; 
v___x_841_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_));
v___x_842_ = 0;
v___x_843_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn___closed__33_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_841_, v___x_842_, v___x_843_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2____boxed(lean_object* v_a_846_){
_start:
{
lean_object* v_res_847_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2_();
v_res_847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_847_, 0, _res.v0);
}
return v_res_847_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_Simp_InlineCandidate_0__Lean_Compiler_LCNF_Simp_initFn_00___x40_Lean_Compiler_LCNF_Simp_InlineCandidate_1449551352____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_InlineCandidate(builtin);
}
#ifdef __cplusplus
}
#endif
