// Lean compiler output
// Module: Lean.Compiler.LCNF.ExpandResetReuse
// Imports: public import Lean.Compiler.LCNF.PassManager import Init.While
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(uint8_t, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2_value;
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Compiler.LCNF.ExpandResetReuse"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.eraseProjIncFor"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 124, .m_capacity = 124, .m_length = 123, .m_data = "assertion violation: n > 0\n      -- The projection can dominate a guard with the increment only on the reset branch.\n      "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__3_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__0(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.remapSets"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.partitionSelfSets"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unused"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 23, 1, 196, 228, 87, 228, 117)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tobj"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(25, 168, 138, 20, 203, 141, 233, 12)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__3_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "reuseFailAlloc"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 58, 180, 100, 190, 122, 70, 27)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "reusejp"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 245, 4, 252, 178, 144, 44, 230)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__2_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "assertion violation: n == 1 -- n must be one since `resetToken := reset ...`\n      "};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.processResetCont"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "isShared"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(230, 21, 27, 150, 131, 176, 68, 226)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "resetjp"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(189, 44, 28, 106, 212, 154, 129, 104)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "isSharedCheck"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 46, 40, 117, 142, 84, 34, 112)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_expandResetReuse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "expandResetReuse"};
static const lean_object* l_Lean_Compiler_LCNF_expandResetReuse___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_expandResetReuse___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_expandResetReuse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_expandResetReuse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 183, 62, 154, 7, 128, 85, 195)}};
static const lean_object* l_Lean_Compiler_LCNF_expandResetReuse___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_expandResetReuse___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_expandResetReuse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_expandResetReuse___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_expandResetReuse___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_expandResetReuse___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_expandResetReuse___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_expandResetReuse;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_expandResetReuse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(218, 164, 249, 156, 95, 195, 57, 65)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ExpandResetReuse"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(39, 11, 111, 203, 109, 196, 117, 65)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(154, 243, 191, 84, 138, 53, 176, 74)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(59, 105, 247, 180, 77, 138, 39, 85)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(125, 100, 40, 107, 220, 34, 211, 1)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 232, 133, 20, 223, 27, 247, 220)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(229, 148, 15, 20, 202, 87, 70, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(88, 233, 102, 190, 62, 169, 58, 201)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(209, 94, 182, 88, 148, 161, 255, 83)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(223, 115, 201, 67, 31, 121, 57, 98)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(82, 228, 72, 63, 210, 236, 125, 229)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 64, 204, 59, 236, 250, 223, 228)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_instMonadEIO___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3(void){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = l_Array_instInhabited___redArg();
return v___x_4_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(lean_object* v_msg_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v_toApplicative_13_; lean_object* v___x_15_; uint8_t v_isShared_16_; uint8_t v_isSharedCheck_49_; 
v___x_11_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0);
v___x_12_ = l_StateRefT_x27_instMonad___redArg(v___x_11_);
v_toApplicative_13_ = lean_ctor_get(v___x_12_, 0);
v_isSharedCheck_49_ = !lean_is_exclusive(v___x_12_);
if (v_isSharedCheck_49_ == 0)
{
lean_object* v_unused_50_; 
v_unused_50_ = lean_ctor_get(v___x_12_, 1);
lean_dec(v_unused_50_);
v___x_15_ = v___x_12_;
v_isShared_16_ = v_isSharedCheck_49_;
goto v_resetjp_14_;
}
else
{
lean_inc(v_toApplicative_13_);
lean_dec(v___x_12_);
v___x_15_ = lean_box(0);
v_isShared_16_ = v_isSharedCheck_49_;
goto v_resetjp_14_;
}
v_resetjp_14_:
{
lean_object* v_toFunctor_17_; lean_object* v_toSeq_18_; lean_object* v_toSeqLeft_19_; lean_object* v_toSeqRight_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_47_; 
v_toFunctor_17_ = lean_ctor_get(v_toApplicative_13_, 0);
v_toSeq_18_ = lean_ctor_get(v_toApplicative_13_, 2);
v_toSeqLeft_19_ = lean_ctor_get(v_toApplicative_13_, 3);
v_toSeqRight_20_ = lean_ctor_get(v_toApplicative_13_, 4);
v_isSharedCheck_47_ = !lean_is_exclusive(v_toApplicative_13_);
if (v_isSharedCheck_47_ == 0)
{
lean_object* v_unused_48_; 
v_unused_48_ = lean_ctor_get(v_toApplicative_13_, 1);
lean_dec(v_unused_48_);
v___x_22_ = v_toApplicative_13_;
v_isShared_23_ = v_isSharedCheck_47_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_toSeqRight_20_);
lean_inc(v_toSeqLeft_19_);
lean_inc(v_toSeq_18_);
lean_inc(v_toFunctor_17_);
lean_dec(v_toApplicative_13_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_47_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___f_24_; lean_object* v___f_25_; lean_object* v___f_26_; lean_object* v___f_27_; lean_object* v___x_28_; lean_object* v___f_29_; lean_object* v___f_30_; lean_object* v___f_31_; lean_object* v___x_33_; 
v___f_24_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1));
v___f_25_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2));
lean_inc_ref(v_toFunctor_17_);
v___f_26_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_26_, 0, v_toFunctor_17_);
v___f_27_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_27_, 0, v_toFunctor_17_);
v___x_28_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_28_, 0, v___f_26_);
lean_ctor_set(v___x_28_, 1, v___f_27_);
v___f_29_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_29_, 0, v_toSeqRight_20_);
v___f_30_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_30_, 0, v_toSeqLeft_19_);
v___f_31_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_31_, 0, v_toSeq_18_);
if (v_isShared_23_ == 0)
{
lean_ctor_set(v___x_22_, 4, v___f_29_);
lean_ctor_set(v___x_22_, 3, v___f_30_);
lean_ctor_set(v___x_22_, 2, v___f_31_);
lean_ctor_set(v___x_22_, 1, v___f_24_);
lean_ctor_set(v___x_22_, 0, v___x_28_);
v___x_33_ = v___x_22_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v___f_24_);
lean_ctor_set(v_reuseFailAlloc_46_, 2, v___f_31_);
lean_ctor_set(v_reuseFailAlloc_46_, 3, v___f_30_);
lean_ctor_set(v_reuseFailAlloc_46_, 4, v___f_29_);
v___x_33_ = v_reuseFailAlloc_46_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
lean_object* v___x_35_; 
if (v_isShared_16_ == 0)
{
lean_ctor_set(v___x_15_, 1, v___f_25_);
lean_ctor_set(v___x_15_, 0, v___x_33_);
v___x_35_ = v___x_15_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v___x_33_);
lean_ctor_set(v_reuseFailAlloc_45_, 1, v___f_25_);
v___x_35_ = v_reuseFailAlloc_45_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___f_42_; lean_object* v___x_2239__overap_43_; lean_object* v___x_44_; 
v___x_36_ = l_StateRefT_x27_instMonad___redArg(v___x_35_);
v___x_37_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3);
v___x_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
lean_ctor_set(v___x_38_, 1, v___x_37_);
v___x_39_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_37_);
lean_ctor_set(v___x_39_, 1, v___x_38_);
v___x_40_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_40_, 0, v___x_39_);
v___x_41_ = l_instInhabitedOfMonad___redArg(v___x_36_, v___x_40_);
v___f_42_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_42_, 0, v___x_41_);
v___x_2239__overap_43_ = lean_panic_fn_borrowed(v___f_42_, v_msg_5_);
lean_dec_ref(v___f_42_);
lean_inc(v___y_9_);
lean_inc_ref(v___y_8_);
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
v___x_44_ = lean_apply_5(v___x_2239__overap_43_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_44_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_44_);
lean_dec_ref(v___x_44_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___boxed(lean_object* v_msg_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(v_msg_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__1(lean_object* v_fst_58_, lean_object* v_fst_59_, lean_object* v___x_60_, lean_object* v_snd_61_, lean_object* v_fvarId_62_, lean_object* v_binderName_63_, lean_object* v_type_64_, lean_object* v_i_65_, lean_object* v_var_66_, lean_object* v_h_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; uint8_t v_tag_78_; 
v___x_73_ = lean_array_pop(v_fst_58_);
v___x_74_ = lean_array_push(v_fst_59_, v___x_60_);
v___x_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v_snd_61_);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_73_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
v___x_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
v_tag_78_ = 0;
struct lean_results_1 _res = {v___x_77_, v_tag_78_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__1___boxed(lean_object* v_fst_79_, lean_object* v_fst_80_, lean_object* v___x_81_, lean_object* v_snd_82_, lean_object* v_fvarId_83_, lean_object* v_binderName_84_, lean_object* v_type_85_, lean_object* v_i_86_, lean_object* v_var_87_, lean_object* v_h_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__1(v_fst_79_, v_fst_80_, v___x_81_, v_snd_82_, v_fvarId_83_, v_binderName_84_, v_type_85_, v_i_86_, v_var_87_, v_h_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v_var_87_);
lean_dec(v_i_86_);
lean_dec_ref(v_type_85_);
lean_dec(v_binderName_84_);
lean_dec(v_fvarId_83_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(lean_object* v_fst_95_, lean_object* v_snd_96_, lean_object* v_fst_97_, lean_object* v_x_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v_tag_107_; 
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v_fst_95_);
lean_ctor_set(v___x_104_, 1, v_snd_96_);
v___x_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_105_, 0, v_fst_97_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
v___x_106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v_tag_107_ = 0;
struct lean_results_1 _res = {v___x_106_, v_tag_107_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0___boxed(lean_object* v_fst_108_, lean_object* v_snd_109_, lean_object* v_fst_110_, lean_object* v_x_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v_res_117_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_108_, v_snd_109_, v_fst_110_, v_x_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
v_res_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_117_, 0, _res.v0);
}
lean_dec(v___y_115_);
lean_dec_ref(v___y_114_);
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
lean_dec_ref(v_x_111_);
return v_res_117_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__2(lean_object* v_fst_118_, lean_object* v_snd_119_, lean_object* v_fst_120_, lean_object* v_x_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v_tag_130_; 
v___x_127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_127_, 0, v_fst_118_);
lean_ctor_set(v___x_127_, 1, v_snd_119_);
v___x_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_128_, 0, v_fst_120_);
lean_ctor_set(v___x_128_, 1, v___x_127_);
v___x_129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__2___boxed(lean_object* v_fst_131_, lean_object* v_snd_132_, lean_object* v_fst_133_, lean_object* v_x_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__2(v_fst_131_, v_snd_132_, v_fst_133_, v_x_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v_x_134_);
return v_res_140_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
return v___x_141_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_145_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__3));
v___x_146_ = lean_unsigned_to_nat(6u);
v___x_147_ = lean_unsigned_to_nat(89u);
v___x_148_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2));
v___x_149_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_150_ = l_mkPanicMessageWithDecl(v___x_149_, v___x_148_, v___x_147_, v___x_146_, v___x_145_);
return v___x_150_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(lean_object* v_targetId_151_, lean_object* v_a_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
lean_object* v___y_159_; lean_object* v_snd_168_; lean_object* v_fst_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_319_; 
v_snd_168_ = lean_ctor_get(v_a_152_, 1);
v_fst_169_ = lean_ctor_get(v_a_152_, 0);
v_isSharedCheck_319_ = !lean_is_exclusive(v_a_152_);
if (v_isSharedCheck_319_ == 0)
{
v___x_171_ = v_a_152_;
v_isShared_172_ = v_isSharedCheck_319_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_snd_168_);
lean_inc(v_fst_169_);
lean_dec(v_a_152_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_319_;
goto v_resetjp_170_;
}
v___jp_158_:
{
if (lean_ptr_tag(v___y_159_) == 0)
{
lean_object* v_a_160_; 
v_a_160_ = lean_ctor_get(v___y_159_, 0);
lean_inc(v_a_160_);
lean_dec_ref_known(v___y_159_, 1);
if (lean_obj_tag(v_a_160_) == 0)
{
lean_object* v_a_161_; uint8_t v_tag_162_; 
v_a_161_ = lean_ctor_get(v_a_160_, 0);
lean_inc(v_a_161_);
lean_dec_ref_known(v_a_160_, 1);
v_tag_162_ = 0;
struct lean_results_1 _res = {v_a_161_, v_tag_162_};
return _res;
}
else
{
lean_object* v_a_163_; 
v_a_163_ = lean_ctor_get(v_a_160_, 0);
lean_inc(v_a_163_);
lean_dec_ref_known(v_a_160_, 1);
v_a_152_ = v_a_163_;
goto _start;
}
}
else
{
lean_object* v_a_166_; uint8_t v_tag_167_; 
v_a_166_ = lean_ctor_get(v___y_159_, 0);
lean_inc(v_a_166_);
lean_dec_ref_known(v___y_159_, 1);
v_tag_167_ = 1;
struct lean_results_1 _res = {v_a_166_, v_tag_167_};
return _res;
}
}
v_resetjp_170_:
{
lean_object* v_fst_173_; lean_object* v_snd_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_318_; 
v_fst_173_ = lean_ctor_get(v_snd_168_, 0);
v_snd_174_ = lean_ctor_get(v_snd_168_, 1);
v_isSharedCheck_318_ = !lean_is_exclusive(v_snd_168_);
if (v_isSharedCheck_318_ == 0)
{
v___x_176_ = v_snd_168_;
v_isShared_177_ = v_isSharedCheck_318_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_snd_174_);
lean_inc(v_fst_173_);
lean_dec(v_snd_168_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_318_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_178_ = lean_array_get_size(v_fst_169_);
v___x_179_ = lean_unsigned_to_nat(0u);
v___x_180_ = lean_nat_dec_eq(v___x_178_, v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_181_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0);
v___x_182_ = lean_unsigned_to_nat(1u);
v___x_183_ = lean_nat_sub(v___x_178_, v___x_182_);
v___x_184_ = lean_array_get(v___x_181_, v_fst_169_, v___x_183_);
lean_dec(v___x_183_);
switch(lean_obj_tag(v___x_184_))
{
case 0:
{
lean_object* v_decl_185_; lean_object* v_value_186_; 
v_decl_185_ = lean_ctor_get(v___x_184_, 0);
lean_inc_ref(v_decl_185_);
v_value_186_ = lean_ctor_get(v_decl_185_, 3);
lean_inc(v_value_186_);
switch(lean_obj_tag(v_value_186_))
{
case 8:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_190_; 
lean_dec_ref_known(v_value_186_, 3);
lean_dec_ref(v_decl_185_);
v___x_187_ = lean_array_pop(v_fst_169_);
v___x_188_ = lean_array_push(v_fst_173_, v___x_184_);
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 0, v___x_188_);
v___x_190_ = v___x_176_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_snd_174_);
v___x_190_ = v_reuseFailAlloc_196_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_192_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v___x_190_);
lean_ctor_set(v___x_171_, 0, v___x_187_);
v___x_192_ = v___x_171_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v___x_190_);
v___x_192_ = v_reuseFailAlloc_195_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
v_a_152_ = v___x_192_;
goto _start;
}
}
}
case 7:
{
lean_object* v_fvarId_197_; lean_object* v_binderName_198_; lean_object* v_type_199_; lean_object* v_i_200_; lean_object* v_var_201_; lean_object* v___x_202_; 
lean_del_object(v___x_176_);
lean_del_object(v___x_171_);
v_fvarId_197_ = lean_ctor_get(v_decl_185_, 0);
lean_inc(v_fvarId_197_);
v_binderName_198_ = lean_ctor_get(v_decl_185_, 1);
lean_inc(v_binderName_198_);
v_type_199_ = lean_ctor_get(v_decl_185_, 2);
lean_inc_ref(v_type_199_);
lean_dec_ref(v_decl_185_);
v_i_200_ = lean_ctor_get(v_value_186_, 0);
lean_inc(v_i_200_);
v_var_201_ = lean_ctor_get(v_value_186_, 1);
lean_inc(v_var_201_);
lean_dec_ref_known(v_value_186_, 2);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__1(v_fst_169_, v_fst_173_, v___x_184_, v_snd_174_, v_fvarId_197_, v_binderName_198_, v_type_199_, v_i_200_, v_var_201_, lean_box(0), v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_202_, 0, _res.v0);
}
lean_dec(v_var_201_);
lean_dec(v_i_200_);
lean_dec_ref(v_type_199_);
lean_dec(v_binderName_198_);
lean_dec(v_fvarId_197_);
v___y_159_ = v___x_202_;
goto v___jp_158_;
}
case 6:
{
lean_object* v_fvarId_203_; lean_object* v_binderName_204_; lean_object* v_type_205_; lean_object* v_i_206_; lean_object* v_var_207_; lean_object* v___x_208_; 
lean_del_object(v___x_176_);
lean_del_object(v___x_171_);
v_fvarId_203_ = lean_ctor_get(v_decl_185_, 0);
lean_inc(v_fvarId_203_);
v_binderName_204_ = lean_ctor_get(v_decl_185_, 1);
lean_inc(v_binderName_204_);
v_type_205_ = lean_ctor_get(v_decl_185_, 2);
lean_inc_ref(v_type_205_);
lean_dec_ref(v_decl_185_);
v_i_206_ = lean_ctor_get(v_value_186_, 0);
lean_inc(v_i_206_);
v_var_207_ = lean_ctor_get(v_value_186_, 1);
lean_inc(v_var_207_);
lean_dec_ref_known(v_value_186_, 2);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__1(v_fst_169_, v_fst_173_, v___x_184_, v_snd_174_, v_fvarId_203_, v_binderName_204_, v_type_205_, v_i_206_, v_var_207_, lean_box(0), v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_208_, 0, _res.v0);
}
lean_dec(v_var_207_);
lean_dec(v_i_206_);
lean_dec_ref(v_type_205_);
lean_dec(v_binderName_204_);
lean_dec(v_fvarId_203_);
v___y_159_ = v___x_208_;
goto v___jp_158_;
}
default: 
{
lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_227_; 
lean_del_object(v___x_176_);
lean_del_object(v___x_171_);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_184_);
if (v_isSharedCheck_227_ == 0)
{
lean_object* v_unused_228_; 
v_unused_228_ = lean_ctor_get(v___x_184_, 0);
lean_dec(v_unused_228_);
v___x_210_ = v___x_184_;
v_isShared_211_ = v_isSharedCheck_227_;
goto v_resetjp_209_;
}
else
{
lean_dec(v___x_184_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_227_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v_fvarId_212_; lean_object* v_binderName_213_; lean_object* v_type_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_225_; 
v_fvarId_212_ = lean_ctor_get(v_decl_185_, 0);
v_binderName_213_ = lean_ctor_get(v_decl_185_, 1);
v_type_214_ = lean_ctor_get(v_decl_185_, 2);
v_isSharedCheck_225_ = !lean_is_exclusive(v_decl_185_);
if (v_isSharedCheck_225_ == 0)
{
lean_object* v_unused_226_; 
v_unused_226_ = lean_ctor_get(v_decl_185_, 3);
lean_dec(v_unused_226_);
v___x_216_ = v_decl_185_;
v_isShared_217_ = v_isSharedCheck_225_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_type_214_);
lean_inc(v_binderName_213_);
lean_inc(v_fvarId_212_);
lean_dec(v_decl_185_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_225_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_219_; 
if (v_isShared_217_ == 0)
{
v___x_219_ = v___x_216_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v_fvarId_212_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_binderName_213_);
lean_ctor_set(v_reuseFailAlloc_224_, 2, v_type_214_);
lean_ctor_set(v_reuseFailAlloc_224_, 3, v_value_186_);
v___x_219_ = v_reuseFailAlloc_224_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 0, v___x_219_);
v___x_221_ = v___x_210_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_219_);
v___x_221_ = v_reuseFailAlloc_223_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_222_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_173_, v_snd_174_, v_fst_169_, v___x_221_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_222_, 0, _res.v0);
}
lean_dec_ref(v___x_221_);
v___y_159_ = v___x_222_;
goto v___jp_158_;
}
}
}
}
}
}
}
case 7:
{
lean_object* v_fvarId_229_; lean_object* v_n_230_; uint8_t v_check_231_; uint8_t v_persistent_232_; uint8_t v___x_233_; 
v_fvarId_229_ = lean_ctor_get(v___x_184_, 0);
v_n_230_ = lean_ctor_get(v___x_184_, 1);
v_check_231_ = lean_ctor_get_uint8(v___x_184_, sizeof(void*)*2);
v_persistent_232_ = lean_ctor_get_uint8(v___x_184_, sizeof(void*)*2 + 1);
v___x_233_ = lean_nat_dec_lt(v___x_179_, v_n_230_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___x_235_; 
lean_dec_ref_known(v___x_184_, 2);
lean_del_object(v___x_176_);
lean_dec(v_snd_174_);
lean_dec(v_fst_173_);
lean_del_object(v___x_171_);
lean_dec(v_fst_169_);
v___x_234_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(v___x_234_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_235_, 0, _res.v0);
}
v___y_159_ = v___x_235_;
goto v___jp_158_;
}
else
{
lean_object* v___x_236_; uint8_t v___x_237_; lean_object* v___y_238_; uint8_t v___y_239_; 
v___x_236_ = lean_box(0);
v___x_237_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_237_, v_fvarId_229_, v___y_154_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
if (lean_obj_tag(v___y_238_) == 1)
{
lean_object* v_val_240_; 
v_val_240_ = lean_ctor_get(v___y_238_, 0);
lean_inc(v_val_240_);
if (lean_obj_tag(v_val_240_) == 6)
{
lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_305_; 
v_isSharedCheck_305_ = !lean_is_exclusive(v___y_238_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; 
v_unused_306_ = lean_ctor_get(v___y_238_, 0);
lean_dec(v_unused_306_);
v___x_242_ = v___y_238_;
v_isShared_243_ = v_isSharedCheck_305_;
goto v_resetjp_241_;
}
else
{
lean_dec(v___y_238_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_305_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v_i_244_; lean_object* v_var_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_304_; 
v_i_244_ = lean_ctor_get(v_val_240_, 0);
v_var_245_ = lean_ctor_get(v_val_240_, 1);
v_isSharedCheck_304_ = !lean_is_exclusive(v_val_240_);
if (v_isSharedCheck_304_ == 0)
{
v___x_247_ = v_val_240_;
v_isShared_248_ = v_isSharedCheck_304_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_var_245_);
lean_inc(v_i_244_);
lean_dec(v_val_240_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_304_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
uint8_t v___x_249_; 
v___x_249_ = l_Lean_instBEqFVarId_beq(v_targetId_151_, v_var_245_);
lean_dec(v_var_245_);
if (v___x_249_ == 0)
{
lean_object* v___x_251_; 
lean_del_object(v___x_247_);
lean_dec(v_i_244_);
lean_del_object(v___x_242_);
lean_dec_ref_known(v___x_184_, 2);
if (v_isShared_177_ == 0)
{
v___x_251_ = v___x_176_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_fst_173_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_snd_174_);
v___x_251_ = v_reuseFailAlloc_256_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
lean_object* v___x_253_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v___x_251_);
v___x_253_ = v___x_171_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_fst_169_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___x_251_);
v___x_253_ = v_reuseFailAlloc_255_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
uint8_t v_tag_254_; 
v_tag_254_ = 0;
struct lean_results_1 _res = {v___x_253_, v_tag_254_};
return _res;
}
}
}
else
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = lean_array_pop(v_fst_169_);
v___x_258_ = lean_array_get_borrowed(v___x_236_, v_snd_174_, v_i_244_);
if (!lean_is_scalar(v___x_258_))
{
lean_object* v___x_295_; lean_object* v___x_297_; 
lean_del_object(v___x_247_);
lean_dec(v_i_244_);
lean_del_object(v___x_242_);
v___x_295_ = lean_array_push(v_fst_173_, v___x_184_);
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 0, v___x_295_);
v___x_297_ = v___x_176_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_295_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v_snd_174_);
v___x_297_ = v_reuseFailAlloc_303_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
lean_object* v___x_299_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v___x_297_);
lean_ctor_set(v___x_171_, 0, v___x_257_);
v___x_299_ = v___x_171_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v___x_297_);
v___x_299_ = v_reuseFailAlloc_302_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
v_a_152_ = v___x_299_;
goto _start;
}
}
}
else
{
lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_292_; 
lean_inc(v_n_230_);
lean_inc(v_fvarId_229_);
v_isSharedCheck_292_ = !lean_is_exclusive(v___x_184_);
if (v_isSharedCheck_292_ == 0)
{
lean_object* v_unused_293_; lean_object* v_unused_294_; 
v_unused_293_ = lean_ctor_get(v___x_184_, 1);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v___x_184_, 0);
lean_dec(v_unused_294_);
v___x_260_ = v___x_184_;
v_isShared_261_ = v_isSharedCheck_292_;
goto v_resetjp_259_;
}
else
{
lean_dec(v___x_184_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_292_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_265_; 
v___x_262_ = lean_box(v_check_231_);
v___x_263_ = lean_box(v_persistent_232_);
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 1, v___x_263_);
lean_ctor_set(v___x_176_, 0, v___x_262_);
v___x_265_ = v___x_176_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_262_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v___x_263_);
v___x_265_ = v_reuseFailAlloc_291_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_267_; 
lean_inc(v_fvarId_229_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v___x_265_);
lean_ctor_set(v___x_171_, 0, v_fvarId_229_);
v___x_267_ = v___x_171_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_fvarId_229_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v___x_265_);
v___x_267_ = v_reuseFailAlloc_290_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_269_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 0, v___x_267_);
v___x_269_ = v___x_242_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_289_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_270_ = lean_array_set(v_snd_174_, v_i_244_, v___x_269_);
lean_dec(v_i_244_);
v___x_271_ = lean_nat_dec_lt(v___x_182_, v_n_230_);
if (v___x_271_ == 0)
{
lean_object* v___x_273_; 
lean_del_object(v___x_260_);
lean_dec(v_n_230_);
lean_dec(v_fvarId_229_);
if (v_isShared_248_ == 0)
{
lean_ctor_set_tag(v___x_247_, 0);
lean_ctor_set(v___x_247_, 1, v___x_270_);
lean_ctor_set(v___x_247_, 0, v_fst_173_);
v___x_273_ = v___x_247_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v_fst_173_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v___x_270_);
v___x_273_ = v_reuseFailAlloc_277_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_274_; 
v___x_274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_274_, 0, v___x_257_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
v_a_152_ = v___x_274_;
goto _start;
}
}
else
{
lean_object* v___x_278_; lean_object* v___x_280_; 
v___x_278_ = lean_nat_sub(v_n_230_, v___x_182_);
lean_dec(v_n_230_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 1, v___x_278_);
v___x_280_ = v___x_260_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(7, 2, 2);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v_fvarId_229_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v___x_278_);
lean_ctor_set_uint8(v_reuseFailAlloc_288_, sizeof(void*)*2, v_check_231_);
lean_ctor_set_uint8(v_reuseFailAlloc_288_, sizeof(void*)*2 + 1, v_persistent_232_);
v___x_280_ = v_reuseFailAlloc_288_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_281_ = lean_array_push(v_fst_173_, v___x_280_);
if (v_isShared_248_ == 0)
{
lean_ctor_set_tag(v___x_247_, 0);
lean_ctor_set(v___x_247_, 1, v___x_270_);
lean_ctor_set(v___x_247_, 0, v___x_281_);
v___x_283_ = v___x_247_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v___x_270_);
v___x_283_ = v_reuseFailAlloc_287_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v___x_284_; 
v___x_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_284_, 0, v___x_257_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
v_a_152_ = v___x_284_;
goto _start;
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
else
{
lean_object* v___x_307_; 
lean_dec(v_val_240_);
lean_dec_ref_known(v___x_184_, 2);
lean_del_object(v___x_176_);
lean_del_object(v___x_171_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__2(v_fst_173_, v_snd_174_, v_fst_169_, v___y_238_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_307_, 0, _res.v0);
}
lean_dec_ref_known(v___y_238_, 1);
v___y_159_ = v___x_307_;
goto v___jp_158_;
}
}
else
{
lean_object* v___x_308_; 
lean_dec_ref_known(v___x_184_, 2);
lean_del_object(v___x_176_);
lean_del_object(v___x_171_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__2(v_fst_173_, v_snd_174_, v_fst_169_, v___y_238_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_308_, 0, _res.v0);
}
lean_dec(v___y_238_);
v___y_159_ = v___x_308_;
goto v___jp_158_;
}
}
else
{
uint8_t v_tag_309_; 
lean_dec_ref_known(v___x_184_, 2);
lean_del_object(v___x_176_);
lean_dec(v_snd_174_);
lean_dec(v_fst_173_);
lean_del_object(v___x_171_);
lean_dec(v_fst_169_);
v_tag_309_ = 1;
struct lean_results_1 _res = {v___y_238_, v_tag_309_};
return _res;
}
}
}
default: 
{
lean_object* v___x_310_; 
lean_del_object(v___x_176_);
lean_del_object(v___x_171_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_173_, v_snd_174_, v_fst_169_, v___x_184_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_310_, 0, _res.v0);
}
lean_dec(v___x_184_);
v___y_159_ = v___x_310_;
goto v___jp_158_;
}
}
}
else
{
lean_object* v___x_312_; 
if (v_isShared_177_ == 0)
{
v___x_312_ = v___x_176_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_fst_173_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_snd_174_);
v___x_312_ = v_reuseFailAlloc_317_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_314_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v___x_312_);
v___x_314_ = v___x_171_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v_fst_169_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v___x_312_);
v___x_314_ = v_reuseFailAlloc_316_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
uint8_t v_tag_315_; 
v_tag_315_ = 0;
struct lean_results_1 _res = {v___x_314_, v_tag_315_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___boxed(lean_object* v_targetId_320_, lean_object* v_a_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_320_, v_a_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v_targetId_320_);
return v_res_327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(lean_object* v_nFields_330_, lean_object* v_targetId_331_, lean_object* v_ds_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_keep_338_; lean_object* v___x_339_; lean_object* v_mask_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___y_343_; uint8_t v___y_344_; 
v_keep_338_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_339_ = lean_box(0);
v_mask_340_ = lean_mk_array(v_nFields_330_, v___x_339_);
v___x_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_341_, 0, v_keep_338_);
lean_ctor_set(v___x_341_, 1, v_mask_340_);
v___x_342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_342_, 0, v_ds_332_);
lean_ctor_set(v___x_342_, 1, v___x_341_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_331_, v___x_342_, v_a_333_, v_a_334_, v_a_335_, v_a_336_);
v___y_343_ = _res.v0;
v___y_344_ = _res.v1;
}
if (v___y_344_ == 0)
{
lean_object* v_snd_345_; lean_object* v_fst_346_; lean_object* v_fst_347_; lean_object* v_snd_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_358_; 
v_snd_345_ = lean_ctor_get(v___y_343_, 1);
lean_inc(v_snd_345_);
v_fst_346_ = lean_ctor_get(v___y_343_, 0);
lean_inc(v_fst_346_);
lean_dec(v___y_343_);
v_fst_347_ = lean_ctor_get(v_snd_345_, 0);
v_snd_348_ = lean_ctor_get(v_snd_345_, 1);
v_isSharedCheck_358_ = !lean_is_exclusive(v_snd_345_);
if (v_isSharedCheck_358_ == 0)
{
v___x_350_ = v_snd_345_;
v_isShared_351_ = v_isSharedCheck_358_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_snd_348_);
lean_inc(v_fst_347_);
lean_dec(v_snd_345_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_358_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_355_; 
v___x_352_ = l_Array_reverse___redArg(v_fst_347_);
v___x_353_ = l_Array_append___redArg(v_fst_346_, v___x_352_);
lean_dec_ref(v___x_352_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 0, v___x_353_);
v___x_355_ = v___x_350_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_snd_348_);
v___x_355_ = v_reuseFailAlloc_357_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
uint8_t v_tag_356_; 
v_tag_356_ = 0;
struct lean_results_1 _res = {v___x_355_, v_tag_356_};
return _res;
}
}
}
else
{
uint8_t v_tag_359_; 
v_tag_359_ = 1;
struct lean_results_1 _res = {v___y_343_, v_tag_359_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___boxed(lean_object* v_nFields_360_, lean_object* v_targetId_361_, lean_object* v_ds_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(v_nFields_360_, v_targetId_361_, v_ds_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v_a_366_);
lean_dec_ref(v_a_365_);
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_targetId_361_);
return v_res_368_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(lean_object* v_targetId_369_, lean_object* v_inst_370_, lean_object* v_a_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_369_, v_a_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___boxed(lean_object* v_targetId_379_, lean_object* v_inst_380_, lean_object* v_a_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
lean_object* v_res_387_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(v_targetId_379_, v_inst_380_, v_a_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
v_res_387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_387_, 0, _res.v0);
}
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v_targetId_379_);
return v_res_387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(lean_object* v_discr_404_, lean_object* v_discrType_405_, lean_object* v_resultType_406_, lean_object* v_t_407_, lean_object* v_e_408_){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; uint8_t v_tag_422_; 
v___x_410_ = l_Lean_Expr_getAppFn(v_discrType_405_);
v___x_411_ = l_Lean_Expr_constName_x21(v___x_410_);
lean_dec_ref(v___x_410_);
v___x_412_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__3));
v___x_413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_413_, 0, v___x_412_);
lean_ctor_set(v___x_413_, 1, v_e_408_);
v___x_414_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__6));
v___x_415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v_t_407_);
v___x_416_ = lean_unsigned_to_nat(2u);
v___x_417_ = lean_mk_empty_array_with_capacity(v___x_416_);
v___x_418_ = lean_array_push(v___x_417_, v___x_413_);
v___x_419_ = lean_array_push(v___x_418_, v___x_415_);
v___x_420_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_420_, 0, v___x_411_);
lean_ctor_set(v___x_420_, 1, v_resultType_406_);
lean_ctor_set(v___x_420_, 2, v_discr_404_);
lean_ctor_set(v___x_420_, 3, v___x_419_);
v___x_421_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
v_tag_422_ = 0;
struct lean_results_1 _res = {v___x_421_, v_tag_422_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___boxed(lean_object* v_discr_423_, lean_object* v_discrType_424_, lean_object* v_resultType_425_, lean_object* v_t_426_, lean_object* v_e_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_discr_423_, v_discrType_424_, v_resultType_425_, v_t_426_, v_e_427_);
v_res_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_429_, 0, _res.v0);
}
lean_dec_ref(v_discrType_424_);
return v_res_429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(lean_object* v_discr_430_, lean_object* v_discrType_431_, lean_object* v_resultType_432_, lean_object* v_t_433_, lean_object* v_e_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_discr_430_, v_discrType_431_, v_resultType_432_, v_t_433_, v_e_434_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___boxed(lean_object* v_discr_442_, lean_object* v_discrType_443_, lean_object* v_resultType_444_, lean_object* v_t_445_, lean_object* v_e_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(v_discr_442_, v_discrType_443_, v_resultType_444_, v_t_445_, v_e_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
lean_dec_ref(v_discrType_443_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__0(lean_object* v_msg_453_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0);
v___x_455_ = lean_panic_fn_borrowed(v___x_454_, v_msg_453_);
return v___x_455_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2(void){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_458_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1));
v___x_459_ = lean_unsigned_to_nat(11u);
v___x_460_ = lean_unsigned_to_nat(118u);
v___x_461_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__0));
v___x_462_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_463_ = l_mkPanicMessageWithDecl(v___x_462_, v___x_461_, v___x_460_, v___x_459_, v___x_458_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(lean_object* v_targetId_464_, size_t v_sz_465_, size_t v_i_466_, lean_object* v_bs_467_){
_start:
{
uint8_t v___x_468_; 
v___x_468_ = lean_usize_dec_lt(v_i_466_, v_sz_465_);
if (v___x_468_ == 0)
{
lean_dec(v_targetId_464_);
return v_bs_467_;
}
else
{
lean_object* v_v_469_; lean_object* v___x_470_; lean_object* v_bs_x27_471_; lean_object* v___y_473_; 
v_v_469_ = lean_array_uget(v_bs_467_, v_i_466_);
v___x_470_ = lean_unsigned_to_nat(0u);
v_bs_x27_471_ = lean_array_uset(v_bs_467_, v_i_466_, v___x_470_);
switch(lean_obj_tag(v_v_469_))
{
case 3:
{
lean_object* v_i_478_; lean_object* v_y_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_486_; 
v_i_478_ = lean_ctor_get(v_v_469_, 1);
v_y_479_ = lean_ctor_get(v_v_469_, 2);
v_isSharedCheck_486_ = !lean_is_exclusive(v_v_469_);
if (v_isSharedCheck_486_ == 0)
{
lean_object* v_unused_487_; 
v_unused_487_ = lean_ctor_get(v_v_469_, 0);
lean_dec(v_unused_487_);
v___x_481_ = v_v_469_;
v_isShared_482_ = v_isSharedCheck_486_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_y_479_);
lean_inc(v_i_478_);
lean_dec(v_v_469_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_486_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_484_; 
lean_inc(v_targetId_464_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 0, v_targetId_464_);
v___x_484_ = v___x_481_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_targetId_464_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v_i_478_);
lean_ctor_set(v_reuseFailAlloc_485_, 2, v_y_479_);
v___x_484_ = v_reuseFailAlloc_485_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
v___y_473_ = v___x_484_;
goto v___jp_472_;
}
}
}
case 5:
{
lean_object* v_i_488_; lean_object* v_offset_489_; lean_object* v_y_490_; lean_object* v_ty_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_498_; 
v_i_488_ = lean_ctor_get(v_v_469_, 1);
v_offset_489_ = lean_ctor_get(v_v_469_, 2);
v_y_490_ = lean_ctor_get(v_v_469_, 3);
v_ty_491_ = lean_ctor_get(v_v_469_, 4);
v_isSharedCheck_498_ = !lean_is_exclusive(v_v_469_);
if (v_isSharedCheck_498_ == 0)
{
lean_object* v_unused_499_; 
v_unused_499_ = lean_ctor_get(v_v_469_, 0);
lean_dec(v_unused_499_);
v___x_493_ = v_v_469_;
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_ty_491_);
lean_inc(v_y_490_);
lean_inc(v_offset_489_);
lean_inc(v_i_488_);
lean_dec(v_v_469_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_496_; 
lean_inc(v_targetId_464_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v_targetId_464_);
v___x_496_ = v___x_493_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(5, 5, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_targetId_464_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_i_488_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_offset_489_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v_y_490_);
lean_ctor_set(v_reuseFailAlloc_497_, 4, v_ty_491_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
v___y_473_ = v___x_496_;
goto v___jp_472_;
}
}
}
case 4:
{
lean_object* v_i_500_; lean_object* v_y_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_508_; 
v_i_500_ = lean_ctor_get(v_v_469_, 1);
v_y_501_ = lean_ctor_get(v_v_469_, 2);
v_isSharedCheck_508_ = !lean_is_exclusive(v_v_469_);
if (v_isSharedCheck_508_ == 0)
{
lean_object* v_unused_509_; 
v_unused_509_ = lean_ctor_get(v_v_469_, 0);
lean_dec(v_unused_509_);
v___x_503_ = v_v_469_;
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_y_501_);
lean_inc(v_i_500_);
lean_dec(v_v_469_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_506_; 
lean_inc(v_targetId_464_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v_targetId_464_);
v___x_506_ = v___x_503_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_targetId_464_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_i_500_);
lean_ctor_set(v_reuseFailAlloc_507_, 2, v_y_501_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
v___y_473_ = v___x_506_;
goto v___jp_472_;
}
}
}
default: 
{
lean_object* v___x_510_; lean_object* v___x_511_; 
lean_dec(v_v_469_);
v___x_510_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2);
v___x_511_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__0(v___x_510_);
v___y_473_ = v___x_511_;
goto v___jp_472_;
}
}
v___jp_472_:
{
size_t v___x_474_; size_t v___x_475_; lean_object* v___x_476_; 
v___x_474_ = ((size_t)1ULL);
v___x_475_ = lean_usize_add(v_i_466_, v___x_474_);
v___x_476_ = lean_array_uset(v_bs_x27_471_, v_i_466_, v___y_473_);
v_i_466_ = v___x_475_;
v_bs_467_ = v___x_476_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___boxed(lean_object* v_targetId_512_, lean_object* v_sz_513_, lean_object* v_i_514_, lean_object* v_bs_515_){
_start:
{
size_t v_sz_boxed_516_; size_t v_i_boxed_517_; lean_object* v_res_518_; 
v_sz_boxed_516_ = lean_unbox_usize(v_sz_513_);
lean_dec(v_sz_513_);
v_i_boxed_517_ = lean_unbox_usize(v_i_514_);
lean_dec(v_i_514_);
v_res_518_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(v_targetId_512_, v_sz_boxed_516_, v_i_boxed_517_, v_bs_515_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(lean_object* v_targetId_519_, lean_object* v_sets_520_){
_start:
{
size_t v_sz_522_; size_t v___x_523_; lean_object* v___x_524_; uint8_t v_tag_525_; 
v_sz_522_ = lean_array_size(v_sets_520_);
v___x_523_ = ((size_t)0ULL);
v___x_524_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(v_targetId_519_, v_sz_522_, v___x_523_, v_sets_520_);
v_tag_525_ = 0;
struct lean_results_1 _res = {v___x_524_, v_tag_525_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg___boxed(lean_object* v_targetId_526_, lean_object* v_sets_527_, lean_object* v_a_528_){
_start:
{
lean_object* v_res_529_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_targetId_526_, v_sets_527_);
v_res_529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_529_, 0, _res.v0);
}
return v_res_529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(lean_object* v_targetId_530_, lean_object* v_sets_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_targetId_530_, v_sets_531_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___boxed(lean_object* v_targetId_539_, lean_object* v_sets_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_){
_start:
{
lean_object* v_res_546_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(v_targetId_539_, v_sets_540_, v_a_541_, v_a_542_, v_a_543_, v_a_544_);
v_res_546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_546_, 0, _res.v0);
}
lean_dec(v_a_544_);
lean_dec_ref(v_a_543_);
lean_dec(v_a_542_);
lean_dec_ref(v_a_541_);
return v_res_546_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(lean_object* v_fvarId_547_, lean_object* v_i_548_, lean_object* v_y_549_, lean_object* v_a_550_){
_start:
{
if (!lean_is_scalar(v_y_549_))
{
lean_object* v_fvarId_555_; uint8_t v___x_556_; lean_object* v___y_557_; uint8_t v___y_558_; 
v_fvarId_555_ = lean_ctor_get(v_y_549_, 0);
v___x_556_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_556_, v_fvarId_555_, v_a_550_);
v___y_557_ = _res.v0;
v___y_558_ = _res.v1;
}
if (v___y_558_ == 0)
{
if (lean_obj_tag(v___y_557_) == 1)
{
lean_object* v_val_559_; 
v_val_559_ = lean_ctor_get(v___y_557_, 0);
lean_inc(v_val_559_);
lean_dec_ref_known(v___y_557_, 1);
if (lean_obj_tag(v_val_559_) == 6)
{
lean_object* v_i_560_; lean_object* v_var_561_; uint8_t v___x_562_; 
v_i_560_ = lean_ctor_get(v_val_559_, 0);
lean_inc(v_i_560_);
v_var_561_ = lean_ctor_get(v_val_559_, 1);
lean_inc(v_var_561_);
lean_dec_ref_known(v_val_559_, 2);
v___x_562_ = lean_nat_dec_eq(v_i_548_, v_i_560_);
lean_dec(v_i_560_);
if (v___x_562_ == 0)
{
uint8_t v_tag_563_; lean_object* v___x_564_; 
lean_dec(v_var_561_);
v_tag_563_ = 0;
v___x_564_ = lean_box(v___x_562_);
struct lean_results_1 _res = {v___x_564_, v_tag_563_};
return _res;
}
else
{
uint8_t v___x_565_; uint8_t v_tag_566_; lean_object* v___x_567_; 
v___x_565_ = l_Lean_instBEqFVarId_beq(v_fvarId_547_, v_var_561_);
lean_dec(v_var_561_);
v_tag_566_ = 0;
v___x_567_ = lean_box(v___x_565_);
struct lean_results_1 _res = {v___x_567_, v_tag_566_};
return _res;
}
}
else
{
uint8_t v___x_568_; uint8_t v_tag_569_; lean_object* v___x_570_; 
lean_dec(v_val_559_);
v___x_568_ = 0;
v_tag_569_ = 0;
v___x_570_ = lean_box(v___x_568_);
struct lean_results_1 _res = {v___x_570_, v_tag_569_};
return _res;
}
}
else
{
uint8_t v___x_571_; uint8_t v_tag_572_; lean_object* v___x_573_; 
lean_dec(v___y_557_);
v___x_571_ = 0;
v_tag_572_ = 0;
v___x_573_ = lean_box(v___x_571_);
struct lean_results_1 _res = {v___x_573_, v_tag_572_};
return _res;
}
}
else
{
uint8_t v_tag_574_; 
v_tag_574_ = 1;
struct lean_results_1 _res = {v___y_557_, v_tag_574_};
return _res;
}
}
else
{
uint8_t v___x_552_; uint8_t v_tag_553_; lean_object* v___x_554_; 
v___x_552_ = 0;
v_tag_553_ = 0;
v___x_554_ = lean_box(v___x_552_);
struct lean_results_1 _res = {v___x_554_, v_tag_553_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg___boxed(lean_object* v_fvarId_575_, lean_object* v_i_576_, lean_object* v_y_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_fvarId_575_, v_i_576_, v_y_577_, v_a_578_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v_a_578_);
lean_dec(v_y_577_);
lean_dec(v_i_576_);
lean_dec(v_fvarId_575_);
return v_res_580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(lean_object* v_fvarId_581_, lean_object* v_i_582_, lean_object* v_y_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_fvarId_581_, v_i_582_, v_y_583_, v_a_585_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___boxed(lean_object* v_fvarId_591_, lean_object* v_i_592_, lean_object* v_y_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_){
_start:
{
lean_object* v_res_599_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(v_fvarId_591_, v_i_592_, v_y_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_);
v_res_599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_599_, 0, _res.v0);
}
lean_dec(v_a_597_);
lean_dec_ref(v_a_596_);
lean_dec(v_a_595_);
lean_dec_ref(v_a_594_);
lean_dec(v_y_593_);
lean_dec(v_i_592_);
lean_dec(v_fvarId_591_);
return v_res_599_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(lean_object* v_fvarId_600_, lean_object* v_i_601_, lean_object* v_y_602_, lean_object* v_a_603_){
_start:
{
uint8_t v___x_605_; lean_object* v___y_606_; uint8_t v___y_607_; 
v___x_605_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_605_, v_y_602_, v_a_603_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
if (lean_obj_tag(v___y_606_) == 1)
{
lean_object* v_val_608_; 
v_val_608_ = lean_ctor_get(v___y_606_, 0);
lean_inc(v_val_608_);
lean_dec_ref_known(v___y_606_, 1);
if (lean_obj_tag(v_val_608_) == 7)
{
lean_object* v_i_609_; lean_object* v_var_610_; uint8_t v___x_611_; 
v_i_609_ = lean_ctor_get(v_val_608_, 0);
lean_inc(v_i_609_);
v_var_610_ = lean_ctor_get(v_val_608_, 1);
lean_inc(v_var_610_);
lean_dec_ref_known(v_val_608_, 2);
v___x_611_ = lean_nat_dec_eq(v_i_601_, v_i_609_);
lean_dec(v_i_609_);
if (v___x_611_ == 0)
{
uint8_t v_tag_612_; lean_object* v___x_613_; 
lean_dec(v_var_610_);
v_tag_612_ = 0;
v___x_613_ = lean_box(v___x_611_);
struct lean_results_1 _res = {v___x_613_, v_tag_612_};
return _res;
}
else
{
uint8_t v___x_614_; uint8_t v_tag_615_; lean_object* v___x_616_; 
v___x_614_ = l_Lean_instBEqFVarId_beq(v_fvarId_600_, v_var_610_);
lean_dec(v_var_610_);
v_tag_615_ = 0;
v___x_616_ = lean_box(v___x_614_);
struct lean_results_1 _res = {v___x_616_, v_tag_615_};
return _res;
}
}
else
{
uint8_t v___x_617_; uint8_t v_tag_618_; lean_object* v___x_619_; 
lean_dec(v_val_608_);
v___x_617_ = 0;
v_tag_618_ = 0;
v___x_619_ = lean_box(v___x_617_);
struct lean_results_1 _res = {v___x_619_, v_tag_618_};
return _res;
}
}
else
{
uint8_t v___x_620_; uint8_t v_tag_621_; lean_object* v___x_622_; 
lean_dec(v___y_606_);
v___x_620_ = 0;
v_tag_621_ = 0;
v___x_622_ = lean_box(v___x_620_);
struct lean_results_1 _res = {v___x_622_, v_tag_621_};
return _res;
}
}
else
{
uint8_t v_tag_623_; 
v_tag_623_ = 1;
struct lean_results_1 _res = {v___y_606_, v_tag_623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg___boxed(lean_object* v_fvarId_624_, lean_object* v_i_625_, lean_object* v_y_626_, lean_object* v_a_627_, lean_object* v_a_628_){
_start:
{
lean_object* v_res_629_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_fvarId_624_, v_i_625_, v_y_626_, v_a_627_);
v_res_629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_629_, 0, _res.v0);
}
lean_dec(v_a_627_);
lean_dec(v_y_626_);
lean_dec(v_i_625_);
lean_dec(v_fvarId_624_);
return v_res_629_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(lean_object* v_fvarId_630_, lean_object* v_i_631_, lean_object* v_y_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_fvarId_630_, v_i_631_, v_y_632_, v_a_634_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___boxed(lean_object* v_fvarId_640_, lean_object* v_i_641_, lean_object* v_y_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(v_fvarId_640_, v_i_641_, v_y_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec(v_y_642_);
lean_dec(v_i_641_);
lean_dec(v_fvarId_640_);
return v_res_648_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(lean_object* v_fvarId_649_, lean_object* v_i_650_, lean_object* v_offset_651_, lean_object* v_y_652_, lean_object* v_a_653_){
_start:
{
uint8_t v___x_655_; lean_object* v___y_656_; uint8_t v___y_657_; 
v___x_655_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_655_, v_y_652_, v_a_653_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
if (v___y_657_ == 0)
{
if (lean_obj_tag(v___y_656_) == 1)
{
lean_object* v_val_658_; 
v_val_658_ = lean_ctor_get(v___y_656_, 0);
lean_inc(v_val_658_);
lean_dec_ref_known(v___y_656_, 1);
if (lean_obj_tag(v_val_658_) == 8)
{
lean_object* v_n_659_; lean_object* v_offset_660_; lean_object* v_var_661_; uint8_t v___x_662_; 
v_n_659_ = lean_ctor_get(v_val_658_, 0);
lean_inc(v_n_659_);
v_offset_660_ = lean_ctor_get(v_val_658_, 1);
lean_inc(v_offset_660_);
v_var_661_ = lean_ctor_get(v_val_658_, 2);
lean_inc(v_var_661_);
lean_dec_ref_known(v_val_658_, 3);
v___x_662_ = lean_nat_dec_eq(v_i_650_, v_n_659_);
lean_dec(v_n_659_);
if (v___x_662_ == 0)
{
uint8_t v_tag_663_; lean_object* v___x_664_; 
lean_dec(v_var_661_);
lean_dec(v_offset_660_);
v_tag_663_ = 0;
v___x_664_ = lean_box(v___x_662_);
struct lean_results_1 _res = {v___x_664_, v_tag_663_};
return _res;
}
else
{
uint8_t v___x_665_; 
v___x_665_ = lean_nat_dec_eq(v_offset_651_, v_offset_660_);
lean_dec(v_offset_660_);
if (v___x_665_ == 0)
{
uint8_t v_tag_666_; lean_object* v___x_667_; 
lean_dec(v_var_661_);
v_tag_666_ = 0;
v___x_667_ = lean_box(v___x_665_);
struct lean_results_1 _res = {v___x_667_, v_tag_666_};
return _res;
}
else
{
uint8_t v___x_668_; uint8_t v_tag_669_; lean_object* v___x_670_; 
v___x_668_ = l_Lean_instBEqFVarId_beq(v_fvarId_649_, v_var_661_);
lean_dec(v_var_661_);
v_tag_669_ = 0;
v___x_670_ = lean_box(v___x_668_);
struct lean_results_1 _res = {v___x_670_, v_tag_669_};
return _res;
}
}
}
else
{
uint8_t v___x_671_; uint8_t v_tag_672_; lean_object* v___x_673_; 
lean_dec(v_val_658_);
v___x_671_ = 0;
v_tag_672_ = 0;
v___x_673_ = lean_box(v___x_671_);
struct lean_results_1 _res = {v___x_673_, v_tag_672_};
return _res;
}
}
else
{
uint8_t v___x_674_; uint8_t v_tag_675_; lean_object* v___x_676_; 
lean_dec(v___y_656_);
v___x_674_ = 0;
v_tag_675_ = 0;
v___x_676_ = lean_box(v___x_674_);
struct lean_results_1 _res = {v___x_676_, v_tag_675_};
return _res;
}
}
else
{
uint8_t v_tag_677_; 
v_tag_677_ = 1;
struct lean_results_1 _res = {v___y_656_, v_tag_677_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg___boxed(lean_object* v_fvarId_678_, lean_object* v_i_679_, lean_object* v_offset_680_, lean_object* v_y_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
lean_object* v_res_684_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_fvarId_678_, v_i_679_, v_offset_680_, v_y_681_, v_a_682_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v_a_682_);
lean_dec(v_y_681_);
lean_dec(v_offset_680_);
lean_dec(v_i_679_);
lean_dec(v_fvarId_678_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(lean_object* v_fvarId_685_, lean_object* v_i_686_, lean_object* v_offset_687_, lean_object* v_y_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_fvarId_685_, v_i_686_, v_offset_687_, v_y_688_, v_a_690_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___boxed(lean_object* v_fvarId_696_, lean_object* v_i_697_, lean_object* v_offset_698_, lean_object* v_y_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
lean_object* v_res_705_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(v_fvarId_696_, v_i_697_, v_offset_698_, v_y_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v_res_705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_705_, 0, _res.v0);
}
lean_dec(v_a_703_);
lean_dec_ref(v_a_702_);
lean_dec(v_a_701_);
lean_dec_ref(v_a_700_);
lean_dec(v_y_699_);
lean_dec(v_offset_698_);
lean_dec(v_i_697_);
lean_dec(v_fvarId_696_);
return v_res_705_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(lean_object* v_msg_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_){
_start:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v_toApplicative_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_748_; 
v___x_712_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0);
v___x_713_ = l_StateRefT_x27_instMonad___redArg(v___x_712_);
v_toApplicative_714_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_748_ == 0)
{
lean_object* v_unused_749_; 
v_unused_749_ = lean_ctor_get(v___x_713_, 1);
lean_dec(v_unused_749_);
v___x_716_ = v___x_713_;
v_isShared_717_ = v_isSharedCheck_748_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_toApplicative_714_);
lean_dec(v___x_713_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_748_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v_toFunctor_718_; lean_object* v_toSeq_719_; lean_object* v_toSeqLeft_720_; lean_object* v_toSeqRight_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_746_; 
v_toFunctor_718_ = lean_ctor_get(v_toApplicative_714_, 0);
v_toSeq_719_ = lean_ctor_get(v_toApplicative_714_, 2);
v_toSeqLeft_720_ = lean_ctor_get(v_toApplicative_714_, 3);
v_toSeqRight_721_ = lean_ctor_get(v_toApplicative_714_, 4);
v_isSharedCheck_746_ = !lean_is_exclusive(v_toApplicative_714_);
if (v_isSharedCheck_746_ == 0)
{
lean_object* v_unused_747_; 
v_unused_747_ = lean_ctor_get(v_toApplicative_714_, 1);
lean_dec(v_unused_747_);
v___x_723_ = v_toApplicative_714_;
v_isShared_724_ = v_isSharedCheck_746_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_toSeqRight_721_);
lean_inc(v_toSeqLeft_720_);
lean_inc(v_toSeq_719_);
lean_inc(v_toFunctor_718_);
lean_dec(v_toApplicative_714_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_746_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___f_725_; lean_object* v___f_726_; lean_object* v___f_727_; lean_object* v___f_728_; lean_object* v___x_729_; lean_object* v___f_730_; lean_object* v___f_731_; lean_object* v___f_732_; lean_object* v___x_734_; 
v___f_725_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1));
v___f_726_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2));
lean_inc_ref(v_toFunctor_718_);
v___f_727_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_727_, 0, v_toFunctor_718_);
v___f_728_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_728_, 0, v_toFunctor_718_);
v___x_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_729_, 0, v___f_727_);
lean_ctor_set(v___x_729_, 1, v___f_728_);
v___f_730_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_730_, 0, v_toSeqRight_721_);
v___f_731_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_731_, 0, v_toSeqLeft_720_);
v___f_732_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_732_, 0, v_toSeq_719_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 4, v___f_730_);
lean_ctor_set(v___x_723_, 3, v___f_731_);
lean_ctor_set(v___x_723_, 2, v___f_732_);
lean_ctor_set(v___x_723_, 1, v___f_725_);
lean_ctor_set(v___x_723_, 0, v___x_729_);
v___x_734_ = v___x_723_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v___x_729_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v___f_725_);
lean_ctor_set(v_reuseFailAlloc_745_, 2, v___f_732_);
lean_ctor_set(v_reuseFailAlloc_745_, 3, v___f_731_);
lean_ctor_set(v_reuseFailAlloc_745_, 4, v___f_730_);
v___x_734_ = v_reuseFailAlloc_745_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_736_; 
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 1, v___f_726_);
lean_ctor_set(v___x_716_, 0, v___x_734_);
v___x_736_ = v___x_716_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v___f_726_);
v___x_736_ = v_reuseFailAlloc_744_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
lean_object* v___x_737_; uint8_t v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___f_741_; lean_object* v___x_648__overap_742_; lean_object* v___x_743_; 
v___x_737_ = l_StateRefT_x27_instMonad___redArg(v___x_736_);
v___x_738_ = 0;
v___x_739_ = lean_box(v___x_738_);
v___x_740_ = l_instInhabitedOfMonad___redArg(v___x_737_, v___x_739_);
v___f_741_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_741_, 0, v___x_740_);
v___x_648__overap_742_ = lean_panic_fn_borrowed(v___f_741_, v_msg_706_);
lean_dec_ref(v___f_741_);
lean_inc(v___y_710_);
lean_inc_ref(v___y_709_);
lean_inc(v___y_708_);
lean_inc_ref(v___y_707_);
v___x_743_ = lean_apply_5(v___x_648__overap_742_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_743_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_743_);
lean_dec_ref(v___x_743_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0___boxed(lean_object* v_msg_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_res_756_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(v_msg_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v_res_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_756_, 0, _res.v0);
}
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
return v_res_756_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1(void){
_start:
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_758_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1));
v___x_759_ = lean_unsigned_to_nat(13u);
v___x_760_ = lean_unsigned_to_nat(154u);
v___x_761_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__0));
v___x_762_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_763_ = l_mkPanicMessageWithDecl(v___x_762_, v___x_761_, v___x_760_, v___x_759_, v___x_758_);
return v___x_763_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(lean_object* v_selfId_764_, lean_object* v_as_765_, size_t v_sz_766_, size_t v_i_767_, lean_object* v_b_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v_a_775_; uint8_t v___x_780_; 
v___x_780_ = lean_usize_dec_lt(v_i_767_, v_sz_766_);
if (v___x_780_ == 0)
{
uint8_t v_tag_781_; 
v_tag_781_ = 0;
struct lean_results_1 _res = {v_b_768_, v_tag_781_};
return _res;
}
else
{
lean_object* v_fst_782_; lean_object* v_snd_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_814_; 
v_fst_782_ = lean_ctor_get(v_b_768_, 0);
v_snd_783_ = lean_ctor_get(v_b_768_, 1);
v_isSharedCheck_814_ = !lean_is_exclusive(v_b_768_);
if (v_isSharedCheck_814_ == 0)
{
v___x_785_ = v_b_768_;
v_isShared_786_ = v_isSharedCheck_814_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_snd_783_);
lean_inc(v_fst_782_);
lean_dec(v_b_768_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_814_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v_a_787_; lean_object* v___y_789_; 
v_a_787_ = lean_array_uget_borrowed(v_as_765_, v_i_767_);
switch(lean_obj_tag(v_a_787_))
{
case 3:
{
lean_object* v_i_802_; lean_object* v_y_803_; lean_object* v___x_804_; 
v_i_802_ = lean_ctor_get(v_a_787_, 1);
v_y_803_ = lean_ctor_get(v_a_787_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_selfId_764_, v_i_802_, v_y_803_, v___y_770_);
v___x_804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_804_, 0, _res.v0);
}
v___y_789_ = v___x_804_;
goto v___jp_788_;
}
case 4:
{
lean_object* v_i_805_; lean_object* v_y_806_; lean_object* v___x_807_; 
v_i_805_ = lean_ctor_get(v_a_787_, 1);
v_y_806_ = lean_ctor_get(v_a_787_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_selfId_764_, v_i_805_, v_y_806_, v___y_770_);
v___x_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_807_, 0, _res.v0);
}
v___y_789_ = v___x_807_;
goto v___jp_788_;
}
case 5:
{
lean_object* v_i_808_; lean_object* v_offset_809_; lean_object* v_y_810_; lean_object* v___x_811_; 
v_i_808_ = lean_ctor_get(v_a_787_, 1);
v_offset_809_ = lean_ctor_get(v_a_787_, 2);
v_y_810_ = lean_ctor_get(v_a_787_, 3);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_selfId_764_, v_i_808_, v_offset_809_, v_y_810_, v___y_770_);
v___x_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_811_, 0, _res.v0);
}
v___y_789_ = v___x_811_;
goto v___jp_788_;
}
default: 
{
lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_812_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(v___x_812_, v___y_769_, v___y_770_, v___y_771_, v___y_772_);
v___x_813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_813_, 0, _res.v0);
}
v___y_789_ = v___x_813_;
goto v___jp_788_;
}
}
v___jp_788_:
{
if (lean_ptr_tag(v___y_789_) == 0)
{
lean_object* v_a_790_; uint8_t v___x_791_; 
v_a_790_ = lean_ctor_get(v___y_789_, 0);
lean_inc(v_a_790_);
lean_dec_ref_known(v___y_789_, 1);
v___x_791_ = lean_unbox(v_a_790_);
lean_dec(v_a_790_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; lean_object* v___x_794_; 
lean_inc(v_a_787_);
v___x_792_ = lean_array_push(v_fst_782_, v_a_787_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 0, v___x_792_);
v___x_794_ = v___x_785_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_snd_783_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
v_a_775_ = v___x_794_;
goto v___jp_774_;
}
}
else
{
lean_object* v___x_796_; lean_object* v___x_798_; 
lean_inc(v_a_787_);
v___x_796_ = lean_array_push(v_snd_783_, v_a_787_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 1, v___x_796_);
v___x_798_ = v___x_785_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_fst_782_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v___x_796_);
v___x_798_ = v_reuseFailAlloc_799_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
v_a_775_ = v___x_798_;
goto v___jp_774_;
}
}
}
else
{
lean_object* v_a_800_; uint8_t v_tag_801_; 
lean_del_object(v___x_785_);
lean_dec(v_snd_783_);
lean_dec(v_fst_782_);
v_a_800_ = lean_ctor_get(v___y_789_, 0);
lean_inc(v_a_800_);
lean_dec_ref_known(v___y_789_, 1);
v_tag_801_ = 1;
struct lean_results_1 _res = {v_a_800_, v_tag_801_};
return _res;
}
}
}
}
v___jp_774_:
{
size_t v___x_776_; size_t v___x_777_; 
v___x_776_ = ((size_t)1ULL);
v___x_777_ = lean_usize_add(v_i_767_, v___x_776_);
v_i_767_ = v___x_777_;
v_b_768_ = v_a_775_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___boxed(lean_object* v_selfId_815_, lean_object* v_as_816_, lean_object* v_sz_817_, lean_object* v_i_818_, lean_object* v_b_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
size_t v_sz_boxed_825_; size_t v_i_boxed_826_; lean_object* v_res_827_; 
v_sz_boxed_825_ = lean_unbox_usize(v_sz_817_);
lean_dec(v_sz_817_);
v_i_boxed_826_ = lean_unbox_usize(v_i_818_);
lean_dec(v_i_818_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(v_selfId_815_, v_as_816_, v_sz_boxed_825_, v_i_boxed_826_, v_b_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec_ref(v_as_816_);
lean_dec(v_selfId_815_);
return v_res_827_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(lean_object* v_selfId_830_, lean_object* v_sets_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_){
_start:
{
lean_object* v___x_837_; size_t v_sz_838_; size_t v___x_839_; lean_object* v___y_840_; uint8_t v___y_841_; 
v___x_837_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0));
v_sz_838_ = lean_array_size(v_sets_831_);
v___x_839_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(v_selfId_830_, v_sets_831_, v_sz_838_, v___x_839_, v___x_837_, v_a_832_, v_a_833_, v_a_834_, v_a_835_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v___y_841_ == 0)
{
lean_object* v_fst_842_; lean_object* v_snd_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_851_; 
v_fst_842_ = lean_ctor_get(v___y_840_, 0);
v_snd_843_ = lean_ctor_get(v___y_840_, 1);
v_isSharedCheck_851_ = !lean_is_exclusive(v___y_840_);
if (v_isSharedCheck_851_ == 0)
{
v___x_845_ = v___y_840_;
v_isShared_846_ = v_isSharedCheck_851_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_snd_843_);
lean_inc(v_fst_842_);
lean_dec(v___y_840_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_851_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 1, v_fst_842_);
lean_ctor_set(v___x_845_, 0, v_snd_843_);
v___x_848_ = v___x_845_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_snd_843_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v_fst_842_);
v___x_848_ = v_reuseFailAlloc_850_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
uint8_t v_tag_849_; 
v_tag_849_ = 0;
struct lean_results_1 _res = {v___x_848_, v_tag_849_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_840_, v___y_841_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___boxed(lean_object* v_selfId_852_, lean_object* v_sets_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(v_selfId_852_, v_sets_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
lean_dec_ref(v_sets_853_);
lean_dec(v_selfId_852_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(lean_object* v_target_860_, lean_object* v_a_861_){
_start:
{
lean_object* v_snd_863_; 
v_snd_863_ = lean_ctor_get(v_a_861_, 1);
lean_inc(v_snd_863_);
switch(lean_obj_tag(v_snd_863_))
{
case 7:
{
lean_object* v_fst_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_883_; 
v_fst_864_ = lean_ctor_get(v_a_861_, 0);
v_isSharedCheck_883_ = !lean_is_exclusive(v_a_861_);
if (v_isSharedCheck_883_ == 0)
{
lean_object* v_unused_884_; 
v_unused_884_ = lean_ctor_get(v_a_861_, 1);
lean_dec(v_unused_884_);
v___x_866_ = v_a_861_;
v_isShared_867_ = v_isSharedCheck_883_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_fst_864_);
lean_dec(v_a_861_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_883_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v_fvarId_868_; lean_object* v_k_869_; uint8_t v___x_870_; 
v_fvarId_868_ = lean_ctor_get(v_snd_863_, 0);
v_k_869_ = lean_ctor_get(v_snd_863_, 3);
v___x_870_ = l_Lean_instBEqFVarId_beq(v_target_860_, v_fvarId_868_);
if (v___x_870_ == 0)
{
lean_object* v___x_872_; 
if (v_isShared_867_ == 0)
{
v___x_872_ = v___x_866_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_fst_864_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_snd_863_);
v___x_872_ = v_reuseFailAlloc_874_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
uint8_t v_tag_873_; 
v_tag_873_ = 0;
struct lean_results_1 _res = {v___x_872_, v_tag_873_};
return _res;
}
}
else
{
uint8_t v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_879_; 
lean_inc_ref(v_k_869_);
v___x_875_ = 1;
v___x_876_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_875_, v_snd_863_);
lean_dec_ref_known(v_snd_863_, 4);
v___x_877_ = lean_array_push(v_fst_864_, v___x_876_);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 1, v_k_869_);
lean_ctor_set(v___x_866_, 0, v___x_877_);
v___x_879_ = v___x_866_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_877_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_k_869_);
v___x_879_ = v_reuseFailAlloc_882_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
v_a_861_ = v___x_879_;
goto _start;
}
}
}
}
case 9:
{
lean_object* v_fst_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_904_; 
v_fst_885_ = lean_ctor_get(v_a_861_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v_a_861_);
if (v_isSharedCheck_904_ == 0)
{
lean_object* v_unused_905_; 
v_unused_905_ = lean_ctor_get(v_a_861_, 1);
lean_dec(v_unused_905_);
v___x_887_ = v_a_861_;
v_isShared_888_ = v_isSharedCheck_904_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_fst_885_);
lean_dec(v_a_861_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_904_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v_fvarId_889_; lean_object* v_k_890_; uint8_t v___x_891_; 
v_fvarId_889_ = lean_ctor_get(v_snd_863_, 0);
v_k_890_ = lean_ctor_get(v_snd_863_, 5);
v___x_891_ = l_Lean_instBEqFVarId_beq(v_target_860_, v_fvarId_889_);
if (v___x_891_ == 0)
{
lean_object* v___x_893_; 
if (v_isShared_888_ == 0)
{
v___x_893_ = v___x_887_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_fst_885_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v_snd_863_);
v___x_893_ = v_reuseFailAlloc_895_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
uint8_t v_tag_894_; 
v_tag_894_ = 0;
struct lean_results_1 _res = {v___x_893_, v_tag_894_};
return _res;
}
}
else
{
uint8_t v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_900_; 
lean_inc_ref(v_k_890_);
v___x_896_ = 1;
v___x_897_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_896_, v_snd_863_);
lean_dec_ref_known(v_snd_863_, 6);
v___x_898_ = lean_array_push(v_fst_885_, v___x_897_);
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 1, v_k_890_);
lean_ctor_set(v___x_887_, 0, v___x_898_);
v___x_900_ = v___x_887_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_898_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v_k_890_);
v___x_900_ = v_reuseFailAlloc_903_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
v_a_861_ = v___x_900_;
goto _start;
}
}
}
}
case 8:
{
lean_object* v_fst_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_925_; 
v_fst_906_ = lean_ctor_get(v_a_861_, 0);
v_isSharedCheck_925_ = !lean_is_exclusive(v_a_861_);
if (v_isSharedCheck_925_ == 0)
{
lean_object* v_unused_926_; 
v_unused_926_ = lean_ctor_get(v_a_861_, 1);
lean_dec(v_unused_926_);
v___x_908_ = v_a_861_;
v_isShared_909_ = v_isSharedCheck_925_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_fst_906_);
lean_dec(v_a_861_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_925_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v_fvarId_910_; lean_object* v_k_911_; uint8_t v___x_912_; 
v_fvarId_910_ = lean_ctor_get(v_snd_863_, 0);
v_k_911_ = lean_ctor_get(v_snd_863_, 3);
v___x_912_ = l_Lean_instBEqFVarId_beq(v_target_860_, v_fvarId_910_);
if (v___x_912_ == 0)
{
lean_object* v___x_914_; 
if (v_isShared_909_ == 0)
{
v___x_914_ = v___x_908_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v_fst_906_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v_snd_863_);
v___x_914_ = v_reuseFailAlloc_916_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
uint8_t v_tag_915_; 
v_tag_915_ = 0;
struct lean_results_1 _res = {v___x_914_, v_tag_915_};
return _res;
}
}
else
{
uint8_t v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_921_; 
lean_inc_ref(v_k_911_);
v___x_917_ = 1;
v___x_918_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_917_, v_snd_863_);
lean_dec_ref_known(v_snd_863_, 4);
v___x_919_ = lean_array_push(v_fst_906_, v___x_918_);
if (v_isShared_909_ == 0)
{
lean_ctor_set(v___x_908_, 1, v_k_911_);
lean_ctor_set(v___x_908_, 0, v___x_919_);
v___x_921_ = v___x_908_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_919_);
lean_ctor_set(v_reuseFailAlloc_924_, 1, v_k_911_);
v___x_921_ = v_reuseFailAlloc_924_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
v_a_861_ = v___x_921_;
goto _start;
}
}
}
}
default: 
{
lean_object* v_fst_927_; lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_935_; 
v_fst_927_ = lean_ctor_get(v_a_861_, 0);
v_isSharedCheck_935_ = !lean_is_exclusive(v_a_861_);
if (v_isSharedCheck_935_ == 0)
{
lean_object* v_unused_936_; 
v_unused_936_ = lean_ctor_get(v_a_861_, 1);
lean_dec(v_unused_936_);
v___x_929_ = v_a_861_;
v_isShared_930_ = v_isSharedCheck_935_;
goto v_resetjp_928_;
}
else
{
lean_inc(v_fst_927_);
lean_dec(v_a_861_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_935_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
lean_object* v___x_932_; 
if (v_isShared_930_ == 0)
{
v___x_932_ = v___x_929_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_fst_927_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_snd_863_);
v___x_932_ = v_reuseFailAlloc_934_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
uint8_t v_tag_933_; 
v_tag_933_ = 0;
struct lean_results_1 _res = {v___x_932_, v_tag_933_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___boxed(lean_object* v_target_937_, lean_object* v_a_938_, lean_object* v___y_939_){
_start:
{
lean_object* v_res_940_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_937_, v_a_938_);
v_res_940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_940_, 0, _res.v0);
}
lean_dec(v_target_937_);
return v_res_940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(lean_object* v_target_941_, lean_object* v_k_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v_sets_948_; lean_object* v___x_949_; lean_object* v___y_950_; uint8_t v___y_951_; 
v_sets_948_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_949_, 0, v_sets_948_);
lean_ctor_set(v___x_949_, 1, v_k_942_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_941_, v___x_949_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
if (v___y_951_ == 0)
{
lean_object* v_fst_952_; lean_object* v_snd_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_961_; 
v_fst_952_ = lean_ctor_get(v___y_950_, 0);
v_snd_953_ = lean_ctor_get(v___y_950_, 1);
v_isSharedCheck_961_ = !lean_is_exclusive(v___y_950_);
if (v_isSharedCheck_961_ == 0)
{
v___x_955_ = v___y_950_;
v_isShared_956_ = v_isSharedCheck_961_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_snd_953_);
lean_inc(v_fst_952_);
lean_dec(v___y_950_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_961_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_958_; 
if (v_isShared_956_ == 0)
{
v___x_958_ = v___x_955_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_fst_952_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v_snd_953_);
v___x_958_ = v_reuseFailAlloc_960_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
uint8_t v_tag_959_; 
v_tag_959_ = 0;
struct lean_results_1 _res = {v___x_958_, v_tag_959_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_950_, v___y_951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets___boxed(lean_object* v_target_962_, lean_object* v_k_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_){
_start:
{
lean_object* v_res_969_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(v_target_962_, v_k_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_);
v_res_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_969_, 0, _res.v0);
}
lean_dec(v_a_967_);
lean_dec_ref(v_a_966_);
lean_dec(v_a_965_);
lean_dec_ref(v_a_964_);
lean_dec(v_target_962_);
return v_res_969_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(lean_object* v_target_970_, lean_object* v_inst_971_, lean_object* v_a_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_970_, v_a_972_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___boxed(lean_object* v_target_980_, lean_object* v_inst_981_, lean_object* v_a_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
lean_object* v_res_988_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(v_target_980_, v_inst_981_, v_a_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
v_res_988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_988_, 0, _res.v0);
}
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec(v_target_980_);
return v_res_988_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_995_ = lean_box(0);
v___x_996_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__3));
v___x_997_ = l_Lean_Expr_const___override(v___x_996_, v___x_995_);
return v___x_997_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(lean_object* v_upperBound_998_, lean_object* v_mask_999_, lean_object* v_origAllocId_1000_, lean_object* v_a_1001_, lean_object* v_b_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v_a_1009_; uint8_t v___x_1014_; 
v___x_1014_ = lean_nat_dec_lt(v_a_1001_, v_upperBound_998_);
if (v___x_1014_ == 0)
{
uint8_t v_tag_1015_; 
lean_dec(v_a_1001_);
lean_dec(v_origAllocId_1000_);
v_tag_1015_ = 0;
struct lean_results_1 _res = {v_b_1002_, v_tag_1015_};
return _res;
}
else
{
lean_object* v___x_1016_; 
v___x_1016_ = lean_array_fget_borrowed(v_mask_999_, v_a_1001_);
if (!lean_is_scalar(v___x_1016_))
{
v_a_1009_ = v_b_1002_;
goto v___jp_1008_;
}
else
{
uint8_t v___x_1017_; uint8_t v___x_1018_; lean_object* v___x_1019_; lean_object* v___y_1020_; uint8_t v___y_1021_; 
v___x_1017_ = 1;
v___x_1018_ = 0;
v___x_1019_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1019_, v___y_1004_);
v___y_1020_ = _res.v0;
v___y_1021_ = _res.v1;
}
if (v___y_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; 
v___x_1022_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4);
lean_inc(v_origAllocId_1000_);
lean_inc(v_a_1001_);
v___x_1023_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1023_, 0, v_a_1001_);
lean_ctor_set(v___x_1023_, 1, v_origAllocId_1000_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1017_, v___y_1020_, v___x_1022_, v___x_1023_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
if (v___y_1025_ == 0)
{
lean_object* v_fvarId_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v_fvarId_1026_ = lean_ctor_get(v___y_1024_, 0);
v___x_1027_ = lean_unsigned_to_nat(1u);
v___x_1028_ = lean_box(0);
lean_inc(v_fvarId_1026_);
v___x_1029_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_1029_, 0, v_fvarId_1026_);
lean_ctor_set(v___x_1029_, 1, v___x_1027_);
lean_ctor_set(v___x_1029_, 2, v___x_1028_);
lean_ctor_set(v___x_1029_, 3, v_b_1002_);
lean_ctor_set_uint8(v___x_1029_, sizeof(void*)*4, v___x_1014_);
lean_ctor_set_uint8(v___x_1029_, sizeof(void*)*4 + 1, v___x_1018_);
v___x_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___y_1024_);
lean_ctor_set(v___x_1030_, 1, v___x_1029_);
v_a_1009_ = v___x_1030_;
goto v___jp_1008_;
}
else
{
uint8_t v_tag_1031_; 
lean_dec_ref(v_b_1002_);
lean_dec(v_a_1001_);
lean_dec(v_origAllocId_1000_);
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_1024_, v_tag_1031_};
return _res;
}
}
else
{
uint8_t v_tag_1032_; 
lean_dec_ref(v_b_1002_);
lean_dec(v_a_1001_);
lean_dec(v_origAllocId_1000_);
v_tag_1032_ = 1;
struct lean_results_1 _res = {v___y_1020_, v_tag_1032_};
return _res;
}
}
}
v___jp_1008_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1010_ = lean_unsigned_to_nat(1u);
v___x_1011_ = lean_nat_add(v_a_1001_, v___x_1010_);
lean_dec(v_a_1001_);
v_a_1001_ = v___x_1011_;
v_b_1002_ = v_a_1009_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___boxed(lean_object* v_upperBound_1033_, lean_object* v_mask_1034_, lean_object* v_origAllocId_1035_, lean_object* v_a_1036_, lean_object* v_b_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
lean_object* v_res_1043_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v_upperBound_1033_, v_mask_1034_, v_origAllocId_1035_, v_a_1036_, v_b_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec_ref(v_mask_1034_);
lean_dec(v_upperBound_1033_);
return v_res_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(lean_object* v_origAllocId_1044_, lean_object* v_mask_1045_, lean_object* v_resetJpId_1046_, lean_object* v_isSharedId_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v_code_1061_; 
lean_inc(v_origAllocId_1044_);
v___x_1053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1053_, 0, v_origAllocId_1044_);
v___x_1054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1054_, 0, v_isSharedId_1047_);
v___x_1055_ = lean_unsigned_to_nat(0u);
v___x_1056_ = lean_array_get_size(v_mask_1045_);
v___x_1057_ = lean_unsigned_to_nat(2u);
v___x_1058_ = lean_mk_empty_array_with_capacity(v___x_1057_);
v___x_1059_ = lean_array_push(v___x_1058_, v___x_1053_);
v___x_1060_ = lean_array_push(v___x_1059_, v___x_1054_);
v_code_1061_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_1061_, 0, v_resetJpId_1046_);
lean_ctor_set(v_code_1061_, 1, v___x_1060_);
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v___x_1056_, v_mask_1045_, v_origAllocId_1044_, v___x_1055_, v_code_1061_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath___boxed(lean_object* v_origAllocId_1064_, lean_object* v_mask_1065_, lean_object* v_resetJpId_1066_, lean_object* v_isSharedId_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v_res_1073_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(v_origAllocId_1064_, v_mask_1065_, v_resetJpId_1066_, v_isSharedId_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_);
v_res_1073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1073_, 0, _res.v0);
}
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
lean_dec(v_a_1069_);
lean_dec_ref(v_a_1068_);
lean_dec_ref(v_mask_1065_);
return v_res_1073_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(lean_object* v_upperBound_1074_, lean_object* v_mask_1075_, lean_object* v_origAllocId_1076_, lean_object* v_inst_1077_, lean_object* v_R_1078_, lean_object* v_a_1079_, lean_object* v_b_1080_, lean_object* v_c_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v_upperBound_1074_, v_mask_1075_, v_origAllocId_1076_, v_a_1079_, v_b_1080_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___boxed(lean_object* v_upperBound_1089_, lean_object* v_mask_1090_, lean_object* v_origAllocId_1091_, lean_object* v_inst_1092_, lean_object* v_R_1093_, lean_object* v_a_1094_, lean_object* v_b_1095_, lean_object* v_c_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_res_1102_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(v_upperBound_1089_, v_mask_1090_, v_origAllocId_1091_, v_inst_1092_, v_R_1093_, v_a_1094_, v_b_1095_, v_c_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
v_res_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1102_, 0, _res.v0);
}
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec_ref(v_mask_1090_);
lean_dec(v_upperBound_1089_);
return v_res_1102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(lean_object* v_as_1103_, size_t v_sz_1104_, size_t v_i_1105_, lean_object* v_b_1106_){
_start:
{
lean_object* v_a_1109_; uint8_t v___x_1114_; 
v___x_1114_ = lean_usize_dec_lt(v_i_1105_, v_sz_1104_);
if (v___x_1114_ == 0)
{
uint8_t v_tag_1115_; 
v_tag_1115_ = 0;
struct lean_results_1 _res = {v_b_1106_, v_tag_1115_};
return _res;
}
else
{
lean_object* v_a_1116_; 
v_a_1116_ = lean_array_uget_borrowed(v_as_1103_, v_i_1105_);
if (lean_obj_tag(v_a_1116_) == 1)
{
lean_object* v_val_1117_; lean_object* v_snd_1118_; lean_object* v_fst_1119_; lean_object* v_fst_1120_; lean_object* v_snd_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; uint8_t v___x_1125_; 
v_val_1117_ = lean_ctor_get(v_a_1116_, 0);
v_snd_1118_ = lean_ctor_get(v_val_1117_, 1);
v_fst_1119_ = lean_ctor_get(v_val_1117_, 0);
v_fst_1120_ = lean_ctor_get(v_snd_1118_, 0);
v_snd_1121_ = lean_ctor_get(v_snd_1118_, 1);
v___x_1122_ = lean_unsigned_to_nat(1u);
lean_inc(v_fst_1119_);
v___x_1123_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_1123_, 0, v_fst_1119_);
lean_ctor_set(v___x_1123_, 1, v___x_1122_);
lean_ctor_set(v___x_1123_, 2, v_b_1106_);
v___x_1124_ = lean_unbox(v_fst_1120_);
lean_ctor_set_uint8(v___x_1123_, sizeof(void*)*3, v___x_1124_);
v___x_1125_ = lean_unbox(v_snd_1121_);
lean_ctor_set_uint8(v___x_1123_, sizeof(void*)*3 + 1, v___x_1125_);
v_a_1109_ = v___x_1123_;
goto v___jp_1108_;
}
else
{
v_a_1109_ = v_b_1106_;
goto v___jp_1108_;
}
}
v___jp_1108_:
{
size_t v___x_1110_; size_t v___x_1111_; 
v___x_1110_ = ((size_t)1ULL);
v___x_1111_ = lean_usize_add(v_i_1105_, v___x_1110_);
v_i_1105_ = v___x_1111_;
v_b_1106_ = v_a_1109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg___boxed(lean_object* v_as_1126_, lean_object* v_sz_1127_, lean_object* v_i_1128_, lean_object* v_b_1129_, lean_object* v___y_1130_){
_start:
{
size_t v_sz_boxed_1131_; size_t v_i_boxed_1132_; lean_object* v_res_1133_; 
v_sz_boxed_1131_ = lean_unbox_usize(v_sz_1127_);
lean_dec(v_sz_1127_);
v_i_boxed_1132_ = lean_unbox_usize(v_i_1128_);
lean_dec(v_i_1128_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_as_1126_, v_sz_boxed_1131_, v_i_boxed_1132_, v_b_1129_);
v_res_1133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1133_, 0, _res.v0);
}
lean_dec_ref(v_as_1126_);
return v_res_1133_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0(void){
_start:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___x_1134_ = lean_box(0);
v___x_1135_ = lean_unsigned_to_nat(2u);
v___x_1136_ = lean_mk_empty_array_with_capacity(v___x_1135_);
v___x_1137_ = lean_array_push(v___x_1136_, v___x_1134_);
return v___x_1137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(lean_object* v_origAllocId_1138_, lean_object* v_mask_1139_, lean_object* v_resetJpId_1140_, lean_object* v_isSharedId_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_){
_start:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v_code_1150_; lean_object* v___x_1151_; uint8_t v___x_1152_; lean_object* v___x_1153_; lean_object* v_code_1154_; size_t v_sz_1155_; size_t v___x_1156_; 
v___x_1147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1147_, 0, v_isSharedId_1141_);
v___x_1148_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0);
v___x_1149_ = lean_array_push(v___x_1148_, v___x_1147_);
v_code_1150_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_1150_, 0, v_resetJpId_1140_);
lean_ctor_set(v_code_1150_, 1, v___x_1149_);
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = 0;
v___x_1153_ = lean_box(0);
v_code_1154_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_code_1154_, 0, v_origAllocId_1138_);
lean_ctor_set(v_code_1154_, 1, v___x_1151_);
lean_ctor_set(v_code_1154_, 2, v___x_1153_);
lean_ctor_set(v_code_1154_, 3, v_code_1150_);
lean_ctor_set_uint8(v_code_1154_, sizeof(void*)*4, v___x_1152_);
lean_ctor_set_uint8(v_code_1154_, sizeof(void*)*4 + 1, v___x_1152_);
v_sz_1155_ = lean_array_size(v_mask_1139_);
v___x_1156_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_mask_1139_, v_sz_1155_, v___x_1156_, v_code_1154_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___boxed(lean_object* v_origAllocId_1159_, lean_object* v_mask_1160_, lean_object* v_resetJpId_1161_, lean_object* v_isSharedId_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v_res_1168_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(v_origAllocId_1159_, v_mask_1160_, v_resetJpId_1161_, v_isSharedId_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_);
v_res_1168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1168_, 0, _res.v0);
}
lean_dec(v_a_1166_);
lean_dec_ref(v_a_1165_);
lean_dec(v_a_1164_);
lean_dec_ref(v_a_1163_);
lean_dec_ref(v_mask_1160_);
return v_res_1168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(lean_object* v_as_1169_, size_t v_sz_1170_, size_t v_i_1171_, lean_object* v_b_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_as_1169_, v_sz_1170_, v_i_1171_, v_b_1172_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___boxed(lean_object* v_as_1180_, lean_object* v_sz_1181_, lean_object* v_i_1182_, lean_object* v_b_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
size_t v_sz_boxed_1189_; size_t v_i_boxed_1190_; lean_object* v_res_1191_; 
v_sz_boxed_1189_ = lean_unbox_usize(v_sz_1181_);
lean_dec(v_sz_1181_);
v_i_boxed_1190_ = lean_unbox_usize(v_i_1182_);
lean_dec(v_i_1182_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(v_as_1180_, v_sz_boxed_1189_, v_i_boxed_1190_, v_b_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
v_res_1191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1191_, 0, _res.v0);
}
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec_ref(v_as_1180_);
return v_res_1191_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(lean_object* v_upperBound_1192_, lean_object* v_args_1193_, lean_object* v_origAllocId_1194_, lean_object* v_resetTokenId_1195_, lean_object* v_a_1196_, lean_object* v_b_1197_, lean_object* v___y_1198_){
_start:
{
lean_object* v_a_1201_; uint8_t v___x_1206_; 
v___x_1206_ = lean_nat_dec_lt(v_a_1196_, v_upperBound_1192_);
if (v___x_1206_ == 0)
{
uint8_t v_tag_1207_; 
lean_dec(v_a_1196_);
lean_dec(v_resetTokenId_1195_);
v_tag_1207_ = 0;
struct lean_results_1 _res = {v_b_1197_, v_tag_1207_};
return _res;
}
else
{
lean_object* v___x_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
v___x_1208_ = lean_array_fget_borrowed(v_args_1193_, v_a_1196_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_origAllocId_1194_, v_a_1196_, v___x_1208_, v___y_1198_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
uint8_t v___x_1211_; 
v___x_1211_ = lean_unbox(v___y_1209_);
lean_dec(v___y_1209_);
if (v___x_1211_ == 0)
{
lean_object* v___x_1212_; 
lean_inc(v___x_1208_);
lean_inc(v_a_1196_);
lean_inc(v_resetTokenId_1195_);
v___x_1212_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v___x_1212_, 0, v_resetTokenId_1195_);
lean_ctor_set(v___x_1212_, 1, v_a_1196_);
lean_ctor_set(v___x_1212_, 2, v___x_1208_);
lean_ctor_set(v___x_1212_, 3, v_b_1197_);
v_a_1201_ = v___x_1212_;
goto v___jp_1200_;
}
else
{
v_a_1201_ = v_b_1197_;
goto v___jp_1200_;
}
}
else
{
uint8_t v_tag_1213_; 
lean_dec_ref(v_b_1197_);
lean_dec(v_a_1196_);
lean_dec(v_resetTokenId_1195_);
v_tag_1213_ = 1;
struct lean_results_1 _res = {v___y_1209_, v_tag_1213_};
return _res;
}
}
v___jp_1200_:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1202_ = lean_unsigned_to_nat(1u);
v___x_1203_ = lean_nat_add(v_a_1196_, v___x_1202_);
lean_dec(v_a_1196_);
v_a_1196_ = v___x_1203_;
v_b_1197_ = v_a_1201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg___boxed(lean_object* v_upperBound_1214_, lean_object* v_args_1215_, lean_object* v_origAllocId_1216_, lean_object* v_resetTokenId_1217_, lean_object* v_a_1218_, lean_object* v_b_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v_res_1222_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v_upperBound_1214_, v_args_1215_, v_origAllocId_1216_, v_resetTokenId_1217_, v_a_1218_, v_b_1219_, v___y_1220_);
v_res_1222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1222_, 0, _res.v0);
}
lean_dec(v___y_1220_);
lean_dec(v_origAllocId_1216_);
lean_dec_ref(v_args_1215_);
lean_dec(v_upperBound_1214_);
return v_res_1222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(lean_object* v_resetTokenId_1223_, lean_object* v_info_1224_, uint8_t v_update_1225_, lean_object* v_args_1226_, lean_object* v_contJpId_1227_, lean_object* v_origAllocId_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_){
_start:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v_code_1240_; lean_object* v___y_1241_; uint8_t v___y_1242_; 
lean_inc_n(v_resetTokenId_1223_, 2);
v___x_1234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1234_, 0, v_resetTokenId_1223_);
v___x_1235_ = lean_unsigned_to_nat(0u);
v___x_1236_ = lean_array_get_size(v_args_1226_);
v___x_1237_ = lean_unsigned_to_nat(1u);
v___x_1238_ = lean_mk_empty_array_with_capacity(v___x_1237_);
v___x_1239_ = lean_array_push(v___x_1238_, v___x_1234_);
v_code_1240_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_1240_, 0, v_contJpId_1227_);
lean_ctor_set(v_code_1240_, 1, v___x_1239_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v___x_1236_, v_args_1226_, v_origAllocId_1228_, v_resetTokenId_1223_, v___x_1235_, v_code_1240_, v_a_1230_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
if (v_update_1225_ == 0)
{
lean_dec(v_resetTokenId_1223_);
struct lean_results_1 _res = {v___y_1241_, v___y_1242_};
return _res;
}
else
{
lean_object* v_cidx_1243_; lean_object* v___x_1244_; uint8_t v_tag_1245_; 
v_cidx_1243_ = lean_ctor_get(v_info_1224_, 1);
lean_inc(v_cidx_1243_);
v___x_1244_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1244_, 0, v_resetTokenId_1223_);
lean_ctor_set(v___x_1244_, 1, v_cidx_1243_);
lean_ctor_set(v___x_1244_, 2, v___y_1241_);
v_tag_1245_ = 0;
struct lean_results_1 _res = {v___x_1244_, v_tag_1245_};
return _res;
}
}
else
{
lean_dec(v_resetTokenId_1223_);
struct lean_results_1 _res = {v___y_1241_, v___y_1242_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath___boxed(lean_object* v_resetTokenId_1246_, lean_object* v_info_1247_, lean_object* v_update_1248_, lean_object* v_args_1249_, lean_object* v_contJpId_1250_, lean_object* v_origAllocId_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
uint8_t v_update_boxed_1257_; lean_object* v_res_1258_; 
v_update_boxed_1257_ = lean_unbox(v_update_1248_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(v_resetTokenId_1246_, v_info_1247_, v_update_boxed_1257_, v_args_1249_, v_contJpId_1250_, v_origAllocId_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_);
v_res_1258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1258_, 0, _res.v0);
}
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
lean_dec(v_origAllocId_1251_);
lean_dec_ref(v_args_1249_);
lean_dec_ref(v_info_1247_);
return v_res_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(lean_object* v_upperBound_1259_, lean_object* v_args_1260_, lean_object* v_origAllocId_1261_, lean_object* v_resetTokenId_1262_, lean_object* v_inst_1263_, lean_object* v_R_1264_, lean_object* v_a_1265_, lean_object* v_b_1266_, lean_object* v_c_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v_upperBound_1259_, v_args_1260_, v_origAllocId_1261_, v_resetTokenId_1262_, v_a_1265_, v_b_1266_, v___y_1269_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___boxed(lean_object* v_upperBound_1275_, lean_object* v_args_1276_, lean_object* v_origAllocId_1277_, lean_object* v_resetTokenId_1278_, lean_object* v_inst_1279_, lean_object* v_R_1280_, lean_object* v_a_1281_, lean_object* v_b_1282_, lean_object* v_c_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_){
_start:
{
lean_object* v_res_1289_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(v_upperBound_1275_, v_args_1276_, v_origAllocId_1277_, v_resetTokenId_1278_, v_inst_1279_, v_R_1280_, v_a_1281_, v_b_1282_, v_c_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
v_res_1289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1289_, 0, _res.v0);
}
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v_origAllocId_1277_);
lean_dec_ref(v_args_1276_);
lean_dec(v_upperBound_1275_);
return v_res_1289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(lean_object* v_decl_1293_, lean_object* v_info_1294_, lean_object* v_args_1295_, lean_object* v_contJpId_1296_, lean_object* v_selfSets_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_){
_start:
{
lean_object* v___x_1303_; lean_object* v___y_1304_; uint8_t v___y_1305_; 
v___x_1303_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1303_, v_a_1299_);
v___y_1304_ = _res.v0;
v___y_1305_ = _res.v1;
}
if (v___y_1305_ == 0)
{
lean_object* v_type_1306_; uint8_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___y_1309_; uint8_t v___y_1310_; 
v_type_1306_ = lean_ctor_get(v_decl_1293_, 2);
lean_inc_ref(v_type_1306_);
lean_dec_ref(v_decl_1293_);
v___x_1307_ = 1;
v___x_1308_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1308_, 0, v_info_1294_);
lean_ctor_set(v___x_1308_, 1, v_args_1295_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1307_, v___y_1304_, v_type_1306_, v___x_1308_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_);
v___y_1309_ = _res.v0;
v___y_1310_ = _res.v1;
}
if (v___y_1310_ == 0)
{
lean_object* v_fvarId_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___y_1317_; uint8_t v___y_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v_tag_1321_; 
v_fvarId_1311_ = lean_ctor_get(v___y_1309_, 0);
lean_inc_n(v_fvarId_1311_, 2);
v___x_1312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1312_, 0, v_fvarId_1311_);
v___x_1313_ = lean_unsigned_to_nat(1u);
v___x_1314_ = lean_mk_empty_array_with_capacity(v___x_1313_);
v___x_1315_ = lean_array_push(v___x_1314_, v___x_1312_);
v___x_1316_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1316_, 0, v_contJpId_1296_);
lean_ctor_set(v___x_1316_, 1, v___x_1315_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_fvarId_1311_, v_selfSets_1297_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
v___x_1319_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_1317_, v___x_1316_);
lean_dec(v___y_1317_);
v___x_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1320_, 0, v___y_1309_);
lean_ctor_set(v___x_1320_, 1, v___x_1319_);
v_tag_1321_ = 0;
struct lean_results_1 _res = {v___x_1320_, v_tag_1321_};
return _res;
}
else
{
uint8_t v_tag_1322_; 
lean_dec_ref(v_selfSets_1297_);
lean_dec(v_contJpId_1296_);
v_tag_1322_ = 1;
struct lean_results_1 _res = {v___y_1309_, v_tag_1322_};
return _res;
}
}
else
{
uint8_t v_tag_1323_; 
lean_dec_ref(v_selfSets_1297_);
lean_dec(v_contJpId_1296_);
lean_dec_ref(v_args_1295_);
lean_dec_ref(v_info_1294_);
lean_dec_ref(v_decl_1293_);
v_tag_1323_ = 1;
struct lean_results_1 _res = {v___y_1304_, v_tag_1323_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___boxed(lean_object* v_decl_1324_, lean_object* v_info_1325_, lean_object* v_args_1326_, lean_object* v_contJpId_1327_, lean_object* v_selfSets_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_){
_start:
{
lean_object* v_res_1334_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(v_decl_1324_, v_info_1325_, v_args_1326_, v_contJpId_1327_, v_selfSets_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
v_res_1334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1334_, 0, _res.v0);
}
lean_dec(v_a_1332_);
lean_dec_ref(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
return v_res_1334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(lean_object* v_alt_1335_, lean_object* v_f_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v___y_1343_; 
switch(lean_ptr_tag(v_alt_1335_))
{
case 0:
{
lean_object* v_code_1350_; 
v_code_1350_ = lean_ctor_get(v_alt_1335_, 2);
lean_inc_ref(v_code_1350_);
v___y_1343_ = v_code_1350_;
goto v___jp_1342_;
}
case 1:
{
lean_object* v_code_1351_; 
v_code_1351_ = lean_ctor_get(v_alt_1335_, 1);
lean_inc_ref(v_code_1351_);
v___y_1343_ = v_code_1351_;
goto v___jp_1342_;
}
case 2:
{
lean_object* v_code_1352_; 
v_code_1352_ = lean_ctor_get(v_alt_1335_, 0);
lean_inc_ref(v_code_1352_);
v___y_1343_ = v_code_1352_;
goto v___jp_1342_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1342_:
{
lean_object* v___x_1344_; 
lean_inc(v___y_1340_);
lean_inc_ref(v___y_1339_);
lean_inc(v___y_1338_);
lean_inc_ref(v___y_1337_);
v___x_1344_ = lean_apply_6(v_f_1336_, v___y_1343_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, lean_box(0));
if (lean_ptr_tag(v___x_1344_) == 0)
{
lean_object* v_a_1345_; lean_object* v___x_1346_; uint8_t v_tag_1347_; 
v_a_1345_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_a_1345_);
lean_dec_ref_known(v___x_1344_, 1);
v___x_1346_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_1335_, v_a_1345_);
v_tag_1347_ = 0;
struct lean_results_1 _res = {v___x_1346_, v_tag_1347_};
return _res;
}
else
{
lean_object* v_a_1348_; uint8_t v_tag_1349_; 
lean_dec_ref(v_alt_1335_);
v_a_1348_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_a_1348_);
lean_dec_ref_known(v___x_1344_, 1);
v_tag_1349_ = 1;
struct lean_results_1 _res = {v_a_1348_, v_tag_1349_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg___boxed(lean_object* v_alt_1353_, lean_object* v_f_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
lean_object* v_res_1360_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_alt_1353_, v_f_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
v_res_1360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1360_, 0, _res.v0);
}
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
return v_res_1360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(uint8_t v_pu_1361_, lean_object* v_alt_1362_, lean_object* v_f_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_alt_1362_, v_f_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___boxed(lean_object* v_pu_1371_, lean_object* v_alt_1372_, lean_object* v_f_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
uint8_t v_pu_boxed_1379_; lean_object* v_res_1380_; 
v_pu_boxed_1379_ = lean_unbox(v_pu_1371_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(v_pu_boxed_1379_, v_alt_1372_, v_f_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
v_res_1380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1380_, 0, _res.v0);
}
lean_dec(v___y_1377_);
lean_dec_ref(v___y_1376_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
return v_res_1380_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1381_; 
v___x_1381_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1381_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(lean_object* v_msg_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v_toApplicative_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1423_; 
v___x_1388_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0);
v___x_1389_ = l_StateRefT_x27_instMonad___redArg(v___x_1388_);
v_toApplicative_1390_ = lean_ctor_get(v___x_1389_, 0);
v_isSharedCheck_1423_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1423_ == 0)
{
lean_object* v_unused_1424_; 
v_unused_1424_ = lean_ctor_get(v___x_1389_, 1);
lean_dec(v_unused_1424_);
v___x_1392_ = v___x_1389_;
v_isShared_1393_ = v_isSharedCheck_1423_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_toApplicative_1390_);
lean_dec(v___x_1389_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1423_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v_toFunctor_1394_; lean_object* v_toSeq_1395_; lean_object* v_toSeqLeft_1396_; lean_object* v_toSeqRight_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1421_; 
v_toFunctor_1394_ = lean_ctor_get(v_toApplicative_1390_, 0);
v_toSeq_1395_ = lean_ctor_get(v_toApplicative_1390_, 2);
v_toSeqLeft_1396_ = lean_ctor_get(v_toApplicative_1390_, 3);
v_toSeqRight_1397_ = lean_ctor_get(v_toApplicative_1390_, 4);
v_isSharedCheck_1421_ = !lean_is_exclusive(v_toApplicative_1390_);
if (v_isSharedCheck_1421_ == 0)
{
lean_object* v_unused_1422_; 
v_unused_1422_ = lean_ctor_get(v_toApplicative_1390_, 1);
lean_dec(v_unused_1422_);
v___x_1399_ = v_toApplicative_1390_;
v_isShared_1400_ = v_isSharedCheck_1421_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_toSeqRight_1397_);
lean_inc(v_toSeqLeft_1396_);
lean_inc(v_toSeq_1395_);
lean_inc(v_toFunctor_1394_);
lean_dec(v_toApplicative_1390_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1421_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___f_1401_; lean_object* v___f_1402_; lean_object* v___f_1403_; lean_object* v___f_1404_; lean_object* v___x_1405_; lean_object* v___f_1406_; lean_object* v___f_1407_; lean_object* v___f_1408_; lean_object* v___x_1410_; 
v___f_1401_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1));
v___f_1402_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1394_);
v___f_1403_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1403_, 0, v_toFunctor_1394_);
v___f_1404_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1404_, 0, v_toFunctor_1394_);
v___x_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___f_1403_);
lean_ctor_set(v___x_1405_, 1, v___f_1404_);
v___f_1406_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1406_, 0, v_toSeqRight_1397_);
v___f_1407_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1407_, 0, v_toSeqLeft_1396_);
v___f_1408_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1408_, 0, v_toSeq_1395_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v___f_1406_);
lean_ctor_set(v___x_1399_, 3, v___f_1407_);
lean_ctor_set(v___x_1399_, 2, v___f_1408_);
lean_ctor_set(v___x_1399_, 1, v___f_1401_);
lean_ctor_set(v___x_1399_, 0, v___x_1405_);
v___x_1410_ = v___x_1399_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1420_, 1, v___f_1401_);
lean_ctor_set(v_reuseFailAlloc_1420_, 2, v___f_1408_);
lean_ctor_set(v_reuseFailAlloc_1420_, 3, v___f_1407_);
lean_ctor_set(v_reuseFailAlloc_1420_, 4, v___f_1406_);
v___x_1410_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 1, v___f_1402_);
lean_ctor_set(v___x_1392_, 0, v___x_1410_);
v___x_1412_ = v___x_1392_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v___f_1402_);
v___x_1412_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___f_1416_; lean_object* v___x_5347__overap_1417_; lean_object* v___x_1418_; 
v___x_1413_ = l_StateRefT_x27_instMonad___redArg(v___x_1412_);
v___x_1414_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0);
v___x_1415_ = l_instInhabitedOfMonad___redArg(v___x_1413_, v___x_1414_);
v___f_1416_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1416_, 0, v___x_1415_);
v___x_5347__overap_1417_ = lean_panic_fn_borrowed(v___f_1416_, v_msg_1382_);
lean_dec_ref(v___f_1416_);
lean_inc(v___y_1386_);
lean_inc_ref(v___y_1385_);
lean_inc(v___y_1384_);
lean_inc_ref(v___y_1383_);
v___x_1418_ = lean_apply_5(v___x_5347__overap_1417_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1418_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1418_);
lean_dec_ref(v___x_1418_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___boxed(lean_object* v_msg_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(v_msg_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
return v_res_1431_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4(void){
_start:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1438_ = lean_box(0);
v___x_1439_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__3));
v___x_1440_ = l_Lean_Expr_const___override(v___x_1439_, v___x_1438_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0___boxed(lean_object* v_resetTokenId_1441_, lean_object* v_origAllocId_1442_, lean_object* v_isSharedId_1443_, lean_object* v_resultType_1444_, lean_object* v_x_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
lean_object* v_res_1451_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(v_resetTokenId_1441_, v_origAllocId_1442_, v_isSharedId_1443_, v_resultType_1444_, v_x_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v_res_1451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1451_, 0, _res.v0);
}
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1446_);
return v_res_1451_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(lean_object* v_resetTokenId_1452_, lean_object* v_origAllocId_1453_, lean_object* v_isSharedId_1454_, lean_object* v_resultType_1455_, lean_object* v_i_1456_, lean_object* v_as_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v___x_1463_; uint8_t v___x_1464_; 
v___x_1463_ = lean_array_get_size(v_as_1457_);
v___x_1464_ = lean_nat_dec_lt(v_i_1456_, v___x_1463_);
if (v___x_1464_ == 0)
{
uint8_t v_tag_1465_; 
lean_dec(v_i_1456_);
lean_dec_ref(v_resultType_1455_);
lean_dec(v_isSharedId_1454_);
lean_dec(v_origAllocId_1453_);
lean_dec(v_resetTokenId_1452_);
v_tag_1465_ = 0;
struct lean_results_1 _res = {v_as_1457_, v_tag_1465_};
return _res;
}
else
{
lean_object* v___f_1466_; lean_object* v_a_1467_; lean_object* v___y_1468_; uint8_t v___y_1469_; 
lean_inc_ref(v_resultType_1455_);
lean_inc(v_isSharedId_1454_);
lean_inc(v_origAllocId_1453_);
lean_inc(v_resetTokenId_1452_);
v___f_1466_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1466_, 0, v_resetTokenId_1452_);
lean_closure_set(v___f_1466_, 1, v_origAllocId_1453_);
lean_closure_set(v___f_1466_, 2, v_isSharedId_1454_);
lean_closure_set(v___f_1466_, 3, v_resultType_1455_);
v_a_1467_ = lean_array_fget_borrowed(v_as_1457_, v_i_1456_);
lean_inc(v_a_1467_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_a_1467_, v___f_1466_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
v___y_1468_ = _res.v0;
v___y_1469_ = _res.v1;
}
if (v___y_1469_ == 0)
{
size_t v___x_1470_; size_t v___x_1471_; uint8_t v___x_1472_; 
v___x_1470_ = lean_ptr_addr(v_a_1467_);
v___x_1471_ = lean_ptr_addr(v___y_1468_);
v___x_1472_ = lean_usize_dec_eq(v___x_1470_, v___x_1471_);
if (v___x_1472_ == 0)
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1473_ = lean_unsigned_to_nat(1u);
v___x_1474_ = lean_nat_add(v_i_1456_, v___x_1473_);
v___x_1475_ = lean_array_fset(v_as_1457_, v_i_1456_, v___y_1468_);
lean_dec(v_i_1456_);
v_i_1456_ = v___x_1474_;
v_as_1457_ = v___x_1475_;
goto _start;
}
else
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
lean_dec(v___y_1468_);
v___x_1478_ = lean_unsigned_to_nat(1u);
v___x_1479_ = lean_nat_add(v_i_1456_, v___x_1478_);
lean_dec(v_i_1456_);
v_i_1456_ = v___x_1479_;
goto _start;
}
}
else
{
uint8_t v_tag_1482_; 
lean_dec_ref(v_as_1457_);
lean_dec(v_i_1456_);
lean_dec_ref(v_resultType_1455_);
lean_dec(v_isSharedId_1454_);
lean_dec(v_origAllocId_1453_);
lean_dec(v_resetTokenId_1452_);
v_tag_1482_ = 1;
struct lean_results_1 _res = {v___y_1468_, v_tag_1482_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7(void){
_start:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1485_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6));
v___x_1486_ = lean_unsigned_to_nat(6u);
v___x_1487_ = lean_unsigned_to_nat(188u);
v___x_1488_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5));
v___x_1489_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_1490_ = l_mkPanicMessageWithDecl(v___x_1489_, v___x_1488_, v___x_1487_, v___x_1486_, v___x_1485_);
return v___x_1490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(lean_object* v_resetTokenId_1491_, lean_object* v_code_1492_, lean_object* v_origAllocId_1493_, lean_object* v_isSharedId_1494_, lean_object* v_currentRetType_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
switch(lean_ptr_tag(v_code_1492_))
{
case 0:
{
lean_object* v_decl_1501_; lean_object* v_value_1502_; 
v_decl_1501_ = lean_ctor_get(v_code_1492_, 0);
v_value_1502_ = lean_ctor_get(v_decl_1501_, 3);
lean_inc(v_value_1502_);
if (lean_obj_tag(v_value_1502_) == 12)
{
lean_object* v_k_1503_; lean_object* v_fvarId_1504_; lean_object* v_binderName_1505_; lean_object* v_type_1506_; lean_object* v_var_1507_; lean_object* v_i_1508_; uint8_t v_updateHeader_1509_; lean_object* v_args_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1578_; 
v_k_1503_ = lean_ctor_get(v_code_1492_, 1);
v_fvarId_1504_ = lean_ctor_get(v_decl_1501_, 0);
v_binderName_1505_ = lean_ctor_get(v_decl_1501_, 1);
v_type_1506_ = lean_ctor_get(v_decl_1501_, 2);
v_var_1507_ = lean_ctor_get(v_value_1502_, 0);
v_i_1508_ = lean_ctor_get(v_value_1502_, 1);
v_updateHeader_1509_ = lean_ctor_get_uint8(v_value_1502_, sizeof(void*)*3);
v_args_1510_ = lean_ctor_get(v_value_1502_, 2);
v_isSharedCheck_1578_ = !lean_is_exclusive(v_value_1502_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1512_ = v_value_1502_;
v_isShared_1513_ = v_isSharedCheck_1578_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_args_1510_);
lean_inc(v_i_1508_);
lean_inc(v_var_1507_);
lean_dec(v_value_1502_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1578_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
uint8_t v___x_1514_; 
v___x_1514_ = l_Lean_instBEqFVarId_beq(v_resetTokenId_1491_, v_var_1507_);
lean_dec(v_var_1507_);
if (v___x_1514_ == 0)
{
lean_object* v___y_1515_; uint8_t v___y_1516_; 
lean_del_object(v___x_1512_);
lean_dec_ref(v_args_1510_);
lean_dec_ref(v_i_1508_);
lean_inc_ref(v_k_1503_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1503_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1515_ = _res.v0;
v___y_1516_ = _res.v1;
}
if (v___y_1516_ == 0)
{
size_t v___x_1517_; size_t v___x_1518_; uint8_t v___x_1519_; 
v___x_1517_ = lean_ptr_addr(v_k_1503_);
v___x_1518_ = lean_ptr_addr(v___y_1515_);
v___x_1519_ = lean_usize_dec_eq(v___x_1517_, v___x_1518_);
if (v___x_1519_ == 0)
{
lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1527_; 
lean_inc_ref(v_decl_1501_);
v_isSharedCheck_1527_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1527_ == 0)
{
lean_object* v_unused_1528_; lean_object* v_unused_1529_; 
v_unused_1528_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1528_);
v_unused_1529_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1529_);
v___x_1521_ = v_code_1492_;
v_isShared_1522_ = v_isSharedCheck_1527_;
goto v_resetjp_1520_;
}
else
{
lean_dec(v_code_1492_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1527_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v___x_1524_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___y_1515_);
v___x_1524_ = v___x_1521_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v_decl_1501_);
lean_ctor_set(v_reuseFailAlloc_1526_, 1, v___y_1515_);
v___x_1524_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
uint8_t v_tag_1525_; 
v_tag_1525_ = 0;
struct lean_results_1 _res = {v___x_1524_, v_tag_1525_};
return _res;
}
}
}
else
{
uint8_t v_tag_1530_; 
lean_dec(v___y_1515_);
v_tag_1530_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1530_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 2);
struct lean_results_1 _res = {v___y_1515_, v___y_1516_};
return _res;
}
}
else
{
lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1575_; 
lean_inc_ref(v_k_1503_);
lean_inc_ref(v_decl_1501_);
v_isSharedCheck_1575_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1575_ == 0)
{
lean_object* v_unused_1576_; lean_object* v_unused_1577_; 
v_unused_1576_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1576_);
v_unused_1577_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1577_);
v___x_1532_ = v_code_1492_;
v_isShared_1533_ = v_isSharedCheck_1575_;
goto v_resetjp_1531_;
}
else
{
lean_dec(v_code_1492_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1575_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
uint8_t v___x_1534_; lean_object* v___y_1535_; uint8_t v___y_1536_; 
v___x_1534_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(v_fvarId_1504_, v_k_1503_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1535_ = _res.v0;
v___y_1536_ = _res.v1;
}
if (v___y_1536_ == 0)
{
lean_object* v_fst_1537_; lean_object* v_snd_1538_; lean_object* v___y_1539_; uint8_t v___y_1540_; 
v_fst_1537_ = lean_ctor_get(v___y_1535_, 0);
lean_inc(v_fst_1537_);
v_snd_1538_ = lean_ctor_get(v___y_1535_, 1);
lean_inc(v_snd_1538_);
lean_dec(v___y_1535_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(v_origAllocId_1493_, v_fst_1537_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1539_ = _res.v0;
v___y_1540_ = _res.v1;
}
lean_dec(v_fst_1537_);
if (v___y_1540_ == 0)
{
lean_object* v_fst_1541_; lean_object* v_snd_1542_; uint8_t v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1546_; 
v_fst_1541_ = lean_ctor_get(v___y_1539_, 0);
lean_inc(v_fst_1541_);
v_snd_1542_ = lean_ctor_get(v___y_1539_, 1);
lean_inc(v_snd_1542_);
lean_dec(v___y_1539_);
v___x_1543_ = 1;
v___x_1544_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1542_, v_snd_1538_);
lean_dec(v_snd_1542_);
lean_inc_ref(v_type_1506_);
lean_inc(v_binderName_1505_);
lean_inc(v_fvarId_1504_);
if (v_isShared_1513_ == 0)
{
lean_ctor_set_tag(v___x_1512_, 0);
lean_ctor_set(v___x_1512_, 2, v_type_1506_);
lean_ctor_set(v___x_1512_, 1, v_binderName_1505_);
lean_ctor_set(v___x_1512_, 0, v_fvarId_1504_);
v___x_1546_ = v___x_1512_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v_fvarId_1504_);
lean_ctor_set(v_reuseFailAlloc_1572_, 1, v_binderName_1505_);
lean_ctor_set(v_reuseFailAlloc_1572_, 2, v_type_1506_);
v___x_1546_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
lean_object* v___x_1547_; lean_object* v___y_1548_; uint8_t v___y_1549_; 
lean_ctor_set_uint8(v___x_1546_, sizeof(void*)*3, v___x_1534_);
v___x_1547_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1547_, v_a_1497_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
if (v___y_1549_ == 0)
{
lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___y_1553_; uint8_t v___y_1554_; 
v___x_1550_ = lean_unsigned_to_nat(1u);
v___x_1551_ = lean_mk_empty_array_with_capacity(v___x_1550_);
v___x_1552_ = lean_array_push(v___x_1551_, v___x_1546_);
lean_inc_ref(v_currentRetType_1495_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFunDecl(v___x_1543_, v___y_1548_, v_currentRetType_1495_, v___x_1552_, v___x_1544_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1553_ = _res.v0;
v___y_1554_ = _res.v1;
}
if (v___y_1554_ == 0)
{
lean_object* v_fvarId_1555_; lean_object* v___y_1556_; uint8_t v___y_1557_; 
v_fvarId_1555_ = lean_ctor_get(v___y_1553_, 0);
lean_inc(v_fvarId_1555_);
lean_inc_ref(v_args_1510_);
lean_inc_ref(v_i_1508_);
lean_inc_ref(v_decl_1501_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(v_decl_1501_, v_i_1508_, v_args_1510_, v_fvarId_1555_, v_fst_1541_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1556_ = _res.v0;
v___y_1557_ = _res.v1;
}
if (v___y_1557_ == 0)
{
lean_object* v___y_1558_; uint8_t v___y_1559_; 
lean_inc(v_fvarId_1555_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(v_resetTokenId_1491_, v_i_1508_, v_updateHeader_1509_, v_args_1510_, v_fvarId_1555_, v_origAllocId_1493_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1558_ = _res.v0;
v___y_1559_ = _res.v1;
}
lean_dec(v_origAllocId_1493_);
lean_dec_ref(v_args_1510_);
lean_dec_ref(v_i_1508_);
if (v___y_1559_ == 0)
{
lean_object* v___y_1560_; uint8_t v___y_1561_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_1543_, v_decl_1501_, v_a_1497_);
v___y_1560_ = _res.v0;
v___y_1561_ = _res.v1;
}
lean_dec_ref(v_decl_1501_);
if (v___y_1561_ == 0)
{
lean_object* v___x_1562_; lean_object* v___y_1563_; uint8_t v___y_1564_; 
lean_dec(v___y_1560_);
v___x_1562_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_isSharedId_1494_, v___x_1562_, v_currentRetType_1495_, v___y_1556_, v___y_1558_);
v___y_1563_ = _res.v0;
v___y_1564_ = _res.v1;
}
if (v___y_1564_ == 0)
{
lean_object* v___x_1566_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set_tag(v___x_1532_, 2);
lean_ctor_set(v___x_1532_, 1, v___y_1563_);
lean_ctor_set(v___x_1532_, 0, v___y_1553_);
v___x_1566_ = v___x_1532_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v___y_1553_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v___y_1563_);
v___x_1566_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
uint8_t v_tag_1567_; 
v_tag_1567_ = 0;
struct lean_results_1 _res = {v___x_1566_, v_tag_1567_};
return _res;
}
}
else
{
lean_dec(v___y_1553_);
lean_del_object(v___x_1532_);
struct lean_results_1 _res = {v___y_1563_, v___y_1564_};
return _res;
}
}
else
{
uint8_t v_tag_1569_; 
lean_dec(v___y_1558_);
lean_dec(v___y_1556_);
lean_dec(v___y_1553_);
lean_del_object(v___x_1532_);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
v_tag_1569_ = 1;
struct lean_results_1 _res = {v___y_1560_, v_tag_1569_};
return _res;
}
}
else
{
lean_dec(v___y_1556_);
lean_dec(v___y_1553_);
lean_del_object(v___x_1532_);
lean_dec_ref(v_decl_1501_);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
struct lean_results_1 _res = {v___y_1558_, v___y_1559_};
return _res;
}
}
else
{
lean_dec(v___y_1553_);
lean_del_object(v___x_1532_);
lean_dec_ref(v_args_1510_);
lean_dec_ref(v_i_1508_);
lean_dec_ref(v_decl_1501_);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
struct lean_results_1 _res = {v___y_1556_, v___y_1557_};
return _res;
}
}
else
{
uint8_t v_tag_1570_; 
lean_dec(v_fst_1541_);
lean_del_object(v___x_1532_);
lean_dec_ref(v_args_1510_);
lean_dec_ref(v_i_1508_);
lean_dec_ref(v_decl_1501_);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
v_tag_1570_ = 1;
struct lean_results_1 _res = {v___y_1553_, v_tag_1570_};
return _res;
}
}
else
{
uint8_t v_tag_1571_; 
lean_dec_ref(v___x_1546_);
lean_dec_ref(v___x_1544_);
lean_dec(v_fst_1541_);
lean_del_object(v___x_1532_);
lean_dec_ref(v_args_1510_);
lean_dec_ref(v_i_1508_);
lean_dec_ref(v_decl_1501_);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
v_tag_1571_ = 1;
struct lean_results_1 _res = {v___y_1548_, v_tag_1571_};
return _res;
}
}
}
else
{
uint8_t v_tag_1573_; 
lean_dec(v_snd_1538_);
lean_del_object(v___x_1532_);
lean_del_object(v___x_1512_);
lean_dec_ref(v_args_1510_);
lean_dec_ref(v_i_1508_);
lean_dec_ref(v_decl_1501_);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
v_tag_1573_ = 1;
struct lean_results_1 _res = {v___y_1539_, v_tag_1573_};
return _res;
}
}
else
{
uint8_t v_tag_1574_; 
lean_del_object(v___x_1532_);
lean_del_object(v___x_1512_);
lean_dec_ref(v_args_1510_);
lean_dec_ref(v_i_1508_);
lean_dec_ref(v_decl_1501_);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
v_tag_1574_ = 1;
struct lean_results_1 _res = {v___y_1535_, v_tag_1574_};
return _res;
}
}
}
}
}
else
{
lean_object* v_k_1579_; lean_object* v___y_1580_; uint8_t v___y_1581_; 
lean_dec(v_value_1502_);
v_k_1579_ = lean_ctor_get(v_code_1492_, 1);
lean_inc_ref(v_k_1579_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1579_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1580_ = _res.v0;
v___y_1581_ = _res.v1;
}
if (v___y_1581_ == 0)
{
size_t v___x_1582_; size_t v___x_1583_; uint8_t v___x_1584_; 
v___x_1582_ = lean_ptr_addr(v_k_1579_);
v___x_1583_ = lean_ptr_addr(v___y_1580_);
v___x_1584_ = lean_usize_dec_eq(v___x_1582_, v___x_1583_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1592_; 
lean_inc_ref(v_decl_1501_);
v_isSharedCheck_1592_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1592_ == 0)
{
lean_object* v_unused_1593_; lean_object* v_unused_1594_; 
v_unused_1593_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1593_);
v_unused_1594_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1594_);
v___x_1586_ = v_code_1492_;
v_isShared_1587_ = v_isSharedCheck_1592_;
goto v_resetjp_1585_;
}
else
{
lean_dec(v_code_1492_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1592_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v___x_1589_; 
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 1, v___y_1580_);
v___x_1589_ = v___x_1586_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_decl_1501_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v___y_1580_);
v___x_1589_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
uint8_t v_tag_1590_; 
v_tag_1590_ = 0;
struct lean_results_1 _res = {v___x_1589_, v_tag_1590_};
return _res;
}
}
}
else
{
uint8_t v_tag_1595_; 
lean_dec(v___y_1580_);
v_tag_1595_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1595_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 2);
struct lean_results_1 _res = {v___y_1580_, v___y_1581_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_1596_; lean_object* v_k_1597_; lean_object* v_params_1598_; lean_object* v_type_1599_; lean_object* v_value_1600_; uint8_t v___x_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; 
v_decl_1596_ = lean_ctor_get(v_code_1492_, 0);
v_k_1597_ = lean_ctor_get(v_code_1492_, 1);
v_params_1598_ = lean_ctor_get(v_decl_1596_, 2);
v_type_1599_ = lean_ctor_get(v_decl_1596_, 3);
v_value_1600_ = lean_ctor_get(v_decl_1596_, 4);
v___x_1601_ = 1;
lean_inc_ref(v_type_1599_);
lean_inc(v_isSharedId_1494_);
lean_inc(v_origAllocId_1493_);
lean_inc_ref(v_value_1600_);
lean_inc(v_resetTokenId_1491_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_value_1600_, v_origAllocId_1493_, v_isSharedId_1494_, v_type_1599_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1602_ = _res.v0;
v___y_1603_ = _res.v1;
}
if (v___y_1603_ == 0)
{
lean_object* v___y_1604_; uint8_t v___y_1605_; 
lean_inc_ref(v_params_1598_);
lean_inc_ref(v_type_1599_);
lean_inc_ref(v_decl_1596_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1601_, v_decl_1596_, v_type_1599_, v_params_1598_, v___y_1602_, v_a_1497_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
if (v___y_1605_ == 0)
{
lean_object* v___y_1606_; uint8_t v___y_1607_; 
lean_inc_ref(v_k_1597_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1597_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1606_ = _res.v0;
v___y_1607_ = _res.v1;
}
if (v___y_1607_ == 0)
{
size_t v___x_1608_; size_t v___x_1609_; uint8_t v___x_1610_; 
v___x_1608_ = lean_ptr_addr(v_k_1597_);
v___x_1609_ = lean_ptr_addr(v___y_1606_);
v___x_1610_ = lean_usize_dec_eq(v___x_1608_, v___x_1609_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1618_; 
v_isSharedCheck_1618_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1618_ == 0)
{
lean_object* v_unused_1619_; lean_object* v_unused_1620_; 
v_unused_1619_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1619_);
v_unused_1620_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1620_);
v___x_1612_ = v_code_1492_;
v_isShared_1613_ = v_isSharedCheck_1618_;
goto v_resetjp_1611_;
}
else
{
lean_dec(v_code_1492_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1618_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 1, v___y_1606_);
lean_ctor_set(v___x_1612_, 0, v___y_1604_);
v___x_1615_ = v___x_1612_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___y_1604_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v___y_1606_);
v___x_1615_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
uint8_t v_tag_1616_; 
v_tag_1616_ = 0;
struct lean_results_1 _res = {v___x_1615_, v_tag_1616_};
return _res;
}
}
}
else
{
size_t v___x_1621_; size_t v___x_1622_; uint8_t v___x_1623_; 
v___x_1621_ = lean_ptr_addr(v_decl_1596_);
v___x_1622_ = lean_ptr_addr(v___y_1604_);
v___x_1623_ = lean_usize_dec_eq(v___x_1621_, v___x_1622_);
if (v___x_1623_ == 0)
{
lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1631_; 
v_isSharedCheck_1631_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1631_ == 0)
{
lean_object* v_unused_1632_; lean_object* v_unused_1633_; 
v_unused_1632_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1632_);
v_unused_1633_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1633_);
v___x_1625_ = v_code_1492_;
v_isShared_1626_ = v_isSharedCheck_1631_;
goto v_resetjp_1624_;
}
else
{
lean_dec(v_code_1492_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1631_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1628_; 
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 1, v___y_1606_);
lean_ctor_set(v___x_1625_, 0, v___y_1604_);
v___x_1628_ = v___x_1625_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v___y_1604_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v___y_1606_);
v___x_1628_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
uint8_t v_tag_1629_; 
v_tag_1629_ = 0;
struct lean_results_1 _res = {v___x_1628_, v_tag_1629_};
return _res;
}
}
}
else
{
uint8_t v_tag_1634_; 
lean_dec(v___y_1606_);
lean_dec(v___y_1604_);
v_tag_1634_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1634_};
return _res;
}
}
}
else
{
lean_dec(v___y_1604_);
lean_dec_ref_known(v_code_1492_, 2);
struct lean_results_1 _res = {v___y_1606_, v___y_1607_};
return _res;
}
}
else
{
uint8_t v_tag_1635_; 
lean_dec_ref_known(v_code_1492_, 2);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
v_tag_1635_ = 1;
struct lean_results_1 _res = {v___y_1604_, v_tag_1635_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 2);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
struct lean_results_1 _res = {v___y_1602_, v___y_1603_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1636_; lean_object* v_typeName_1637_; lean_object* v_resultType_1638_; lean_object* v_discr_1639_; lean_object* v_alts_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1664_; 
lean_dec_ref(v_currentRetType_1495_);
v_cases_1636_ = lean_ctor_get(v_code_1492_, 0);
lean_inc_ref(v_cases_1636_);
v_typeName_1637_ = lean_ctor_get(v_cases_1636_, 0);
v_resultType_1638_ = lean_ctor_get(v_cases_1636_, 1);
v_discr_1639_ = lean_ctor_get(v_cases_1636_, 2);
v_alts_1640_ = lean_ctor_get(v_cases_1636_, 3);
v_isSharedCheck_1664_ = !lean_is_exclusive(v_cases_1636_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1642_ = v_cases_1636_;
v_isShared_1643_ = v_isSharedCheck_1664_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_alts_1640_);
lean_inc(v_discr_1639_);
lean_inc(v_resultType_1638_);
lean_inc(v_typeName_1637_);
lean_dec(v_cases_1636_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1664_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1644_; lean_object* v___y_1645_; uint8_t v___y_1646_; 
v___x_1644_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1640_);
lean_inc_ref(v_resultType_1638_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(v_resetTokenId_1491_, v_origAllocId_1493_, v_isSharedId_1494_, v_resultType_1638_, v___x_1644_, v_alts_1640_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1645_ = _res.v0;
v___y_1646_ = _res.v1;
}
if (v___y_1646_ == 0)
{
size_t v___x_1647_; size_t v___x_1648_; uint8_t v___x_1649_; 
v___x_1647_ = lean_ptr_addr(v_alts_1640_);
lean_dec_ref(v_alts_1640_);
v___x_1648_ = lean_ptr_addr(v___y_1645_);
v___x_1649_ = lean_usize_dec_eq(v___x_1647_, v___x_1648_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1660_; 
v_isSharedCheck_1660_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1660_ == 0)
{
lean_object* v_unused_1661_; 
v_unused_1661_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1661_);
v___x_1651_ = v_code_1492_;
v_isShared_1652_ = v_isSharedCheck_1660_;
goto v_resetjp_1650_;
}
else
{
lean_dec(v_code_1492_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1660_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___x_1654_; 
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 3, v___y_1645_);
v___x_1654_ = v___x_1642_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_typeName_1637_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_resultType_1638_);
lean_ctor_set(v_reuseFailAlloc_1659_, 2, v_discr_1639_);
lean_ctor_set(v_reuseFailAlloc_1659_, 3, v___y_1645_);
v___x_1654_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
lean_object* v___x_1656_; 
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 0, v___x_1654_);
v___x_1656_ = v___x_1651_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v___x_1654_);
v___x_1656_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
uint8_t v_tag_1657_; 
v_tag_1657_ = 0;
struct lean_results_1 _res = {v___x_1656_, v_tag_1657_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1662_; 
lean_dec(v___y_1645_);
lean_del_object(v___x_1642_);
lean_dec(v_discr_1639_);
lean_dec_ref(v_resultType_1638_);
lean_dec(v_typeName_1637_);
v_tag_1662_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1662_};
return _res;
}
}
else
{
uint8_t v_tag_1663_; 
lean_del_object(v___x_1642_);
lean_dec_ref(v_alts_1640_);
lean_dec(v_discr_1639_);
lean_dec_ref(v_resultType_1638_);
lean_dec(v_typeName_1637_);
lean_dec_ref_known(v_code_1492_, 1);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v___y_1645_, v_tag_1663_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_1665_; lean_object* v_i_1666_; lean_object* v_y_1667_; lean_object* v_k_1668_; lean_object* v___y_1669_; uint8_t v___y_1670_; 
v_fvarId_1665_ = lean_ctor_get(v_code_1492_, 0);
v_i_1666_ = lean_ctor_get(v_code_1492_, 1);
v_y_1667_ = lean_ctor_get(v_code_1492_, 2);
v_k_1668_ = lean_ctor_get(v_code_1492_, 3);
lean_inc_ref(v_k_1668_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1668_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1669_ = _res.v0;
v___y_1670_ = _res.v1;
}
if (v___y_1670_ == 0)
{
size_t v___x_1671_; size_t v___x_1672_; uint8_t v___x_1673_; 
v___x_1671_ = lean_ptr_addr(v_k_1668_);
v___x_1672_ = lean_ptr_addr(v___y_1669_);
v___x_1673_ = lean_usize_dec_eq(v___x_1671_, v___x_1672_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1681_; 
lean_inc(v_y_1667_);
lean_inc(v_i_1666_);
lean_inc(v_fvarId_1665_);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1681_ == 0)
{
lean_object* v_unused_1682_; lean_object* v_unused_1683_; lean_object* v_unused_1684_; lean_object* v_unused_1685_; 
v_unused_1682_ = lean_ctor_get(v_code_1492_, 3);
lean_dec(v_unused_1682_);
v_unused_1683_ = lean_ctor_get(v_code_1492_, 2);
lean_dec(v_unused_1683_);
v_unused_1684_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1684_);
v_unused_1685_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1685_);
v___x_1675_ = v_code_1492_;
v_isShared_1676_ = v_isSharedCheck_1681_;
goto v_resetjp_1674_;
}
else
{
lean_dec(v_code_1492_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1681_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
lean_object* v___x_1678_; 
if (v_isShared_1676_ == 0)
{
lean_ctor_set(v___x_1675_, 3, v___y_1669_);
v___x_1678_ = v___x_1675_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_fvarId_1665_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v_i_1666_);
lean_ctor_set(v_reuseFailAlloc_1680_, 2, v_y_1667_);
lean_ctor_set(v_reuseFailAlloc_1680_, 3, v___y_1669_);
v___x_1678_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
uint8_t v_tag_1679_; 
v_tag_1679_ = 0;
struct lean_results_1 _res = {v___x_1678_, v_tag_1679_};
return _res;
}
}
}
else
{
uint8_t v_tag_1686_; 
lean_dec(v___y_1669_);
v_tag_1686_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1686_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 4);
struct lean_results_1 _res = {v___y_1669_, v___y_1670_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_1687_; lean_object* v_i_1688_; lean_object* v_y_1689_; lean_object* v_k_1690_; lean_object* v___y_1691_; uint8_t v___y_1692_; 
v_fvarId_1687_ = lean_ctor_get(v_code_1492_, 0);
v_i_1688_ = lean_ctor_get(v_code_1492_, 1);
v_y_1689_ = lean_ctor_get(v_code_1492_, 2);
v_k_1690_ = lean_ctor_get(v_code_1492_, 3);
lean_inc_ref(v_k_1690_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1690_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1691_ = _res.v0;
v___y_1692_ = _res.v1;
}
if (v___y_1692_ == 0)
{
size_t v___x_1693_; size_t v___x_1694_; uint8_t v___x_1695_; 
v___x_1693_ = lean_ptr_addr(v_k_1690_);
v___x_1694_ = lean_ptr_addr(v___y_1691_);
v___x_1695_ = lean_usize_dec_eq(v___x_1693_, v___x_1694_);
if (v___x_1695_ == 0)
{
lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1703_; 
lean_inc(v_y_1689_);
lean_inc(v_i_1688_);
lean_inc(v_fvarId_1687_);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1703_ == 0)
{
lean_object* v_unused_1704_; lean_object* v_unused_1705_; lean_object* v_unused_1706_; lean_object* v_unused_1707_; 
v_unused_1704_ = lean_ctor_get(v_code_1492_, 3);
lean_dec(v_unused_1704_);
v_unused_1705_ = lean_ctor_get(v_code_1492_, 2);
lean_dec(v_unused_1705_);
v_unused_1706_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1706_);
v_unused_1707_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1707_);
v___x_1697_ = v_code_1492_;
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
else
{
lean_dec(v_code_1492_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1700_; 
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 3, v___y_1691_);
v___x_1700_ = v___x_1697_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_fvarId_1687_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_i_1688_);
lean_ctor_set(v_reuseFailAlloc_1702_, 2, v_y_1689_);
lean_ctor_set(v_reuseFailAlloc_1702_, 3, v___y_1691_);
v___x_1700_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
uint8_t v_tag_1701_; 
v_tag_1701_ = 0;
struct lean_results_1 _res = {v___x_1700_, v_tag_1701_};
return _res;
}
}
}
else
{
uint8_t v_tag_1708_; 
lean_dec(v___y_1691_);
v_tag_1708_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1708_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 4);
struct lean_results_1 _res = {v___y_1691_, v___y_1692_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_1709_; lean_object* v_i_1710_; lean_object* v_offset_1711_; lean_object* v_y_1712_; lean_object* v_ty_1713_; lean_object* v_k_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; 
v_fvarId_1709_ = lean_ctor_get(v_code_1492_, 0);
v_i_1710_ = lean_ctor_get(v_code_1492_, 1);
v_offset_1711_ = lean_ctor_get(v_code_1492_, 2);
v_y_1712_ = lean_ctor_get(v_code_1492_, 3);
v_ty_1713_ = lean_ctor_get(v_code_1492_, 4);
v_k_1714_ = lean_ctor_get(v_code_1492_, 5);
lean_inc_ref(v_k_1714_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1714_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
if (v___y_1716_ == 0)
{
size_t v___x_1717_; size_t v___x_1718_; uint8_t v___x_1719_; 
v___x_1717_ = lean_ptr_addr(v_k_1714_);
v___x_1718_ = lean_ptr_addr(v___y_1715_);
v___x_1719_ = lean_usize_dec_eq(v___x_1717_, v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1727_; 
lean_inc_ref(v_ty_1713_);
lean_inc(v_y_1712_);
lean_inc(v_offset_1711_);
lean_inc(v_i_1710_);
lean_inc(v_fvarId_1709_);
v_isSharedCheck_1727_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1727_ == 0)
{
lean_object* v_unused_1728_; lean_object* v_unused_1729_; lean_object* v_unused_1730_; lean_object* v_unused_1731_; lean_object* v_unused_1732_; lean_object* v_unused_1733_; 
v_unused_1728_ = lean_ctor_get(v_code_1492_, 5);
lean_dec(v_unused_1728_);
v_unused_1729_ = lean_ctor_get(v_code_1492_, 4);
lean_dec(v_unused_1729_);
v_unused_1730_ = lean_ctor_get(v_code_1492_, 3);
lean_dec(v_unused_1730_);
v_unused_1731_ = lean_ctor_get(v_code_1492_, 2);
lean_dec(v_unused_1731_);
v_unused_1732_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1732_);
v_unused_1733_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1733_);
v___x_1721_ = v_code_1492_;
v_isShared_1722_ = v_isSharedCheck_1727_;
goto v_resetjp_1720_;
}
else
{
lean_dec(v_code_1492_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1727_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1724_; 
if (v_isShared_1722_ == 0)
{
lean_ctor_set(v___x_1721_, 5, v___y_1715_);
v___x_1724_ = v___x_1721_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v_fvarId_1709_);
lean_ctor_set(v_reuseFailAlloc_1726_, 1, v_i_1710_);
lean_ctor_set(v_reuseFailAlloc_1726_, 2, v_offset_1711_);
lean_ctor_set(v_reuseFailAlloc_1726_, 3, v_y_1712_);
lean_ctor_set(v_reuseFailAlloc_1726_, 4, v_ty_1713_);
lean_ctor_set(v_reuseFailAlloc_1726_, 5, v___y_1715_);
v___x_1724_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
uint8_t v_tag_1725_; 
v_tag_1725_ = 0;
struct lean_results_1 _res = {v___x_1724_, v_tag_1725_};
return _res;
}
}
}
else
{
uint8_t v_tag_1734_; 
lean_dec(v___y_1715_);
v_tag_1734_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1734_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 6);
struct lean_results_1 _res = {v___y_1715_, v___y_1716_};
return _res;
}
}
case 10:
{
lean_object* v_fvarId_1735_; lean_object* v_cidx_1736_; lean_object* v_k_1737_; lean_object* v___y_1738_; uint8_t v___y_1739_; 
v_fvarId_1735_ = lean_ctor_get(v_code_1492_, 0);
v_cidx_1736_ = lean_ctor_get(v_code_1492_, 1);
v_k_1737_ = lean_ctor_get(v_code_1492_, 2);
lean_inc_ref(v_k_1737_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1737_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
if (v___y_1739_ == 0)
{
size_t v___x_1740_; size_t v___x_1741_; uint8_t v___x_1742_; 
v___x_1740_ = lean_ptr_addr(v_k_1737_);
v___x_1741_ = lean_ptr_addr(v___y_1738_);
v___x_1742_ = lean_usize_dec_eq(v___x_1740_, v___x_1741_);
if (v___x_1742_ == 0)
{
lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1750_; 
lean_inc(v_cidx_1736_);
lean_inc(v_fvarId_1735_);
v_isSharedCheck_1750_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1750_ == 0)
{
lean_object* v_unused_1751_; lean_object* v_unused_1752_; lean_object* v_unused_1753_; 
v_unused_1751_ = lean_ctor_get(v_code_1492_, 2);
lean_dec(v_unused_1751_);
v_unused_1752_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1752_);
v_unused_1753_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1753_);
v___x_1744_ = v_code_1492_;
v_isShared_1745_ = v_isSharedCheck_1750_;
goto v_resetjp_1743_;
}
else
{
lean_dec(v_code_1492_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1750_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1747_; 
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 2, v___y_1738_);
v___x_1747_ = v___x_1744_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v_fvarId_1735_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v_cidx_1736_);
lean_ctor_set(v_reuseFailAlloc_1749_, 2, v___y_1738_);
v___x_1747_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
uint8_t v_tag_1748_; 
v_tag_1748_ = 0;
struct lean_results_1 _res = {v___x_1747_, v_tag_1748_};
return _res;
}
}
}
else
{
uint8_t v_tag_1754_; 
lean_dec(v___y_1738_);
v_tag_1754_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1754_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 3);
struct lean_results_1 _res = {v___y_1738_, v___y_1739_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_1755_; lean_object* v_n_1756_; uint8_t v_check_1757_; uint8_t v_persistent_1758_; lean_object* v_k_1759_; lean_object* v___y_1760_; uint8_t v___y_1761_; 
v_fvarId_1755_ = lean_ctor_get(v_code_1492_, 0);
v_n_1756_ = lean_ctor_get(v_code_1492_, 1);
v_check_1757_ = lean_ctor_get_uint8(v_code_1492_, sizeof(void*)*3);
v_persistent_1758_ = lean_ctor_get_uint8(v_code_1492_, sizeof(void*)*3 + 1);
v_k_1759_ = lean_ctor_get(v_code_1492_, 2);
lean_inc_ref(v_k_1759_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1759_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1760_ = _res.v0;
v___y_1761_ = _res.v1;
}
if (v___y_1761_ == 0)
{
size_t v___x_1762_; size_t v___x_1763_; uint8_t v___x_1764_; 
v___x_1762_ = lean_ptr_addr(v_k_1759_);
v___x_1763_ = lean_ptr_addr(v___y_1760_);
v___x_1764_ = lean_usize_dec_eq(v___x_1762_, v___x_1763_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1772_; 
lean_inc(v_n_1756_);
lean_inc(v_fvarId_1755_);
v_isSharedCheck_1772_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1772_ == 0)
{
lean_object* v_unused_1773_; lean_object* v_unused_1774_; lean_object* v_unused_1775_; 
v_unused_1773_ = lean_ctor_get(v_code_1492_, 2);
lean_dec(v_unused_1773_);
v_unused_1774_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1774_);
v_unused_1775_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1775_);
v___x_1766_ = v_code_1492_;
v_isShared_1767_ = v_isSharedCheck_1772_;
goto v_resetjp_1765_;
}
else
{
lean_dec(v_code_1492_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1772_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1769_; 
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 2, v___y_1760_);
v___x_1769_ = v___x_1766_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_fvarId_1755_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_n_1756_);
lean_ctor_set(v_reuseFailAlloc_1771_, 2, v___y_1760_);
lean_ctor_set_uint8(v_reuseFailAlloc_1771_, sizeof(void*)*3, v_check_1757_);
lean_ctor_set_uint8(v_reuseFailAlloc_1771_, sizeof(void*)*3 + 1, v_persistent_1758_);
v___x_1769_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
uint8_t v_tag_1770_; 
v_tag_1770_ = 0;
struct lean_results_1 _res = {v___x_1769_, v_tag_1770_};
return _res;
}
}
}
else
{
uint8_t v_tag_1776_; 
lean_dec(v___y_1760_);
v_tag_1776_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1776_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 3);
struct lean_results_1 _res = {v___y_1760_, v___y_1761_};
return _res;
}
}
case 12:
{
lean_object* v_fvarId_1777_; lean_object* v_n_1778_; uint8_t v_check_1779_; uint8_t v_persistent_1780_; lean_object* v_objs_x3f_1781_; lean_object* v_k_1782_; uint8_t v___x_1783_; 
v_fvarId_1777_ = lean_ctor_get(v_code_1492_, 0);
v_n_1778_ = lean_ctor_get(v_code_1492_, 1);
v_check_1779_ = lean_ctor_get_uint8(v_code_1492_, sizeof(void*)*4);
v_persistent_1780_ = lean_ctor_get_uint8(v_code_1492_, sizeof(void*)*4 + 1);
v_objs_x3f_1781_ = lean_ctor_get(v_code_1492_, 2);
v_k_1782_ = lean_ctor_get(v_code_1492_, 3);
v___x_1783_ = l_Lean_instBEqFVarId_beq(v_resetTokenId_1491_, v_fvarId_1777_);
if (v___x_1783_ == 0)
{
lean_object* v___y_1784_; uint8_t v___y_1785_; 
lean_inc_ref(v_k_1782_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1782_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1784_ = _res.v0;
v___y_1785_ = _res.v1;
}
if (v___y_1785_ == 0)
{
size_t v___x_1786_; size_t v___x_1787_; uint8_t v___x_1788_; 
v___x_1786_ = lean_ptr_addr(v_k_1782_);
v___x_1787_ = lean_ptr_addr(v___y_1784_);
v___x_1788_ = lean_usize_dec_eq(v___x_1786_, v___x_1787_);
if (v___x_1788_ == 0)
{
lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1796_; 
lean_inc(v_objs_x3f_1781_);
lean_inc(v_n_1778_);
lean_inc(v_fvarId_1777_);
v_isSharedCheck_1796_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1796_ == 0)
{
lean_object* v_unused_1797_; lean_object* v_unused_1798_; lean_object* v_unused_1799_; lean_object* v_unused_1800_; 
v_unused_1797_ = lean_ctor_get(v_code_1492_, 3);
lean_dec(v_unused_1797_);
v_unused_1798_ = lean_ctor_get(v_code_1492_, 2);
lean_dec(v_unused_1798_);
v_unused_1799_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1799_);
v_unused_1800_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1800_);
v___x_1790_ = v_code_1492_;
v_isShared_1791_ = v_isSharedCheck_1796_;
goto v_resetjp_1789_;
}
else
{
lean_dec(v_code_1492_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1796_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v___x_1793_; 
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 3, v___y_1784_);
v___x_1793_ = v___x_1790_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v_fvarId_1777_);
lean_ctor_set(v_reuseFailAlloc_1795_, 1, v_n_1778_);
lean_ctor_set(v_reuseFailAlloc_1795_, 2, v_objs_x3f_1781_);
lean_ctor_set(v_reuseFailAlloc_1795_, 3, v___y_1784_);
lean_ctor_set_uint8(v_reuseFailAlloc_1795_, sizeof(void*)*4, v_check_1779_);
lean_ctor_set_uint8(v_reuseFailAlloc_1795_, sizeof(void*)*4 + 1, v_persistent_1780_);
v___x_1793_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
uint8_t v_tag_1794_; 
v_tag_1794_ = 0;
struct lean_results_1 _res = {v___x_1793_, v_tag_1794_};
return _res;
}
}
}
else
{
uint8_t v_tag_1801_; 
lean_dec(v___y_1784_);
v_tag_1801_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1801_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 4);
struct lean_results_1 _res = {v___y_1784_, v___y_1785_};
return _res;
}
}
else
{
lean_object* v___x_1802_; uint8_t v___x_1803_; 
lean_inc_ref(v_k_1782_);
lean_inc(v_n_1778_);
lean_dec_ref_known(v_code_1492_, 4);
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
v___x_1802_ = lean_unsigned_to_nat(1u);
v___x_1803_ = lean_nat_dec_eq(v_n_1778_, v___x_1802_);
lean_dec(v_n_1778_);
if (v___x_1803_ == 0)
{
lean_object* v___x_1804_; 
lean_dec_ref(v_k_1782_);
lean_dec(v_resetTokenId_1491_);
v___x_1804_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(v___x_1804_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
}
else
{
lean_object* v___x_1807_; uint8_t v_tag_1808_; 
v___x_1807_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1807_, 0, v_resetTokenId_1491_);
lean_ctor_set(v___x_1807_, 1, v_k_1782_);
v_tag_1808_ = 0;
struct lean_results_1 _res = {v___x_1807_, v_tag_1808_};
return _res;
}
}
}
case 13:
{
lean_object* v_fvarId_1809_; lean_object* v_k_1810_; lean_object* v___y_1811_; uint8_t v___y_1812_; 
v_fvarId_1809_ = lean_ctor_get(v_code_1492_, 0);
v_k_1810_ = lean_ctor_get(v_code_1492_, 1);
lean_inc_ref(v_k_1810_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1810_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
if (v___y_1812_ == 0)
{
size_t v___x_1813_; size_t v___x_1814_; uint8_t v___x_1815_; 
v___x_1813_ = lean_ptr_addr(v_k_1810_);
v___x_1814_ = lean_ptr_addr(v___y_1811_);
v___x_1815_ = lean_usize_dec_eq(v___x_1813_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1823_; 
lean_inc(v_fvarId_1809_);
v_isSharedCheck_1823_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1823_ == 0)
{
lean_object* v_unused_1824_; lean_object* v_unused_1825_; 
v_unused_1824_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1824_);
v_unused_1825_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1825_);
v___x_1817_ = v_code_1492_;
v_isShared_1818_ = v_isSharedCheck_1823_;
goto v_resetjp_1816_;
}
else
{
lean_dec(v_code_1492_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1823_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1820_; 
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 1, v___y_1811_);
v___x_1820_ = v___x_1817_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_fvarId_1809_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v___y_1811_);
v___x_1820_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
uint8_t v_tag_1821_; 
v_tag_1821_ = 0;
struct lean_results_1 _res = {v___x_1820_, v_tag_1821_};
return _res;
}
}
}
else
{
uint8_t v_tag_1826_; 
lean_dec(v___y_1811_);
v_tag_1826_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1826_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 2);
struct lean_results_1 _res = {v___y_1811_, v___y_1812_};
return _res;
}
}
case 14:
{
lean_object* v_results_1827_; lean_object* v_fn_1828_; lean_object* v_args_1829_; lean_object* v_k_1830_; lean_object* v___y_1831_; uint8_t v___y_1832_; 
v_results_1827_ = lean_ctor_get(v_code_1492_, 0);
v_fn_1828_ = lean_ctor_get(v_code_1492_, 1);
v_args_1829_ = lean_ctor_get(v_code_1492_, 2);
v_k_1830_ = lean_ctor_get(v_code_1492_, 3);
lean_inc_ref(v_k_1830_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1491_, v_k_1830_, v_origAllocId_1493_, v_isSharedId_1494_, v_currentRetType_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
if (v___y_1832_ == 0)
{
size_t v___x_1833_; size_t v___x_1834_; uint8_t v___x_1835_; 
v___x_1833_ = lean_ptr_addr(v_k_1830_);
v___x_1834_ = lean_ptr_addr(v___y_1831_);
v___x_1835_ = lean_usize_dec_eq(v___x_1833_, v___x_1834_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1843_; 
lean_inc_ref(v_args_1829_);
lean_inc(v_fn_1828_);
lean_inc_ref(v_results_1827_);
v_isSharedCheck_1843_ = !lean_is_exclusive(v_code_1492_);
if (v_isSharedCheck_1843_ == 0)
{
lean_object* v_unused_1844_; lean_object* v_unused_1845_; lean_object* v_unused_1846_; lean_object* v_unused_1847_; 
v_unused_1844_ = lean_ctor_get(v_code_1492_, 3);
lean_dec(v_unused_1844_);
v_unused_1845_ = lean_ctor_get(v_code_1492_, 2);
lean_dec(v_unused_1845_);
v_unused_1846_ = lean_ctor_get(v_code_1492_, 1);
lean_dec(v_unused_1846_);
v_unused_1847_ = lean_ctor_get(v_code_1492_, 0);
lean_dec(v_unused_1847_);
v___x_1837_ = v_code_1492_;
v_isShared_1838_ = v_isSharedCheck_1843_;
goto v_resetjp_1836_;
}
else
{
lean_dec(v_code_1492_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1843_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v___x_1840_; 
if (v_isShared_1838_ == 0)
{
lean_ctor_set(v___x_1837_, 3, v___y_1831_);
v___x_1840_ = v___x_1837_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_results_1827_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v_fn_1828_);
lean_ctor_set(v_reuseFailAlloc_1842_, 2, v_args_1829_);
lean_ctor_set(v_reuseFailAlloc_1842_, 3, v___y_1831_);
v___x_1840_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
uint8_t v_tag_1841_; 
v_tag_1841_ = 0;
struct lean_results_1 _res = {v___x_1840_, v_tag_1841_};
return _res;
}
}
}
else
{
uint8_t v_tag_1848_; 
lean_dec(v___y_1831_);
v_tag_1848_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1848_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1492_, 4);
struct lean_results_1 _res = {v___y_1831_, v___y_1832_};
return _res;
}
}
default: 
{
uint8_t v_tag_1849_; 
lean_dec_ref(v_currentRetType_1495_);
lean_dec(v_isSharedId_1494_);
lean_dec(v_origAllocId_1493_);
lean_dec(v_resetTokenId_1491_);
v_tag_1849_ = 0;
struct lean_results_1 _res = {v_code_1492_, v_tag_1849_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(lean_object* v_resetTokenId_1850_, lean_object* v_origAllocId_1851_, lean_object* v_isSharedId_1852_, lean_object* v_resultType_1853_, lean_object* v_x_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1850_, v_x_1854_, v_origAllocId_1851_, v_isSharedId_1852_, v_resultType_1853_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___boxed(lean_object* v_resetTokenId_1862_, lean_object* v_origAllocId_1863_, lean_object* v_isSharedId_1864_, lean_object* v_resultType_1865_, lean_object* v_i_1866_, lean_object* v_as_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_){
_start:
{
lean_object* v_res_1873_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(v_resetTokenId_1862_, v_origAllocId_1863_, v_isSharedId_1864_, v_resultType_1865_, v_i_1866_, v_as_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
v_res_1873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1873_, 0, _res.v0);
}
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___boxed(lean_object* v_resetTokenId_1874_, lean_object* v_code_1875_, lean_object* v_origAllocId_1876_, lean_object* v_isSharedId_1877_, lean_object* v_currentRetType_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_){
_start:
{
lean_object* v_res_1884_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1874_, v_code_1875_, v_origAllocId_1876_, v_isSharedId_1877_, v_currentRetType_1878_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_);
v_res_1884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1884_, 0, _res.v0);
}
lean_dec(v_a_1882_);
lean_dec_ref(v_a_1881_);
lean_dec(v_a_1880_);
lean_dec_ref(v_a_1879_);
return v_res_1884_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(lean_object* v_currentRetType_1894_, lean_object* v_ds_1895_, lean_object* v_decl_1896_, lean_object* v_nFields_1897_, lean_object* v_origAllocId_1898_, lean_object* v_k_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_){
_start:
{
lean_object* v___y_1905_; uint8_t v___y_1906_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(v_nFields_1897_, v_origAllocId_1898_, v_ds_1895_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
lean_object* v_fst_1907_; lean_object* v_snd_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1968_; 
v_fst_1907_ = lean_ctor_get(v___y_1905_, 0);
v_snd_1908_ = lean_ctor_get(v___y_1905_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___y_1905_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1910_ = v___y_1905_;
v_isShared_1911_ = v_isSharedCheck_1968_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_snd_1908_);
lean_inc(v_fst_1907_);
lean_dec(v___y_1905_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1968_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1912_; lean_object* v___y_1913_; uint8_t v___y_1914_; 
v___x_1912_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1912_, v_a_1901_);
v___y_1913_ = _res.v0;
v___y_1914_ = _res.v1;
}
if (v___y_1914_ == 0)
{
uint8_t v___x_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; lean_object* v___y_1918_; uint8_t v___y_1919_; 
v___x_1915_ = 1;
v___x_1916_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4);
v___x_1917_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkParam(v___x_1915_, v___y_1913_, v___x_1916_, v___x_1917_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1918_ = _res.v0;
v___y_1919_ = _res.v1;
}
if (v___y_1919_ == 0)
{
lean_object* v_fvarId_1920_; lean_object* v_binderName_1921_; lean_object* v_fvarId_1922_; lean_object* v___y_1923_; uint8_t v___y_1924_; 
v_fvarId_1920_ = lean_ctor_get(v_decl_1896_, 0);
v_binderName_1921_ = lean_ctor_get(v_decl_1896_, 1);
v_fvarId_1922_ = lean_ctor_get(v___y_1918_, 0);
lean_inc_ref(v_currentRetType_1894_);
lean_inc(v_fvarId_1922_);
lean_inc(v_origAllocId_1898_);
lean_inc(v_fvarId_1920_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_fvarId_1920_, v_k_1899_, v_origAllocId_1898_, v_fvarId_1922_, v_currentRetType_1894_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1923_ = _res.v0;
v___y_1924_ = _res.v1;
}
if (v___y_1924_ == 0)
{
lean_object* v___x_1925_; lean_object* v___y_1926_; uint8_t v___y_1927_; 
v___x_1925_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
lean_inc_ref(v_currentRetType_1894_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v___y_1923_, v___x_1925_, v_currentRetType_1894_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1926_ = _res.v0;
v___y_1927_ = _res.v1;
}
if (v___y_1927_ == 0)
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___y_1931_; uint8_t v___y_1932_; 
v___x_1928_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4);
lean_inc(v_binderName_1921_);
lean_inc(v_fvarId_1920_);
v___x_1929_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1929_, 0, v_fvarId_1920_);
lean_ctor_set(v___x_1929_, 1, v_binderName_1921_);
lean_ctor_set(v___x_1929_, 2, v___x_1928_);
lean_ctor_set_uint8(v___x_1929_, sizeof(void*)*3, v___x_1917_);
v___x_1930_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__3));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1930_, v_a_1901_);
v___y_1931_ = _res.v0;
v___y_1932_ = _res.v1;
}
if (v___y_1932_ == 0)
{
lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___y_1937_; uint8_t v___y_1938_; 
v___x_1933_ = lean_unsigned_to_nat(2u);
v___x_1934_ = lean_mk_empty_array_with_capacity(v___x_1933_);
v___x_1935_ = lean_array_push(v___x_1934_, v___x_1929_);
v___x_1936_ = lean_array_push(v___x_1935_, v___y_1918_);
lean_inc_ref(v_currentRetType_1894_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFunDecl(v___x_1915_, v___y_1931_, v_currentRetType_1894_, v___x_1936_, v___y_1926_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1937_ = _res.v0;
v___y_1938_ = _res.v1;
}
if (v___y_1938_ == 0)
{
lean_object* v___x_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; 
v___x_1939_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__5));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1939_, v_a_1901_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
if (v___y_1941_ == 0)
{
lean_object* v___x_1942_; lean_object* v___y_1943_; uint8_t v___y_1944_; 
lean_inc(v_origAllocId_1898_);
v___x_1942_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v___x_1942_, 0, v_origAllocId_1898_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1915_, v___y_1940_, v___x_1916_, v___x_1942_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1943_ = _res.v0;
v___y_1944_ = _res.v1;
}
if (v___y_1944_ == 0)
{
lean_object* v_fvarId_1945_; lean_object* v_fvarId_1946_; lean_object* v___y_1947_; uint8_t v___y_1948_; 
v_fvarId_1945_ = lean_ctor_get(v___y_1937_, 0);
v_fvarId_1946_ = lean_ctor_get(v___y_1943_, 0);
lean_inc(v_fvarId_1946_);
lean_inc(v_fvarId_1945_);
lean_inc(v_origAllocId_1898_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(v_origAllocId_1898_, v_snd_1908_, v_fvarId_1945_, v_fvarId_1946_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1947_ = _res.v0;
v___y_1948_ = _res.v1;
}
if (v___y_1948_ == 0)
{
lean_object* v___y_1949_; uint8_t v___y_1950_; 
lean_inc(v_fvarId_1946_);
lean_inc(v_fvarId_1945_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(v_origAllocId_1898_, v_snd_1908_, v_fvarId_1945_, v_fvarId_1946_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
lean_dec(v_snd_1908_);
if (v___y_1950_ == 0)
{
lean_object* v___y_1951_; uint8_t v___y_1952_; 
lean_inc(v_fvarId_1946_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_fvarId_1946_, v___x_1916_, v_currentRetType_1894_, v___y_1947_, v___y_1949_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
if (v___y_1952_ == 0)
{
lean_object* v___x_1954_; 
if (v_isShared_1911_ == 0)
{
lean_ctor_set(v___x_1910_, 1, v___y_1951_);
lean_ctor_set(v___x_1910_, 0, v___y_1943_);
v___x_1954_ = v___x_1910_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v___y_1943_);
lean_ctor_set(v_reuseFailAlloc_1961_, 1, v___y_1951_);
v___x_1954_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
lean_object* v___y_1955_; uint8_t v___y_1956_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_1915_, v_decl_1896_, v_a_1901_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
lean_dec_ref(v_decl_1896_);
if (v___y_1956_ == 0)
{
lean_object* v___x_1957_; lean_object* v___x_1958_; uint8_t v_tag_1959_; 
lean_dec(v___y_1955_);
v___x_1957_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1957_, 0, v___y_1937_);
lean_ctor_set(v___x_1957_, 1, v___x_1954_);
v___x_1958_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_1907_, v___x_1957_);
lean_dec(v_fst_1907_);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v___x_1958_, v_tag_1959_};
return _res;
}
else
{
uint8_t v_tag_1960_; 
lean_dec_ref(v___x_1954_);
lean_dec(v___y_1937_);
lean_dec(v_fst_1907_);
v_tag_1960_ = 1;
struct lean_results_1 _res = {v___y_1955_, v_tag_1960_};
return _res;
}
}
}
else
{
lean_dec(v___y_1943_);
lean_dec(v___y_1937_);
lean_del_object(v___x_1910_);
lean_dec(v_fst_1907_);
lean_dec_ref(v_decl_1896_);
struct lean_results_1 _res = {v___y_1951_, v___y_1952_};
return _res;
}
}
else
{
lean_dec(v___y_1947_);
lean_dec(v___y_1943_);
lean_dec(v___y_1937_);
lean_del_object(v___x_1910_);
lean_dec(v_fst_1907_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
struct lean_results_1 _res = {v___y_1949_, v___y_1950_};
return _res;
}
}
else
{
lean_dec(v___y_1943_);
lean_dec(v___y_1937_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
struct lean_results_1 _res = {v___y_1947_, v___y_1948_};
return _res;
}
}
else
{
uint8_t v_tag_1962_; 
lean_dec(v___y_1937_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
v_tag_1962_ = 1;
struct lean_results_1 _res = {v___y_1943_, v_tag_1962_};
return _res;
}
}
else
{
uint8_t v_tag_1963_; 
lean_dec(v___y_1937_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
v_tag_1963_ = 1;
struct lean_results_1 _res = {v___y_1940_, v_tag_1963_};
return _res;
}
}
else
{
uint8_t v_tag_1964_; 
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
v_tag_1964_ = 1;
struct lean_results_1 _res = {v___y_1937_, v_tag_1964_};
return _res;
}
}
else
{
uint8_t v_tag_1965_; 
lean_dec_ref_known(v___x_1929_, 3);
lean_dec(v___y_1926_);
lean_dec(v___y_1918_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
v_tag_1965_ = 1;
struct lean_results_1 _res = {v___y_1931_, v_tag_1965_};
return _res;
}
}
else
{
lean_dec(v___y_1918_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
struct lean_results_1 _res = {v___y_1926_, v___y_1927_};
return _res;
}
}
else
{
lean_dec(v___y_1918_);
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
struct lean_results_1 _res = {v___y_1923_, v___y_1924_};
return _res;
}
}
else
{
uint8_t v_tag_1966_; 
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec_ref(v_k_1899_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v___y_1918_, v_tag_1966_};
return _res;
}
}
else
{
uint8_t v_tag_1967_; 
lean_del_object(v___x_1910_);
lean_dec(v_snd_1908_);
lean_dec(v_fst_1907_);
lean_dec_ref(v_k_1899_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
v_tag_1967_ = 1;
struct lean_results_1 _res = {v___y_1913_, v_tag_1967_};
return _res;
}
}
}
else
{
uint8_t v_tag_1969_; 
lean_dec_ref(v_k_1899_);
lean_dec(v_origAllocId_1898_);
lean_dec_ref(v_decl_1896_);
lean_dec_ref(v_currentRetType_1894_);
v_tag_1969_ = 1;
struct lean_results_1 _res = {v___y_1905_, v_tag_1969_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed(lean_object* v_resultType_1970_, lean_object* v_x_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_){
_start:
{
lean_object* v_res_1977_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(v_resultType_1970_, v_x_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v_res_1977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1977_, 0, _res.v0);
}
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
return v_res_1977_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(lean_object* v_resultType_1978_, lean_object* v_i_1979_, lean_object* v_as_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
lean_object* v___x_1986_; uint8_t v___x_1987_; 
v___x_1986_ = lean_array_get_size(v_as_1980_);
v___x_1987_ = lean_nat_dec_lt(v_i_1979_, v___x_1986_);
if (v___x_1987_ == 0)
{
uint8_t v_tag_1988_; 
lean_dec(v_i_1979_);
lean_dec_ref(v_resultType_1978_);
v_tag_1988_ = 0;
struct lean_results_1 _res = {v_as_1980_, v_tag_1988_};
return _res;
}
else
{
lean_object* v___f_1989_; lean_object* v_a_1990_; lean_object* v___y_1991_; uint8_t v___y_1992_; 
lean_inc_ref(v_resultType_1978_);
v___f_1989_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1989_, 0, v_resultType_1978_);
v_a_1990_ = lean_array_fget_borrowed(v_as_1980_, v_i_1979_);
lean_inc(v_a_1990_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_a_1990_, v___f_1989_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_);
v___y_1991_ = _res.v0;
v___y_1992_ = _res.v1;
}
if (v___y_1992_ == 0)
{
size_t v___x_1993_; size_t v___x_1994_; uint8_t v___x_1995_; 
v___x_1993_ = lean_ptr_addr(v_a_1990_);
v___x_1994_ = lean_ptr_addr(v___y_1991_);
v___x_1995_ = lean_usize_dec_eq(v___x_1993_, v___x_1994_);
if (v___x_1995_ == 0)
{
lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1996_ = lean_unsigned_to_nat(1u);
v___x_1997_ = lean_nat_add(v_i_1979_, v___x_1996_);
v___x_1998_ = lean_array_fset(v_as_1980_, v_i_1979_, v___y_1991_);
lean_dec(v_i_1979_);
v_i_1979_ = v___x_1997_;
v_as_1980_ = v___x_1998_;
goto _start;
}
else
{
lean_object* v___x_2001_; lean_object* v___x_2002_; 
lean_dec(v___y_1991_);
v___x_2001_ = lean_unsigned_to_nat(1u);
v___x_2002_ = lean_nat_add(v_i_1979_, v___x_2001_);
lean_dec(v_i_1979_);
v_i_1979_ = v___x_2002_;
goto _start;
}
}
else
{
uint8_t v_tag_2005_; 
lean_dec_ref(v_as_1980_);
lean_dec(v_i_1979_);
lean_dec_ref(v_resultType_1978_);
v_tag_2005_ = 1;
struct lean_results_1 _res = {v___y_1991_, v_tag_2005_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(lean_object* v_code_2006_, lean_object* v_ds_2007_, lean_object* v_currentRetType_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_code_2015_; lean_object* v_ds_2016_; lean_object* v_k_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___y_2021_; 
switch(lean_ptr_tag(v_code_2006_))
{
case 0:
{
lean_object* v_decl_2027_; lean_object* v_value_2028_; 
v_decl_2027_ = lean_ctor_get(v_code_2006_, 0);
v_value_2028_ = lean_ctor_get(v_decl_2027_, 3);
if (lean_obj_tag(v_value_2028_) == 11)
{
lean_object* v_k_2029_; lean_object* v_n_2030_; lean_object* v_var_2031_; 
lean_inc_ref(v_decl_2027_);
v_k_2029_ = lean_ctor_get(v_code_2006_, 1);
lean_inc_ref(v_k_2029_);
lean_dec_ref_known(v_code_2006_, 2);
v_n_2030_ = lean_ctor_get(v_value_2028_, 0);
lean_inc(v_n_2030_);
v_var_2031_ = lean_ctor_get(v_value_2028_, 1);
lean_inc(v_var_2031_);
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(v_currentRetType_2008_, v_ds_2007_, v_decl_2027_, v_n_2030_, v_var_2031_, v_k_2029_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_);
}
else
{
lean_object* v_k_2034_; 
v_k_2034_ = lean_ctor_get(v_code_2006_, 1);
lean_inc_ref(v_k_2034_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2034_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
}
case 2:
{
lean_object* v_decl_2035_; lean_object* v_k_2036_; lean_object* v_params_2037_; lean_object* v_type_2038_; lean_object* v_value_2039_; uint8_t v___x_2040_; lean_object* v___x_2041_; lean_object* v___y_2042_; uint8_t v___y_2043_; 
v_decl_2035_ = lean_ctor_get(v_code_2006_, 0);
lean_inc_ref(v_decl_2035_);
v_k_2036_ = lean_ctor_get(v_code_2006_, 1);
lean_inc_ref(v_k_2036_);
lean_dec_ref_known(v_code_2006_, 2);
v_params_2037_ = lean_ctor_get(v_decl_2035_, 2);
lean_inc_ref(v_params_2037_);
v_type_2038_ = lean_ctor_get(v_decl_2035_, 3);
lean_inc_ref_n(v_type_2038_, 2);
v_value_2039_ = lean_ctor_get(v_decl_2035_, 4);
v___x_2040_ = 1;
v___x_2041_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
lean_inc_ref(v_value_2039_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_value_2039_, v___x_2041_, v_type_2038_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_);
v___y_2042_ = _res.v0;
v___y_2043_ = _res.v1;
}
if (v___y_2043_ == 0)
{
lean_object* v___y_2044_; uint8_t v___y_2045_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2040_, v_decl_2035_, v_type_2038_, v_params_2037_, v___y_2042_, v_a_2010_);
v___y_2044_ = _res.v0;
v___y_2045_ = _res.v1;
}
if (v___y_2045_ == 0)
{
lean_object* v___x_2046_; lean_object* v___x_2047_; 
v___x_2046_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2046_, 0, v___y_2044_);
v___x_2047_ = lean_array_push(v_ds_2007_, v___x_2046_);
v_code_2006_ = v_k_2036_;
v_ds_2007_ = v___x_2047_;
goto _start;
}
else
{
uint8_t v_tag_2050_; 
lean_dec_ref(v_k_2036_);
lean_dec_ref(v_currentRetType_2008_);
lean_dec_ref(v_ds_2007_);
v_tag_2050_ = 1;
struct lean_results_1 _res = {v___y_2044_, v_tag_2050_};
return _res;
}
}
else
{
lean_dec_ref(v_type_2038_);
lean_dec_ref(v_params_2037_);
lean_dec_ref(v_k_2036_);
lean_dec_ref(v_decl_2035_);
lean_dec_ref(v_currentRetType_2008_);
lean_dec_ref(v_ds_2007_);
struct lean_results_1 _res = {v___y_2042_, v___y_2043_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2051_; lean_object* v_typeName_2052_; lean_object* v_resultType_2053_; lean_object* v_discr_2054_; lean_object* v_alts_2055_; lean_object* v___x_2057_; uint8_t v_isShared_2058_; uint8_t v_isSharedCheck_2081_; 
lean_dec_ref(v_currentRetType_2008_);
v_cases_2051_ = lean_ctor_get(v_code_2006_, 0);
lean_inc_ref(v_cases_2051_);
v_typeName_2052_ = lean_ctor_get(v_cases_2051_, 0);
v_resultType_2053_ = lean_ctor_get(v_cases_2051_, 1);
v_discr_2054_ = lean_ctor_get(v_cases_2051_, 2);
v_alts_2055_ = lean_ctor_get(v_cases_2051_, 3);
v_isSharedCheck_2081_ = !lean_is_exclusive(v_cases_2051_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2057_ = v_cases_2051_;
v_isShared_2058_ = v_isSharedCheck_2081_;
goto v_resetjp_2056_;
}
else
{
lean_inc(v_alts_2055_);
lean_inc(v_discr_2054_);
lean_inc(v_resultType_2053_);
lean_inc(v_typeName_2052_);
lean_dec(v_cases_2051_);
v___x_2057_ = lean_box(0);
v_isShared_2058_ = v_isSharedCheck_2081_;
goto v_resetjp_2056_;
}
v_resetjp_2056_:
{
lean_object* v___x_2059_; lean_object* v___y_2060_; uint8_t v___y_2061_; 
v___x_2059_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_2055_);
lean_inc_ref(v_resultType_2053_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(v_resultType_2053_, v___x_2059_, v_alts_2055_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_);
v___y_2060_ = _res.v0;
v___y_2061_ = _res.v1;
}
if (v___y_2061_ == 0)
{
lean_object* v___y_2063_; size_t v___x_2066_; size_t v___x_2067_; uint8_t v___x_2068_; 
v___x_2066_ = lean_ptr_addr(v_alts_2055_);
lean_dec_ref(v_alts_2055_);
v___x_2067_ = lean_ptr_addr(v___y_2060_);
v___x_2068_ = lean_usize_dec_eq(v___x_2066_, v___x_2067_);
if (v___x_2068_ == 0)
{
lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2078_; 
v_isSharedCheck_2078_ = !lean_is_exclusive(v_code_2006_);
if (v_isSharedCheck_2078_ == 0)
{
lean_object* v_unused_2079_; 
v_unused_2079_ = lean_ctor_get(v_code_2006_, 0);
lean_dec(v_unused_2079_);
v___x_2070_ = v_code_2006_;
v_isShared_2071_ = v_isSharedCheck_2078_;
goto v_resetjp_2069_;
}
else
{
lean_dec(v_code_2006_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2078_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2073_; 
if (v_isShared_2058_ == 0)
{
lean_ctor_set(v___x_2057_, 3, v___y_2060_);
v___x_2073_ = v___x_2057_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v_typeName_2052_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v_resultType_2053_);
lean_ctor_set(v_reuseFailAlloc_2077_, 2, v_discr_2054_);
lean_ctor_set(v_reuseFailAlloc_2077_, 3, v___y_2060_);
v___x_2073_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_object* v___x_2075_; 
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 0, v___x_2073_);
v___x_2075_ = v___x_2070_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v___x_2073_);
v___x_2075_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
v___y_2063_ = v___x_2075_;
goto v___jp_2062_;
}
}
}
}
else
{
lean_dec(v___y_2060_);
lean_del_object(v___x_2057_);
lean_dec(v_discr_2054_);
lean_dec_ref(v_resultType_2053_);
lean_dec(v_typeName_2052_);
v___y_2063_ = v_code_2006_;
goto v___jp_2062_;
}
v___jp_2062_:
{
lean_object* v___x_2064_; uint8_t v_tag_2065_; 
v___x_2064_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_ds_2007_, v___y_2063_);
lean_dec_ref(v_ds_2007_);
v_tag_2065_ = 0;
struct lean_results_1 _res = {v___x_2064_, v_tag_2065_};
return _res;
}
}
else
{
uint8_t v_tag_2080_; 
lean_del_object(v___x_2057_);
lean_dec_ref(v_alts_2055_);
lean_dec(v_discr_2054_);
lean_dec_ref(v_resultType_2053_);
lean_dec(v_typeName_2052_);
lean_dec_ref_known(v_code_2006_, 1);
lean_dec_ref(v_ds_2007_);
v_tag_2080_ = 1;
struct lean_results_1 _res = {v___y_2060_, v_tag_2080_};
return _res;
}
}
}
case 7:
{
lean_object* v_k_2082_; 
v_k_2082_ = lean_ctor_get(v_code_2006_, 3);
lean_inc_ref(v_k_2082_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2082_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
case 8:
{
lean_object* v_k_2083_; 
v_k_2083_ = lean_ctor_get(v_code_2006_, 3);
lean_inc_ref(v_k_2083_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2083_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
case 9:
{
lean_object* v_k_2084_; 
v_k_2084_ = lean_ctor_get(v_code_2006_, 5);
lean_inc_ref(v_k_2084_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2084_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
case 10:
{
lean_object* v_k_2085_; 
v_k_2085_ = lean_ctor_get(v_code_2006_, 2);
lean_inc_ref(v_k_2085_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2085_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
case 11:
{
lean_object* v_k_2086_; 
v_k_2086_ = lean_ctor_get(v_code_2006_, 2);
lean_inc_ref(v_k_2086_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2086_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
case 12:
{
lean_object* v_k_2087_; 
v_k_2087_ = lean_ctor_get(v_code_2006_, 3);
lean_inc_ref(v_k_2087_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2087_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
case 13:
{
lean_object* v_k_2088_; 
v_k_2088_ = lean_ctor_get(v_code_2006_, 1);
lean_inc_ref(v_k_2088_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2088_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
case 14:
{
lean_object* v_k_2089_; 
v_k_2089_ = lean_ctor_get(v_code_2006_, 3);
lean_inc_ref(v_k_2089_);
v_code_2015_ = v_code_2006_;
v_ds_2016_ = v_ds_2007_;
v_k_2017_ = v_k_2089_;
v___y_2018_ = v_a_2009_;
v___y_2019_ = v_a_2010_;
v___y_2020_ = v_a_2011_;
v___y_2021_ = v_a_2012_;
goto v___jp_2014_;
}
default: 
{
lean_object* v___x_2090_; uint8_t v_tag_2091_; 
lean_dec_ref(v_currentRetType_2008_);
v___x_2090_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_ds_2007_, v_code_2006_);
lean_dec_ref(v_ds_2007_);
v_tag_2091_ = 0;
struct lean_results_1 _res = {v___x_2090_, v_tag_2091_};
return _res;
}
}
v___jp_2014_:
{
uint8_t v___x_2022_; lean_object* v_d_2023_; lean_object* v___x_2024_; 
v___x_2022_ = 1;
v_d_2023_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_2022_, v_code_2015_);
lean_dec_ref(v_code_2015_);
v___x_2024_ = lean_array_push(v_ds_2016_, v_d_2023_);
v_code_2006_ = v_k_2017_;
v_ds_2007_ = v___x_2024_;
v_a_2009_ = v___y_2018_;
v_a_2010_ = v___y_2019_;
v_a_2011_ = v___y_2020_;
v_a_2012_ = v___y_2021_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(lean_object* v_resultType_2092_, lean_object* v_x_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_){
_start:
{
lean_object* v___x_2099_; 
v___x_2099_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_x_2093_, v___x_2099_, v_resultType_2092_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___boxed(lean_object* v_resultType_2102_, lean_object* v_i_2103_, lean_object* v_as_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_){
_start:
{
lean_object* v_res_2110_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(v_resultType_2102_, v_i_2103_, v_as_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_);
v_res_2110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2110_, 0, _res.v0);
}
lean_dec(v___y_2108_);
lean_dec_ref(v___y_2107_);
lean_dec(v___y_2106_);
lean_dec_ref(v___y_2105_);
return v_res_2110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse___boxed(lean_object* v_code_2111_, lean_object* v_ds_2112_, lean_object* v_currentRetType_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_){
_start:
{
lean_object* v_res_2119_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_code_2111_, v_ds_2112_, v_currentRetType_2113_, v_a_2114_, v_a_2115_, v_a_2116_, v_a_2117_);
v_res_2119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2119_, 0, _res.v0);
}
lean_dec(v_a_2117_);
lean_dec_ref(v_a_2116_);
lean_dec(v_a_2115_);
lean_dec_ref(v_a_2114_);
return v_res_2119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___boxed(lean_object* v_currentRetType_2120_, lean_object* v_ds_2121_, lean_object* v_decl_2122_, lean_object* v_nFields_2123_, lean_object* v_origAllocId_2124_, lean_object* v_k_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_){
_start:
{
lean_object* v_res_2131_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(v_currentRetType_2120_, v_ds_2121_, v_decl_2122_, v_nFields_2123_, v_origAllocId_2124_, v_k_2125_, v_a_2126_, v_a_2127_, v_a_2128_, v_a_2129_);
v_res_2131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2131_, 0, _res.v0);
}
lean_dec(v_a_2129_);
lean_dec_ref(v_a_2128_);
lean_dec(v_a_2127_);
lean_dec_ref(v_a_2126_);
return v_res_2131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(lean_object* v_f_2132_, lean_object* v_v_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
if (lean_ptr_tag(v_v_2133_) == 0)
{
lean_object* v_code_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2151_; 
v_code_2139_ = lean_ctor_get(v_v_2133_, 0);
v_isSharedCheck_2151_ = !lean_is_exclusive(v_v_2133_);
if (v_isSharedCheck_2151_ == 0)
{
v___x_2141_ = v_v_2133_;
v_isShared_2142_ = v_isSharedCheck_2151_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_code_2139_);
lean_dec(v_v_2133_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2151_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2143_; 
lean_inc(v___y_2137_);
lean_inc_ref(v___y_2136_);
lean_inc(v___y_2135_);
lean_inc_ref(v___y_2134_);
v___x_2143_ = lean_apply_6(v_f_2132_, v_code_2139_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_, lean_box(0));
if (lean_ptr_tag(v___x_2143_) == 0)
{
lean_object* v_a_2144_; lean_object* v___x_2146_; 
v_a_2144_ = lean_ctor_get(v___x_2143_, 0);
lean_inc(v_a_2144_);
lean_dec_ref_known(v___x_2143_, 1);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 0, v_a_2144_);
v___x_2146_ = v___x_2141_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v_a_2144_);
v___x_2146_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
uint8_t v_tag_2147_; 
v_tag_2147_ = 0;
struct lean_results_1 _res = {v___x_2146_, v_tag_2147_};
return _res;
}
}
else
{
lean_object* v_a_2149_; uint8_t v_tag_2150_; 
lean_del_object(v___x_2141_);
v_a_2149_ = lean_ctor_get(v___x_2143_, 0);
lean_inc(v_a_2149_);
lean_dec_ref_known(v___x_2143_, 1);
v_tag_2150_ = 1;
struct lean_results_1 _res = {v_a_2149_, v_tag_2150_};
return _res;
}
}
}
else
{
uint8_t v_tag_2152_; 
lean_dec_ref(v_f_2132_);
v_tag_2152_ = 0;
struct lean_results_1 _res = {v_v_2133_, v_tag_2152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg___boxed(lean_object* v_f_2153_, lean_object* v_v_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_){
_start:
{
lean_object* v_res_2160_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v_f_2153_, v_v_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_);
v_res_2160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2160_, 0, _res.v0);
}
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
return v_res_2160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(uint8_t v_pu_2161_, lean_object* v_f_2162_, lean_object* v_v_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v_f_2162_, v_v_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___boxed(lean_object* v_pu_2171_, lean_object* v_f_2172_, lean_object* v_v_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
uint8_t v_pu_boxed_2179_; lean_object* v_res_2180_; 
v_pu_boxed_2179_ = lean_unbox(v_pu_2171_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(v_pu_boxed_2179_, v_f_2172_, v_v_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
v_res_2180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2180_, 0, _res.v0);
}
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
return v_res_2180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(lean_object* v_decl_2181_, lean_object* v_x_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_){
_start:
{
lean_object* v_toSignature_2188_; lean_object* v_type_2189_; lean_object* v___x_2190_; 
v_toSignature_2188_ = lean_ctor_get(v_decl_2181_, 0);
lean_inc_ref(v_toSignature_2188_);
lean_dec_ref(v_decl_2181_);
v_type_2189_ = lean_ctor_get(v_toSignature_2188_, 2);
lean_inc_ref(v_type_2189_);
lean_dec_ref(v_toSignature_2188_);
v___x_2190_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_x_2182_, v___x_2190_, v_type_2189_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed(lean_object* v_decl_2193_, lean_object* v_x_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v_res_2200_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(v_decl_2193_, v_x_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_);
v_res_2200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2200_, 0, _res.v0);
}
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
return v_res_2200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(lean_object* v_decl_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_){
_start:
{
lean_object* v___f_2207_; lean_object* v___y_2208_; uint8_t v___y_2209_; 
lean_inc_ref(v_decl_2201_);
v___f_2207_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2207_, 0, v_decl_2201_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_2202_);
v___y_2208_ = _res.v0;
v___y_2209_ = _res.v1;
}
if (v___y_2209_ == 0)
{
uint8_t v_resetReuse_2210_; 
v_resetReuse_2210_ = lean_ctor_get_uint8(v___y_2208_, sizeof(void*)*4 + 2);
lean_dec(v___y_2208_);
if (v_resetReuse_2210_ == 0)
{
uint8_t v_tag_2211_; 
lean_dec_ref(v___f_2207_);
v_tag_2211_ = 0;
struct lean_results_1 _res = {v_decl_2201_, v_tag_2211_};
return _res;
}
else
{
lean_object* v_toSignature_2212_; lean_object* v_value_2213_; uint8_t v_recursive_2214_; lean_object* v_inlineAttr_x3f_2215_; lean_object* v___x_2217_; uint8_t v_isShared_2218_; uint8_t v_isSharedCheck_2226_; 
v_toSignature_2212_ = lean_ctor_get(v_decl_2201_, 0);
v_value_2213_ = lean_ctor_get(v_decl_2201_, 1);
v_recursive_2214_ = lean_ctor_get_uint8(v_decl_2201_, sizeof(void*)*3);
v_inlineAttr_x3f_2215_ = lean_ctor_get(v_decl_2201_, 2);
v_isSharedCheck_2226_ = !lean_is_exclusive(v_decl_2201_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2217_ = v_decl_2201_;
v_isShared_2218_ = v_isSharedCheck_2226_;
goto v_resetjp_2216_;
}
else
{
lean_inc(v_inlineAttr_x3f_2215_);
lean_inc(v_value_2213_);
lean_inc(v_toSignature_2212_);
lean_dec(v_decl_2201_);
v___x_2217_ = lean_box(0);
v_isShared_2218_ = v_isSharedCheck_2226_;
goto v_resetjp_2216_;
}
v_resetjp_2216_:
{
lean_object* v___y_2219_; uint8_t v___y_2220_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v___f_2207_, v_value_2213_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_);
v___y_2219_ = _res.v0;
v___y_2220_ = _res.v1;
}
if (v___y_2220_ == 0)
{
lean_object* v___x_2222_; 
if (v_isShared_2218_ == 0)
{
lean_ctor_set(v___x_2217_, 1, v___y_2219_);
v___x_2222_ = v___x_2217_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v_toSignature_2212_);
lean_ctor_set(v_reuseFailAlloc_2224_, 1, v___y_2219_);
lean_ctor_set(v_reuseFailAlloc_2224_, 2, v_inlineAttr_x3f_2215_);
lean_ctor_set_uint8(v_reuseFailAlloc_2224_, sizeof(void*)*3, v_recursive_2214_);
v___x_2222_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
uint8_t v_tag_2223_; 
v_tag_2223_ = 0;
struct lean_results_1 _res = {v___x_2222_, v_tag_2223_};
return _res;
}
}
else
{
uint8_t v_tag_2225_; 
lean_del_object(v___x_2217_);
lean_dec(v_inlineAttr_x3f_2215_);
lean_dec_ref(v_toSignature_2212_);
v_tag_2225_ = 1;
struct lean_results_1 _res = {v___y_2219_, v_tag_2225_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2227_; 
lean_dec_ref(v___f_2207_);
lean_dec_ref(v_decl_2201_);
v_tag_2227_ = 1;
struct lean_results_1 _res = {v___y_2208_, v_tag_2227_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___boxed(lean_object* v_decl_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_){
_start:
{
lean_object* v_res_2234_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(v_decl_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_);
v_res_2234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2234_, 0, _res.v0);
}
lean_dec(v_a_2232_);
lean_dec_ref(v_a_2231_);
lean_dec(v_a_2230_);
lean_dec_ref(v_a_2229_);
return v_res_2234_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_expandResetReuse___closed__3(void){
_start:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; uint8_t v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2239_ = lean_unsigned_to_nat(0u);
v___x_2240_ = ((lean_object*)(l_Lean_Compiler_LCNF_expandResetReuse___closed__2));
v___x_2241_ = 2;
v___x_2242_ = ((lean_object*)(l_Lean_Compiler_LCNF_expandResetReuse___closed__1));
v___x_2243_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_2242_, v___x_2241_, v___x_2240_, v___x_2239_);
return v___x_2243_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_expandResetReuse(void){
_start:
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_obj_once(&l_Lean_Compiler_LCNF_expandResetReuse___closed__3, &l_Lean_Compiler_LCNF_expandResetReuse___closed__3_once, _init_l_Lean_Compiler_LCNF_expandResetReuse___closed__3);
return v___x_2244_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2300_ = lean_unsigned_to_nat(2743268278u);
v___x_2301_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2302_ = l_Lean_Name_num___override(v___x_2301_, v___x_2300_);
return v___x_2302_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___x_2304_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2305_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_2306_ = l_Lean_Name_str___override(v___x_2305_, v___x_2304_);
return v___x_2306_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v___x_2308_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2309_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_2310_ = l_Lean_Name_str___override(v___x_2309_, v___x_2308_);
return v___x_2310_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; 
v___x_2311_ = lean_unsigned_to_nat(2u);
v___x_2312_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_2313_ = l_Lean_Name_num___override(v___x_2312_, v___x_2311_);
return v___x_2313_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2315_; uint8_t v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2316_ = 1;
v___x_2317_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_2315_, v___x_2316_, v___x_2317_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2____boxed(lean_object* v_a_2320_){
_start:
{
lean_object* v_res_2321_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_();
v_res_2321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2321_, 0, _res.v0);
}
return v_res_2321_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ExpandResetReuse(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_expandResetReuse = _init_l_Lean_Compiler_LCNF_expandResetReuse();
lean_mark_persistent(l_Lean_Compiler_LCNF_expandResetReuse);
res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ExpandResetReuse(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ExpandResetReuse(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ExpandResetReuse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ExpandResetReuse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ExpandResetReuse(builtin);
}
#ifdef __cplusplus
}
#endif
