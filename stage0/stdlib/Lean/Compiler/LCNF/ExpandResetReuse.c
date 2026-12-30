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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Compiler.LCNF.ExpandResetReuse"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.eraseProjIncFor"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "assertion violation: n > 0 -- 0 incs should not be happening\n      "};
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
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___f_42_; lean_object* v___x_1871__overap_43_; lean_object* v___x_44_; 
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
v___x_1871__overap_43_ = lean_panic_fn_borrowed(v___f_42_, v_msg_5_);
lean_dec_ref(v___f_42_);
lean_inc(v___y_9_);
lean_inc_ref(v___y_8_);
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
v___x_44_ = lean_apply_5(v___x_1871__overap_43_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, lean_box(0));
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
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(lean_object* v_fst_58_, lean_object* v_snd_59_, lean_object* v_fst_60_, lean_object* v_x_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; uint8_t v_tag_70_; 
v___x_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_67_, 0, v_fst_58_);
lean_ctor_set(v___x_67_, 1, v_snd_59_);
v___x_68_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_68_, 0, v_fst_60_);
lean_ctor_set(v___x_68_, 1, v___x_67_);
v___x_69_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
v_tag_70_ = 0;
struct lean_results_1 _res = {v___x_69_, v_tag_70_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0___boxed(lean_object* v_fst_71_, lean_object* v_snd_72_, lean_object* v_fst_73_, lean_object* v_x_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_71_, v_snd_72_, v_fst_73_, v_x_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
lean_dec_ref(v_x_74_);
return v_res_80_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
return v___x_81_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_85_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__3));
v___x_86_ = lean_unsigned_to_nat(6u);
v___x_87_ = lean_unsigned_to_nat(87u);
v___x_88_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__2));
v___x_89_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_90_ = l_mkPanicMessageWithDecl(v___x_89_, v___x_88_, v___x_87_, v___x_86_, v___x_85_);
return v___x_90_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(lean_object* v_targetId_91_, lean_object* v_a_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v___y_99_; lean_object* v_snd_108_; lean_object* v_fst_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_259_; 
v_snd_108_ = lean_ctor_get(v_a_92_, 1);
v_fst_109_ = lean_ctor_get(v_a_92_, 0);
v_isSharedCheck_259_ = !lean_is_exclusive(v_a_92_);
if (v_isSharedCheck_259_ == 0)
{
v___x_111_ = v_a_92_;
v_isShared_112_ = v_isSharedCheck_259_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_snd_108_);
lean_inc(v_fst_109_);
lean_dec(v_a_92_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_259_;
goto v_resetjp_110_;
}
v___jp_98_:
{
if (lean_ptr_tag(v___y_99_) == 0)
{
lean_object* v_a_100_; 
v_a_100_ = lean_ctor_get(v___y_99_, 0);
lean_inc(v_a_100_);
lean_dec_ref_known(v___y_99_, 1);
if (lean_obj_tag(v_a_100_) == 0)
{
lean_object* v_a_101_; uint8_t v_tag_102_; 
v_a_101_ = lean_ctor_get(v_a_100_, 0);
lean_inc(v_a_101_);
lean_dec_ref_known(v_a_100_, 1);
v_tag_102_ = 0;
struct lean_results_1 _res = {v_a_101_, v_tag_102_};
return _res;
}
else
{
lean_object* v_a_103_; 
v_a_103_ = lean_ctor_get(v_a_100_, 0);
lean_inc(v_a_103_);
lean_dec_ref_known(v_a_100_, 1);
v_a_92_ = v_a_103_;
goto _start;
}
}
else
{
lean_object* v_a_106_; uint8_t v_tag_107_; 
v_a_106_ = lean_ctor_get(v___y_99_, 0);
lean_inc(v_a_106_);
lean_dec_ref_known(v___y_99_, 1);
v_tag_107_ = 1;
struct lean_results_1 _res = {v_a_106_, v_tag_107_};
return _res;
}
}
v_resetjp_110_:
{
lean_object* v_fst_113_; lean_object* v_snd_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_258_; 
v_fst_113_ = lean_ctor_get(v_snd_108_, 0);
v_snd_114_ = lean_ctor_get(v_snd_108_, 1);
v_isSharedCheck_258_ = !lean_is_exclusive(v_snd_108_);
if (v_isSharedCheck_258_ == 0)
{
v___x_116_ = v_snd_108_;
v_isShared_117_ = v_isSharedCheck_258_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_snd_114_);
lean_inc(v_fst_113_);
lean_dec(v_snd_108_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_258_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_126_ = lean_unsigned_to_nat(2u);
v___x_127_ = lean_array_get_size(v_fst_109_);
v___x_128_ = lean_nat_dec_le(v___x_126_, v___x_127_);
if (v___x_128_ == 0)
{
lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v_tag_131_; 
lean_del_object(v___x_116_);
lean_del_object(v___x_111_);
v___x_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_129_, 0, v_fst_113_);
lean_ctor_set(v___x_129_, 1, v_snd_114_);
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v_fst_109_);
lean_ctor_set(v___x_130_, 1, v___x_129_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v___x_130_, v_tag_131_};
return _res;
}
else
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_132_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0);
v___x_133_ = lean_unsigned_to_nat(1u);
v___x_134_ = lean_nat_sub(v___x_127_, v___x_133_);
v___x_135_ = lean_array_get(v___x_132_, v_fst_109_, v___x_134_);
lean_dec(v___x_134_);
switch(lean_obj_tag(v___x_135_))
{
case 0:
{
lean_object* v_decl_136_; lean_object* v_value_137_; 
lean_del_object(v___x_116_);
lean_del_object(v___x_111_);
v_decl_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc_ref(v_decl_136_);
v_value_137_ = lean_ctor_get(v_decl_136_, 3);
lean_inc(v_value_137_);
switch(lean_obj_tag(v_value_137_))
{
case 8:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
lean_dec_ref_known(v_value_137_, 3);
lean_dec_ref(v_decl_136_);
v___x_138_ = lean_array_pop(v_fst_109_);
v___x_139_ = lean_array_push(v_fst_113_, v___x_135_);
v___x_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
lean_ctor_set(v___x_140_, 1, v_snd_114_);
v___x_141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_138_);
lean_ctor_set(v___x_141_, 1, v___x_140_);
v_a_92_ = v___x_141_;
goto _start;
}
case 7:
{
lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_155_; 
lean_dec_ref(v_decl_136_);
v_isSharedCheck_155_ = !lean_is_exclusive(v_value_137_);
if (v_isSharedCheck_155_ == 0)
{
lean_object* v_unused_156_; lean_object* v_unused_157_; 
v_unused_156_ = lean_ctor_get(v_value_137_, 1);
lean_dec(v_unused_156_);
v_unused_157_ = lean_ctor_get(v_value_137_, 0);
lean_dec(v_unused_157_);
v___x_145_ = v_value_137_;
v_isShared_146_ = v_isSharedCheck_155_;
goto v_resetjp_144_;
}
else
{
lean_dec(v_value_137_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_155_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_150_; 
v___x_147_ = lean_array_pop(v_fst_109_);
v___x_148_ = lean_array_push(v_fst_113_, v___x_135_);
if (v_isShared_146_ == 0)
{
lean_ctor_set_tag(v___x_145_, 0);
lean_ctor_set(v___x_145_, 1, v_snd_114_);
lean_ctor_set(v___x_145_, 0, v___x_148_);
v___x_150_ = v___x_145_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_148_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v_snd_114_);
v___x_150_ = v_reuseFailAlloc_154_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
lean_object* v___x_151_; 
v___x_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_151_, 0, v___x_147_);
lean_ctor_set(v___x_151_, 1, v___x_150_);
v_a_92_ = v___x_151_;
goto _start;
}
}
}
default: 
{
lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_176_; 
v_isSharedCheck_176_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_176_ == 0)
{
lean_object* v_unused_177_; 
v_unused_177_ = lean_ctor_get(v___x_135_, 0);
lean_dec(v_unused_177_);
v___x_159_ = v___x_135_;
v_isShared_160_ = v_isSharedCheck_176_;
goto v_resetjp_158_;
}
else
{
lean_dec(v___x_135_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_176_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v_fvarId_161_; lean_object* v_binderName_162_; lean_object* v_type_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_174_; 
v_fvarId_161_ = lean_ctor_get(v_decl_136_, 0);
v_binderName_162_ = lean_ctor_get(v_decl_136_, 1);
v_type_163_ = lean_ctor_get(v_decl_136_, 2);
v_isSharedCheck_174_ = !lean_is_exclusive(v_decl_136_);
if (v_isSharedCheck_174_ == 0)
{
lean_object* v_unused_175_; 
v_unused_175_ = lean_ctor_get(v_decl_136_, 3);
lean_dec(v_unused_175_);
v___x_165_ = v_decl_136_;
v_isShared_166_ = v_isSharedCheck_174_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_type_163_);
lean_inc(v_binderName_162_);
lean_inc(v_fvarId_161_);
lean_dec(v_decl_136_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_174_;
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
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_fvarId_161_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_binderName_162_);
lean_ctor_set(v_reuseFailAlloc_173_, 2, v_type_163_);
lean_ctor_set(v_reuseFailAlloc_173_, 3, v_value_137_);
v___x_168_ = v_reuseFailAlloc_173_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_170_; 
if (v_isShared_160_ == 0)
{
lean_ctor_set(v___x_159_, 0, v___x_168_);
v___x_170_ = v___x_159_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_168_);
v___x_170_ = v_reuseFailAlloc_172_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_171_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_113_, v_snd_114_, v_fst_109_, v___x_170_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v___x_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_171_, 0, _res.v0);
}
lean_dec_ref(v___x_170_);
v___y_99_ = v___x_171_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 7:
{
lean_object* v_fvarId_178_; lean_object* v_n_179_; uint8_t v_check_180_; uint8_t v_persistent_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v_fvarId_178_ = lean_ctor_get(v___x_135_, 0);
v_n_179_ = lean_ctor_get(v___x_135_, 1);
v_check_180_ = lean_ctor_get_uint8(v___x_135_, sizeof(void*)*2);
v_persistent_181_ = lean_ctor_get_uint8(v___x_135_, sizeof(void*)*2 + 1);
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = lean_nat_dec_lt(v___x_182_, v_n_179_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; lean_object* v___x_185_; 
lean_dec_ref_known(v___x_135_, 2);
lean_del_object(v___x_116_);
lean_dec(v_snd_114_);
lean_dec(v_fst_113_);
lean_del_object(v___x_111_);
lean_dec(v_fst_109_);
v___x_184_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(v___x_184_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v___x_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_185_, 0, _res.v0);
}
v___y_99_ = v___x_185_;
goto v___jp_98_;
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_nat_sub(v___x_127_, v___x_126_);
v___x_187_ = lean_array_get(v___x_132_, v_fst_109_, v___x_186_);
lean_dec(v___x_186_);
if (lean_obj_tag(v___x_187_) == 0)
{
lean_object* v_decl_188_; lean_object* v_value_189_; 
v_decl_188_ = lean_ctor_get(v___x_187_, 0);
lean_inc_ref(v_decl_188_);
v_value_189_ = lean_ctor_get(v_decl_188_, 3);
lean_inc(v_value_189_);
if (lean_obj_tag(v_value_189_) == 6)
{
lean_object* v_fvarId_190_; lean_object* v_i_191_; lean_object* v_var_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_235_; 
v_fvarId_190_ = lean_ctor_get(v_decl_188_, 0);
lean_inc(v_fvarId_190_);
lean_dec_ref(v_decl_188_);
v_i_191_ = lean_ctor_get(v_value_189_, 0);
v_var_192_ = lean_ctor_get(v_value_189_, 1);
v_isSharedCheck_235_ = !lean_is_exclusive(v_value_189_);
if (v_isSharedCheck_235_ == 0)
{
v___x_194_ = v_value_189_;
v_isShared_195_ = v_isSharedCheck_235_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_var_192_);
lean_inc(v_i_191_);
lean_dec(v_value_189_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_235_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
uint8_t v___x_196_; 
v___x_196_ = l_Lean_instBEqFVarId_beq(v_fvarId_190_, v_fvarId_178_);
lean_dec(v_fvarId_190_);
if (v___x_196_ == 0)
{
lean_del_object(v___x_194_);
lean_dec(v_var_192_);
lean_dec(v_i_191_);
lean_dec_ref_known(v___x_187_, 1);
lean_dec_ref_known(v___x_135_, 2);
goto v___jp_118_;
}
else
{
uint8_t v___x_197_; 
v___x_197_ = l_Lean_instBEqFVarId_beq(v_targetId_91_, v_var_192_);
lean_dec(v_var_192_);
if (v___x_197_ == 0)
{
lean_del_object(v___x_194_);
lean_dec(v_i_191_);
lean_dec_ref_known(v___x_187_, 1);
lean_dec_ref_known(v___x_135_, 2);
goto v___jp_118_;
}
else
{
lean_object* v___x_198_; lean_object* v___x_199_; 
lean_del_object(v___x_116_);
lean_del_object(v___x_111_);
v___x_198_ = lean_box(0);
v___x_199_ = lean_array_get_borrowed(v___x_198_, v_snd_114_, v_i_191_);
if (!lean_is_scalar(v___x_199_))
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_230_; 
lean_dec(v_i_191_);
v___x_225_ = lean_array_push(v_fst_113_, v___x_135_);
v___x_226_ = lean_array_push(v___x_225_, v___x_187_);
v___x_227_ = lean_array_pop(v_fst_109_);
v___x_228_ = lean_array_pop(v___x_227_);
if (v_isShared_195_ == 0)
{
lean_ctor_set_tag(v___x_194_, 0);
lean_ctor_set(v___x_194_, 1, v_snd_114_);
lean_ctor_set(v___x_194_, 0, v___x_226_);
v___x_230_ = v___x_194_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_snd_114_);
v___x_230_ = v_reuseFailAlloc_234_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
lean_object* v___x_231_; 
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_228_);
lean_ctor_set(v___x_231_, 1, v___x_230_);
v_a_92_ = v___x_231_;
goto _start;
}
}
else
{
lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_222_; 
lean_inc(v_n_179_);
lean_inc(v_fvarId_178_);
v_isSharedCheck_222_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_222_ == 0)
{
lean_object* v_unused_223_; lean_object* v_unused_224_; 
v_unused_223_ = lean_ctor_get(v___x_135_, 1);
lean_dec(v_unused_223_);
v_unused_224_ = lean_ctor_get(v___x_135_, 0);
lean_dec(v_unused_224_);
v___x_201_ = v___x_135_;
v_isShared_202_ = v_isSharedCheck_222_;
goto v_resetjp_200_;
}
else
{
lean_dec(v___x_135_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_222_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___y_208_; lean_object* v___x_215_; uint8_t v___x_216_; 
v___x_203_ = lean_array_pop(v_fst_109_);
v___x_204_ = lean_array_pop(v___x_203_);
lean_inc(v_fvarId_178_);
v___x_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_205_, 0, v_fvarId_178_);
v___x_206_ = lean_array_set(v_snd_114_, v_i_191_, v___x_205_);
lean_dec(v_i_191_);
v___x_215_ = lean_array_push(v_fst_113_, v___x_187_);
v___x_216_ = lean_nat_dec_eq(v_n_179_, v___x_133_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_217_ = lean_nat_sub(v_n_179_, v___x_133_);
lean_dec(v_n_179_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v___x_217_);
v___x_219_ = v___x_201_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(7, 2, 2);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v_fvarId_178_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v___x_217_);
lean_ctor_set_uint8(v_reuseFailAlloc_221_, sizeof(void*)*2, v_check_180_);
lean_ctor_set_uint8(v_reuseFailAlloc_221_, sizeof(void*)*2 + 1, v_persistent_181_);
v___x_219_ = v_reuseFailAlloc_221_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_220_; 
v___x_220_ = lean_array_push(v___x_215_, v___x_219_);
v___y_208_ = v___x_220_;
goto v___jp_207_;
}
}
else
{
lean_del_object(v___x_201_);
lean_dec(v_n_179_);
lean_dec(v_fvarId_178_);
v___y_208_ = v___x_215_;
goto v___jp_207_;
}
v___jp_207_:
{
lean_object* v___x_210_; 
if (v_isShared_195_ == 0)
{
lean_ctor_set_tag(v___x_194_, 0);
lean_ctor_set(v___x_194_, 1, v___x_206_);
lean_ctor_set(v___x_194_, 0, v___y_208_);
v___x_210_ = v___x_194_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___y_208_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v___x_206_);
v___x_210_ = v_reuseFailAlloc_214_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_object* v___x_211_; 
v___x_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_204_);
lean_ctor_set(v___x_211_, 1, v___x_210_);
v_a_92_ = v___x_211_;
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
lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_254_; 
lean_dec_ref_known(v___x_135_, 2);
lean_del_object(v___x_116_);
lean_del_object(v___x_111_);
v_isSharedCheck_254_ = !lean_is_exclusive(v___x_187_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; 
v_unused_255_ = lean_ctor_get(v___x_187_, 0);
lean_dec(v_unused_255_);
v___x_237_ = v___x_187_;
v_isShared_238_ = v_isSharedCheck_254_;
goto v_resetjp_236_;
}
else
{
lean_dec(v___x_187_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_254_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v_fvarId_239_; lean_object* v_binderName_240_; lean_object* v_type_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_252_; 
v_fvarId_239_ = lean_ctor_get(v_decl_188_, 0);
v_binderName_240_ = lean_ctor_get(v_decl_188_, 1);
v_type_241_ = lean_ctor_get(v_decl_188_, 2);
v_isSharedCheck_252_ = !lean_is_exclusive(v_decl_188_);
if (v_isSharedCheck_252_ == 0)
{
lean_object* v_unused_253_; 
v_unused_253_ = lean_ctor_get(v_decl_188_, 3);
lean_dec(v_unused_253_);
v___x_243_ = v_decl_188_;
v_isShared_244_ = v_isSharedCheck_252_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_type_241_);
lean_inc(v_binderName_240_);
lean_inc(v_fvarId_239_);
lean_dec(v_decl_188_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_252_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_246_; 
if (v_isShared_244_ == 0)
{
v___x_246_ = v___x_243_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_fvarId_239_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_binderName_240_);
lean_ctor_set(v_reuseFailAlloc_251_, 2, v_type_241_);
lean_ctor_set(v_reuseFailAlloc_251_, 3, v_value_189_);
v___x_246_ = v_reuseFailAlloc_251_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_248_; 
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 0, v___x_246_);
v___x_248_ = v___x_237_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_246_);
v___x_248_ = v_reuseFailAlloc_250_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_249_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_113_, v_snd_114_, v_fst_109_, v___x_248_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v___x_249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_249_, 0, _res.v0);
}
lean_dec_ref(v___x_248_);
v___y_99_ = v___x_249_;
goto v___jp_98_;
}
}
}
}
}
}
else
{
lean_object* v___x_256_; 
lean_dec_ref_known(v___x_135_, 2);
lean_del_object(v___x_116_);
lean_del_object(v___x_111_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_113_, v_snd_114_, v_fst_109_, v___x_187_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v___x_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_256_, 0, _res.v0);
}
lean_dec(v___x_187_);
v___y_99_ = v___x_256_;
goto v___jp_98_;
}
}
}
default: 
{
lean_object* v___x_257_; 
lean_del_object(v___x_116_);
lean_del_object(v___x_111_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_113_, v_snd_114_, v_fst_109_, v___x_135_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v___x_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_257_, 0, _res.v0);
}
lean_dec(v___x_135_);
v___y_99_ = v___x_257_;
goto v___jp_98_;
}
}
}
v___jp_118_:
{
lean_object* v___x_120_; 
if (v_isShared_117_ == 0)
{
v___x_120_ = v___x_116_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v_fst_113_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_snd_114_);
v___x_120_ = v_reuseFailAlloc_125_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_object* v___x_122_; 
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 1, v___x_120_);
v___x_122_ = v___x_111_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_fst_109_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v___x_120_);
v___x_122_ = v_reuseFailAlloc_124_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
uint8_t v_tag_123_; 
v_tag_123_ = 0;
struct lean_results_1 _res = {v___x_122_, v_tag_123_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___boxed(lean_object* v_targetId_260_, lean_object* v_a_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_260_, v_a_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v_targetId_260_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(lean_object* v_nFields_270_, lean_object* v_targetId_271_, lean_object* v_ds_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v_keep_278_; lean_object* v___x_279_; lean_object* v_mask_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___y_283_; uint8_t v___y_284_; 
v_keep_278_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_279_ = lean_box(0);
v_mask_280_ = lean_mk_array(v_nFields_270_, v___x_279_);
v___x_281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_281_, 0, v_keep_278_);
lean_ctor_set(v___x_281_, 1, v_mask_280_);
v___x_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_282_, 0, v_ds_272_);
lean_ctor_set(v___x_282_, 1, v___x_281_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_271_, v___x_282_, v_a_273_, v_a_274_, v_a_275_, v_a_276_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
lean_object* v_snd_285_; lean_object* v_fst_286_; lean_object* v_fst_287_; lean_object* v_snd_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_298_; 
v_snd_285_ = lean_ctor_get(v___y_283_, 1);
lean_inc(v_snd_285_);
v_fst_286_ = lean_ctor_get(v___y_283_, 0);
lean_inc(v_fst_286_);
lean_dec(v___y_283_);
v_fst_287_ = lean_ctor_get(v_snd_285_, 0);
v_snd_288_ = lean_ctor_get(v_snd_285_, 1);
v_isSharedCheck_298_ = !lean_is_exclusive(v_snd_285_);
if (v_isSharedCheck_298_ == 0)
{
v___x_290_ = v_snd_285_;
v_isShared_291_ = v_isSharedCheck_298_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_snd_288_);
lean_inc(v_fst_287_);
lean_dec(v_snd_285_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_298_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_292_ = l_Array_reverse___redArg(v_fst_287_);
v___x_293_ = l_Array_append___redArg(v_fst_286_, v___x_292_);
lean_dec_ref(v___x_292_);
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 0, v___x_293_);
v___x_295_ = v___x_290_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_snd_288_);
v___x_295_ = v_reuseFailAlloc_297_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
uint8_t v_tag_296_; 
v_tag_296_ = 0;
struct lean_results_1 _res = {v___x_295_, v_tag_296_};
return _res;
}
}
}
else
{
uint8_t v_tag_299_; 
v_tag_299_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___boxed(lean_object* v_nFields_300_, lean_object* v_targetId_301_, lean_object* v_ds_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(v_nFields_300_, v_targetId_301_, v_ds_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_a_303_);
lean_dec(v_targetId_301_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(lean_object* v_targetId_309_, lean_object* v_inst_310_, lean_object* v_a_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_309_, v_a_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___boxed(lean_object* v_targetId_319_, lean_object* v_inst_320_, lean_object* v_a_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(v_targetId_319_, v_inst_320_, v_a_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v_targetId_319_);
return v_res_327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(lean_object* v_discr_344_, lean_object* v_discrType_345_, lean_object* v_resultType_346_, lean_object* v_t_347_, lean_object* v_e_348_){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v_tag_362_; 
v___x_350_ = l_Lean_Expr_getAppFn(v_discrType_345_);
v___x_351_ = l_Lean_Expr_constName_x21(v___x_350_);
lean_dec_ref(v___x_350_);
v___x_352_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__3));
v___x_353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v_e_348_);
v___x_354_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__6));
v___x_355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v_t_347_);
v___x_356_ = lean_unsigned_to_nat(2u);
v___x_357_ = lean_mk_empty_array_with_capacity(v___x_356_);
v___x_358_ = lean_array_push(v___x_357_, v___x_353_);
v___x_359_ = lean_array_push(v___x_358_, v___x_355_);
v___x_360_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_360_, 0, v___x_351_);
lean_ctor_set(v___x_360_, 1, v_resultType_346_);
lean_ctor_set(v___x_360_, 2, v_discr_344_);
lean_ctor_set(v___x_360_, 3, v___x_359_);
v___x_361_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_361_, 0, v___x_360_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v___x_361_, v_tag_362_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___boxed(lean_object* v_discr_363_, lean_object* v_discrType_364_, lean_object* v_resultType_365_, lean_object* v_t_366_, lean_object* v_e_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_discr_363_, v_discrType_364_, v_resultType_365_, v_t_366_, v_e_367_);
v_res_369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_369_, 0, _res.v0);
}
lean_dec_ref(v_discrType_364_);
return v_res_369_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(lean_object* v_discr_370_, lean_object* v_discrType_371_, lean_object* v_resultType_372_, lean_object* v_t_373_, lean_object* v_e_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_discr_370_, v_discrType_371_, v_resultType_372_, v_t_373_, v_e_374_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___boxed(lean_object* v_discr_382_, lean_object* v_discrType_383_, lean_object* v_resultType_384_, lean_object* v_t_385_, lean_object* v_e_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_){
_start:
{
lean_object* v_res_392_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(v_discr_382_, v_discrType_383_, v_resultType_384_, v_t_385_, v_e_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_);
v_res_392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_392_, 0, _res.v0);
}
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec_ref(v_discrType_383_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__0(lean_object* v_msg_393_){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_394_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0);
v___x_395_ = lean_panic_fn_borrowed(v___x_394_, v_msg_393_);
return v___x_395_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_398_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1));
v___x_399_ = lean_unsigned_to_nat(11u);
v___x_400_ = lean_unsigned_to_nat(138u);
v___x_401_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__0));
v___x_402_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_403_ = l_mkPanicMessageWithDecl(v___x_402_, v___x_401_, v___x_400_, v___x_399_, v___x_398_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(lean_object* v_targetId_404_, size_t v_sz_405_, size_t v_i_406_, lean_object* v_bs_407_){
_start:
{
uint8_t v___x_408_; 
v___x_408_ = lean_usize_dec_lt(v_i_406_, v_sz_405_);
if (v___x_408_ == 0)
{
lean_dec(v_targetId_404_);
return v_bs_407_;
}
else
{
lean_object* v_v_409_; lean_object* v___x_410_; lean_object* v_bs_x27_411_; lean_object* v___y_413_; 
v_v_409_ = lean_array_uget(v_bs_407_, v_i_406_);
v___x_410_ = lean_unsigned_to_nat(0u);
v_bs_x27_411_ = lean_array_uset(v_bs_407_, v_i_406_, v___x_410_);
switch(lean_obj_tag(v_v_409_))
{
case 3:
{
lean_object* v_i_418_; lean_object* v_y_419_; lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_426_; 
v_i_418_ = lean_ctor_get(v_v_409_, 1);
v_y_419_ = lean_ctor_get(v_v_409_, 2);
v_isSharedCheck_426_ = !lean_is_exclusive(v_v_409_);
if (v_isSharedCheck_426_ == 0)
{
lean_object* v_unused_427_; 
v_unused_427_ = lean_ctor_get(v_v_409_, 0);
lean_dec(v_unused_427_);
v___x_421_ = v_v_409_;
v_isShared_422_ = v_isSharedCheck_426_;
goto v_resetjp_420_;
}
else
{
lean_inc(v_y_419_);
lean_inc(v_i_418_);
lean_dec(v_v_409_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_426_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_424_; 
lean_inc(v_targetId_404_);
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 0, v_targetId_404_);
v___x_424_ = v___x_421_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_targetId_404_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_i_418_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_y_419_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
v___y_413_ = v___x_424_;
goto v___jp_412_;
}
}
}
case 5:
{
lean_object* v_i_428_; lean_object* v_offset_429_; lean_object* v_y_430_; lean_object* v_ty_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_438_; 
v_i_428_ = lean_ctor_get(v_v_409_, 1);
v_offset_429_ = lean_ctor_get(v_v_409_, 2);
v_y_430_ = lean_ctor_get(v_v_409_, 3);
v_ty_431_ = lean_ctor_get(v_v_409_, 4);
v_isSharedCheck_438_ = !lean_is_exclusive(v_v_409_);
if (v_isSharedCheck_438_ == 0)
{
lean_object* v_unused_439_; 
v_unused_439_ = lean_ctor_get(v_v_409_, 0);
lean_dec(v_unused_439_);
v___x_433_ = v_v_409_;
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_ty_431_);
lean_inc(v_y_430_);
lean_inc(v_offset_429_);
lean_inc(v_i_428_);
lean_dec(v_v_409_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_438_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_436_; 
lean_inc(v_targetId_404_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 0, v_targetId_404_);
v___x_436_ = v___x_433_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(5, 5, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_targetId_404_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v_i_428_);
lean_ctor_set(v_reuseFailAlloc_437_, 2, v_offset_429_);
lean_ctor_set(v_reuseFailAlloc_437_, 3, v_y_430_);
lean_ctor_set(v_reuseFailAlloc_437_, 4, v_ty_431_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
v___y_413_ = v___x_436_;
goto v___jp_412_;
}
}
}
case 4:
{
lean_object* v_i_440_; lean_object* v_y_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_448_; 
v_i_440_ = lean_ctor_get(v_v_409_, 1);
v_y_441_ = lean_ctor_get(v_v_409_, 2);
v_isSharedCheck_448_ = !lean_is_exclusive(v_v_409_);
if (v_isSharedCheck_448_ == 0)
{
lean_object* v_unused_449_; 
v_unused_449_ = lean_ctor_get(v_v_409_, 0);
lean_dec(v_unused_449_);
v___x_443_ = v_v_409_;
v_isShared_444_ = v_isSharedCheck_448_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_y_441_);
lean_inc(v_i_440_);
lean_dec(v_v_409_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_448_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___x_446_; 
lean_inc(v_targetId_404_);
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 0, v_targetId_404_);
v___x_446_ = v___x_443_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_targetId_404_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_i_440_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v_y_441_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
v___y_413_ = v___x_446_;
goto v___jp_412_;
}
}
}
default: 
{
lean_object* v___x_450_; lean_object* v___x_451_; 
lean_dec(v_v_409_);
v___x_450_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2);
v___x_451_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__0(v___x_450_);
v___y_413_ = v___x_451_;
goto v___jp_412_;
}
}
v___jp_412_:
{
size_t v___x_414_; size_t v___x_415_; lean_object* v___x_416_; 
v___x_414_ = ((size_t)1ULL);
v___x_415_ = lean_usize_add(v_i_406_, v___x_414_);
v___x_416_ = lean_array_uset(v_bs_x27_411_, v_i_406_, v___y_413_);
v_i_406_ = v___x_415_;
v_bs_407_ = v___x_416_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___boxed(lean_object* v_targetId_452_, lean_object* v_sz_453_, lean_object* v_i_454_, lean_object* v_bs_455_){
_start:
{
size_t v_sz_boxed_456_; size_t v_i_boxed_457_; lean_object* v_res_458_; 
v_sz_boxed_456_ = lean_unbox_usize(v_sz_453_);
lean_dec(v_sz_453_);
v_i_boxed_457_ = lean_unbox_usize(v_i_454_);
lean_dec(v_i_454_);
v_res_458_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(v_targetId_452_, v_sz_boxed_456_, v_i_boxed_457_, v_bs_455_);
return v_res_458_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(lean_object* v_targetId_459_, lean_object* v_sets_460_){
_start:
{
size_t v_sz_462_; size_t v___x_463_; lean_object* v___x_464_; uint8_t v_tag_465_; 
v_sz_462_ = lean_array_size(v_sets_460_);
v___x_463_ = ((size_t)0ULL);
v___x_464_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(v_targetId_459_, v_sz_462_, v___x_463_, v_sets_460_);
v_tag_465_ = 0;
struct lean_results_1 _res = {v___x_464_, v_tag_465_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg___boxed(lean_object* v_targetId_466_, lean_object* v_sets_467_, lean_object* v_a_468_){
_start:
{
lean_object* v_res_469_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_targetId_466_, v_sets_467_);
v_res_469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_469_, 0, _res.v0);
}
return v_res_469_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(lean_object* v_targetId_470_, lean_object* v_sets_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_targetId_470_, v_sets_471_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___boxed(lean_object* v_targetId_479_, lean_object* v_sets_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
lean_object* v_res_486_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(v_targetId_479_, v_sets_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec(v_a_484_);
lean_dec_ref(v_a_483_);
lean_dec(v_a_482_);
lean_dec_ref(v_a_481_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(lean_object* v_fvarId_487_, lean_object* v_i_488_, lean_object* v_y_489_, lean_object* v_a_490_){
_start:
{
if (!lean_is_scalar(v_y_489_))
{
lean_object* v_fvarId_495_; uint8_t v___x_496_; lean_object* v___y_497_; uint8_t v___y_498_; 
v_fvarId_495_ = lean_ctor_get(v_y_489_, 0);
v___x_496_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_496_, v_fvarId_495_, v_a_490_);
v___y_497_ = _res.v0;
v___y_498_ = _res.v1;
}
if (v___y_498_ == 0)
{
if (lean_obj_tag(v___y_497_) == 1)
{
lean_object* v_val_499_; 
v_val_499_ = lean_ctor_get(v___y_497_, 0);
lean_inc(v_val_499_);
lean_dec_ref_known(v___y_497_, 1);
if (lean_obj_tag(v_val_499_) == 6)
{
lean_object* v_i_500_; lean_object* v_var_501_; uint8_t v___x_502_; 
v_i_500_ = lean_ctor_get(v_val_499_, 0);
lean_inc(v_i_500_);
v_var_501_ = lean_ctor_get(v_val_499_, 1);
lean_inc(v_var_501_);
lean_dec_ref_known(v_val_499_, 2);
v___x_502_ = lean_nat_dec_eq(v_i_488_, v_i_500_);
lean_dec(v_i_500_);
if (v___x_502_ == 0)
{
uint8_t v_tag_503_; lean_object* v___x_504_; 
lean_dec(v_var_501_);
v_tag_503_ = 0;
v___x_504_ = lean_box(v___x_502_);
struct lean_results_1 _res = {v___x_504_, v_tag_503_};
return _res;
}
else
{
uint8_t v___x_505_; uint8_t v_tag_506_; lean_object* v___x_507_; 
v___x_505_ = l_Lean_instBEqFVarId_beq(v_fvarId_487_, v_var_501_);
lean_dec(v_var_501_);
v_tag_506_ = 0;
v___x_507_ = lean_box(v___x_505_);
struct lean_results_1 _res = {v___x_507_, v_tag_506_};
return _res;
}
}
else
{
uint8_t v___x_508_; uint8_t v_tag_509_; lean_object* v___x_510_; 
lean_dec(v_val_499_);
v___x_508_ = 0;
v_tag_509_ = 0;
v___x_510_ = lean_box(v___x_508_);
struct lean_results_1 _res = {v___x_510_, v_tag_509_};
return _res;
}
}
else
{
uint8_t v___x_511_; uint8_t v_tag_512_; lean_object* v___x_513_; 
lean_dec(v___y_497_);
v___x_511_ = 0;
v_tag_512_ = 0;
v___x_513_ = lean_box(v___x_511_);
struct lean_results_1 _res = {v___x_513_, v_tag_512_};
return _res;
}
}
else
{
uint8_t v_tag_514_; 
v_tag_514_ = 1;
struct lean_results_1 _res = {v___y_497_, v_tag_514_};
return _res;
}
}
else
{
uint8_t v___x_492_; uint8_t v_tag_493_; lean_object* v___x_494_; 
v___x_492_ = 0;
v_tag_493_ = 0;
v___x_494_ = lean_box(v___x_492_);
struct lean_results_1 _res = {v___x_494_, v_tag_493_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg___boxed(lean_object* v_fvarId_515_, lean_object* v_i_516_, lean_object* v_y_517_, lean_object* v_a_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_fvarId_515_, v_i_516_, v_y_517_, v_a_518_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec(v_a_518_);
lean_dec(v_y_517_);
lean_dec(v_i_516_);
lean_dec(v_fvarId_515_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(lean_object* v_fvarId_521_, lean_object* v_i_522_, lean_object* v_y_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_fvarId_521_, v_i_522_, v_y_523_, v_a_525_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___boxed(lean_object* v_fvarId_531_, lean_object* v_i_532_, lean_object* v_y_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(v_fvarId_531_, v_i_532_, v_y_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
lean_dec(v_y_533_);
lean_dec(v_i_532_);
lean_dec(v_fvarId_531_);
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(lean_object* v_fvarId_540_, lean_object* v_i_541_, lean_object* v_y_542_, lean_object* v_a_543_){
_start:
{
uint8_t v___x_545_; lean_object* v___y_546_; uint8_t v___y_547_; 
v___x_545_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_545_, v_y_542_, v_a_543_);
v___y_546_ = _res.v0;
v___y_547_ = _res.v1;
}
if (v___y_547_ == 0)
{
if (lean_obj_tag(v___y_546_) == 1)
{
lean_object* v_val_548_; 
v_val_548_ = lean_ctor_get(v___y_546_, 0);
lean_inc(v_val_548_);
lean_dec_ref_known(v___y_546_, 1);
if (lean_obj_tag(v_val_548_) == 7)
{
lean_object* v_i_549_; lean_object* v_var_550_; uint8_t v___x_551_; 
v_i_549_ = lean_ctor_get(v_val_548_, 0);
lean_inc(v_i_549_);
v_var_550_ = lean_ctor_get(v_val_548_, 1);
lean_inc(v_var_550_);
lean_dec_ref_known(v_val_548_, 2);
v___x_551_ = lean_nat_dec_eq(v_i_541_, v_i_549_);
lean_dec(v_i_549_);
if (v___x_551_ == 0)
{
uint8_t v_tag_552_; lean_object* v___x_553_; 
lean_dec(v_var_550_);
v_tag_552_ = 0;
v___x_553_ = lean_box(v___x_551_);
struct lean_results_1 _res = {v___x_553_, v_tag_552_};
return _res;
}
else
{
uint8_t v___x_554_; uint8_t v_tag_555_; lean_object* v___x_556_; 
v___x_554_ = l_Lean_instBEqFVarId_beq(v_fvarId_540_, v_var_550_);
lean_dec(v_var_550_);
v_tag_555_ = 0;
v___x_556_ = lean_box(v___x_554_);
struct lean_results_1 _res = {v___x_556_, v_tag_555_};
return _res;
}
}
else
{
uint8_t v___x_557_; uint8_t v_tag_558_; lean_object* v___x_559_; 
lean_dec(v_val_548_);
v___x_557_ = 0;
v_tag_558_ = 0;
v___x_559_ = lean_box(v___x_557_);
struct lean_results_1 _res = {v___x_559_, v_tag_558_};
return _res;
}
}
else
{
uint8_t v___x_560_; uint8_t v_tag_561_; lean_object* v___x_562_; 
lean_dec(v___y_546_);
v___x_560_ = 0;
v_tag_561_ = 0;
v___x_562_ = lean_box(v___x_560_);
struct lean_results_1 _res = {v___x_562_, v_tag_561_};
return _res;
}
}
else
{
uint8_t v_tag_563_; 
v_tag_563_ = 1;
struct lean_results_1 _res = {v___y_546_, v_tag_563_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg___boxed(lean_object* v_fvarId_564_, lean_object* v_i_565_, lean_object* v_y_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_fvarId_564_, v_i_565_, v_y_566_, v_a_567_);
v_res_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_569_, 0, _res.v0);
}
lean_dec(v_a_567_);
lean_dec(v_y_566_);
lean_dec(v_i_565_);
lean_dec(v_fvarId_564_);
return v_res_569_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(lean_object* v_fvarId_570_, lean_object* v_i_571_, lean_object* v_y_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_fvarId_570_, v_i_571_, v_y_572_, v_a_574_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___boxed(lean_object* v_fvarId_580_, lean_object* v_i_581_, lean_object* v_y_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(v_fvarId_580_, v_i_581_, v_y_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
lean_dec(v_a_584_);
lean_dec_ref(v_a_583_);
lean_dec(v_y_582_);
lean_dec(v_i_581_);
lean_dec(v_fvarId_580_);
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(lean_object* v_fvarId_589_, lean_object* v_i_590_, lean_object* v_offset_591_, lean_object* v_y_592_, lean_object* v_a_593_){
_start:
{
uint8_t v___x_595_; lean_object* v___y_596_; uint8_t v___y_597_; 
v___x_595_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_595_, v_y_592_, v_a_593_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
if (lean_obj_tag(v___y_596_) == 1)
{
lean_object* v_val_598_; 
v_val_598_ = lean_ctor_get(v___y_596_, 0);
lean_inc(v_val_598_);
lean_dec_ref_known(v___y_596_, 1);
if (lean_obj_tag(v_val_598_) == 8)
{
lean_object* v_n_599_; lean_object* v_offset_600_; lean_object* v_var_601_; uint8_t v___x_602_; 
v_n_599_ = lean_ctor_get(v_val_598_, 0);
lean_inc(v_n_599_);
v_offset_600_ = lean_ctor_get(v_val_598_, 1);
lean_inc(v_offset_600_);
v_var_601_ = lean_ctor_get(v_val_598_, 2);
lean_inc(v_var_601_);
lean_dec_ref_known(v_val_598_, 3);
v___x_602_ = lean_nat_dec_eq(v_i_590_, v_n_599_);
lean_dec(v_n_599_);
if (v___x_602_ == 0)
{
uint8_t v_tag_603_; lean_object* v___x_604_; 
lean_dec(v_var_601_);
lean_dec(v_offset_600_);
v_tag_603_ = 0;
v___x_604_ = lean_box(v___x_602_);
struct lean_results_1 _res = {v___x_604_, v_tag_603_};
return _res;
}
else
{
uint8_t v___x_605_; 
v___x_605_ = lean_nat_dec_eq(v_offset_591_, v_offset_600_);
lean_dec(v_offset_600_);
if (v___x_605_ == 0)
{
uint8_t v_tag_606_; lean_object* v___x_607_; 
lean_dec(v_var_601_);
v_tag_606_ = 0;
v___x_607_ = lean_box(v___x_605_);
struct lean_results_1 _res = {v___x_607_, v_tag_606_};
return _res;
}
else
{
uint8_t v___x_608_; uint8_t v_tag_609_; lean_object* v___x_610_; 
v___x_608_ = l_Lean_instBEqFVarId_beq(v_fvarId_589_, v_var_601_);
lean_dec(v_var_601_);
v_tag_609_ = 0;
v___x_610_ = lean_box(v___x_608_);
struct lean_results_1 _res = {v___x_610_, v_tag_609_};
return _res;
}
}
}
else
{
uint8_t v___x_611_; uint8_t v_tag_612_; lean_object* v___x_613_; 
lean_dec(v_val_598_);
v___x_611_ = 0;
v_tag_612_ = 0;
v___x_613_ = lean_box(v___x_611_);
struct lean_results_1 _res = {v___x_613_, v_tag_612_};
return _res;
}
}
else
{
uint8_t v___x_614_; uint8_t v_tag_615_; lean_object* v___x_616_; 
lean_dec(v___y_596_);
v___x_614_ = 0;
v_tag_615_ = 0;
v___x_616_ = lean_box(v___x_614_);
struct lean_results_1 _res = {v___x_616_, v_tag_615_};
return _res;
}
}
else
{
uint8_t v_tag_617_; 
v_tag_617_ = 1;
struct lean_results_1 _res = {v___y_596_, v_tag_617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg___boxed(lean_object* v_fvarId_618_, lean_object* v_i_619_, lean_object* v_offset_620_, lean_object* v_y_621_, lean_object* v_a_622_, lean_object* v_a_623_){
_start:
{
lean_object* v_res_624_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_fvarId_618_, v_i_619_, v_offset_620_, v_y_621_, v_a_622_);
v_res_624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_624_, 0, _res.v0);
}
lean_dec(v_a_622_);
lean_dec(v_y_621_);
lean_dec(v_offset_620_);
lean_dec(v_i_619_);
lean_dec(v_fvarId_618_);
return v_res_624_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(lean_object* v_fvarId_625_, lean_object* v_i_626_, lean_object* v_offset_627_, lean_object* v_y_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_fvarId_625_, v_i_626_, v_offset_627_, v_y_628_, v_a_630_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___boxed(lean_object* v_fvarId_636_, lean_object* v_i_637_, lean_object* v_offset_638_, lean_object* v_y_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_res_645_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(v_fvarId_636_, v_i_637_, v_offset_638_, v_y_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_);
v_res_645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_645_, 0, _res.v0);
}
lean_dec(v_a_643_);
lean_dec_ref(v_a_642_);
lean_dec(v_a_641_);
lean_dec_ref(v_a_640_);
lean_dec(v_y_639_);
lean_dec(v_offset_638_);
lean_dec(v_i_637_);
lean_dec(v_fvarId_636_);
return v_res_645_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(lean_object* v_msg_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v_toApplicative_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_688_; 
v___x_652_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0);
v___x_653_ = l_StateRefT_x27_instMonad___redArg(v___x_652_);
v_toApplicative_654_ = lean_ctor_get(v___x_653_, 0);
v_isSharedCheck_688_ = !lean_is_exclusive(v___x_653_);
if (v_isSharedCheck_688_ == 0)
{
lean_object* v_unused_689_; 
v_unused_689_ = lean_ctor_get(v___x_653_, 1);
lean_dec(v_unused_689_);
v___x_656_ = v___x_653_;
v_isShared_657_ = v_isSharedCheck_688_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_toApplicative_654_);
lean_dec(v___x_653_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_688_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v_toFunctor_658_; lean_object* v_toSeq_659_; lean_object* v_toSeqLeft_660_; lean_object* v_toSeqRight_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_686_; 
v_toFunctor_658_ = lean_ctor_get(v_toApplicative_654_, 0);
v_toSeq_659_ = lean_ctor_get(v_toApplicative_654_, 2);
v_toSeqLeft_660_ = lean_ctor_get(v_toApplicative_654_, 3);
v_toSeqRight_661_ = lean_ctor_get(v_toApplicative_654_, 4);
v_isSharedCheck_686_ = !lean_is_exclusive(v_toApplicative_654_);
if (v_isSharedCheck_686_ == 0)
{
lean_object* v_unused_687_; 
v_unused_687_ = lean_ctor_get(v_toApplicative_654_, 1);
lean_dec(v_unused_687_);
v___x_663_ = v_toApplicative_654_;
v_isShared_664_ = v_isSharedCheck_686_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_toSeqRight_661_);
lean_inc(v_toSeqLeft_660_);
lean_inc(v_toSeq_659_);
lean_inc(v_toFunctor_658_);
lean_dec(v_toApplicative_654_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_686_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___f_665_; lean_object* v___f_666_; lean_object* v___f_667_; lean_object* v___f_668_; lean_object* v___x_669_; lean_object* v___f_670_; lean_object* v___f_671_; lean_object* v___f_672_; lean_object* v___x_674_; 
v___f_665_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1));
v___f_666_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2));
lean_inc_ref(v_toFunctor_658_);
v___f_667_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_667_, 0, v_toFunctor_658_);
v___f_668_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_668_, 0, v_toFunctor_658_);
v___x_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_669_, 0, v___f_667_);
lean_ctor_set(v___x_669_, 1, v___f_668_);
v___f_670_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_670_, 0, v_toSeqRight_661_);
v___f_671_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_671_, 0, v_toSeqLeft_660_);
v___f_672_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_672_, 0, v_toSeq_659_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v___f_670_);
lean_ctor_set(v___x_663_, 3, v___f_671_);
lean_ctor_set(v___x_663_, 2, v___f_672_);
lean_ctor_set(v___x_663_, 1, v___f_665_);
lean_ctor_set(v___x_663_, 0, v___x_669_);
v___x_674_ = v___x_663_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_685_; 
v_reuseFailAlloc_685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_685_, 0, v___x_669_);
lean_ctor_set(v_reuseFailAlloc_685_, 1, v___f_665_);
lean_ctor_set(v_reuseFailAlloc_685_, 2, v___f_672_);
lean_ctor_set(v_reuseFailAlloc_685_, 3, v___f_671_);
lean_ctor_set(v_reuseFailAlloc_685_, 4, v___f_670_);
v___x_674_ = v_reuseFailAlloc_685_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_676_; 
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 1, v___f_666_);
lean_ctor_set(v___x_656_, 0, v___x_674_);
v___x_676_ = v___x_656_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_674_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v___f_666_);
v___x_676_ = v_reuseFailAlloc_684_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
lean_object* v___x_677_; uint8_t v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___f_681_; lean_object* v___x_648__overap_682_; lean_object* v___x_683_; 
v___x_677_ = l_StateRefT_x27_instMonad___redArg(v___x_676_);
v___x_678_ = 0;
v___x_679_ = lean_box(v___x_678_);
v___x_680_ = l_instInhabitedOfMonad___redArg(v___x_677_, v___x_679_);
v___f_681_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_681_, 0, v___x_680_);
v___x_648__overap_682_ = lean_panic_fn_borrowed(v___f_681_, v_msg_646_);
lean_dec_ref(v___f_681_);
lean_inc(v___y_650_);
lean_inc_ref(v___y_649_);
lean_inc(v___y_648_);
lean_inc_ref(v___y_647_);
v___x_683_ = lean_apply_5(v___x_648__overap_682_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_683_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_683_);
lean_dec_ref(v___x_683_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0___boxed(lean_object* v_msg_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v_res_696_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(v_msg_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_);
v_res_696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_696_, 0, _res.v0);
}
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
return v_res_696_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1(void){
_start:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_698_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1));
v___x_699_ = lean_unsigned_to_nat(13u);
v___x_700_ = lean_unsigned_to_nat(174u);
v___x_701_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__0));
v___x_702_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_703_ = l_mkPanicMessageWithDecl(v___x_702_, v___x_701_, v___x_700_, v___x_699_, v___x_698_);
return v___x_703_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(lean_object* v_selfId_704_, lean_object* v_as_705_, size_t v_sz_706_, size_t v_i_707_, lean_object* v_b_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_a_715_; uint8_t v___x_720_; 
v___x_720_ = lean_usize_dec_lt(v_i_707_, v_sz_706_);
if (v___x_720_ == 0)
{
uint8_t v_tag_721_; 
v_tag_721_ = 0;
struct lean_results_1 _res = {v_b_708_, v_tag_721_};
return _res;
}
else
{
lean_object* v_fst_722_; lean_object* v_snd_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_754_; 
v_fst_722_ = lean_ctor_get(v_b_708_, 0);
v_snd_723_ = lean_ctor_get(v_b_708_, 1);
v_isSharedCheck_754_ = !lean_is_exclusive(v_b_708_);
if (v_isSharedCheck_754_ == 0)
{
v___x_725_ = v_b_708_;
v_isShared_726_ = v_isSharedCheck_754_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_snd_723_);
lean_inc(v_fst_722_);
lean_dec(v_b_708_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_754_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v_a_727_; lean_object* v___y_729_; 
v_a_727_ = lean_array_uget_borrowed(v_as_705_, v_i_707_);
switch(lean_obj_tag(v_a_727_))
{
case 3:
{
lean_object* v_i_742_; lean_object* v_y_743_; lean_object* v___x_744_; 
v_i_742_ = lean_ctor_get(v_a_727_, 1);
v_y_743_ = lean_ctor_get(v_a_727_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_selfId_704_, v_i_742_, v_y_743_, v___y_710_);
v___x_744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_744_, 0, _res.v0);
}
v___y_729_ = v___x_744_;
goto v___jp_728_;
}
case 4:
{
lean_object* v_i_745_; lean_object* v_y_746_; lean_object* v___x_747_; 
v_i_745_ = lean_ctor_get(v_a_727_, 1);
v_y_746_ = lean_ctor_get(v_a_727_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_selfId_704_, v_i_745_, v_y_746_, v___y_710_);
v___x_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_747_, 0, _res.v0);
}
v___y_729_ = v___x_747_;
goto v___jp_728_;
}
case 5:
{
lean_object* v_i_748_; lean_object* v_offset_749_; lean_object* v_y_750_; lean_object* v___x_751_; 
v_i_748_ = lean_ctor_get(v_a_727_, 1);
v_offset_749_ = lean_ctor_get(v_a_727_, 2);
v_y_750_ = lean_ctor_get(v_a_727_, 3);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_selfId_704_, v_i_748_, v_offset_749_, v_y_750_, v___y_710_);
v___x_751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_751_, 0, _res.v0);
}
v___y_729_ = v___x_751_;
goto v___jp_728_;
}
default: 
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(v___x_752_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
v___x_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_753_, 0, _res.v0);
}
v___y_729_ = v___x_753_;
goto v___jp_728_;
}
}
v___jp_728_:
{
if (lean_ptr_tag(v___y_729_) == 0)
{
lean_object* v_a_730_; uint8_t v___x_731_; 
v_a_730_ = lean_ctor_get(v___y_729_, 0);
lean_inc(v_a_730_);
lean_dec_ref_known(v___y_729_, 1);
v___x_731_ = lean_unbox(v_a_730_);
lean_dec(v_a_730_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_734_; 
lean_inc(v_a_727_);
v___x_732_ = lean_array_push(v_fst_722_, v_a_727_);
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 0, v___x_732_);
v___x_734_ = v___x_725_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_snd_723_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
v_a_715_ = v___x_734_;
goto v___jp_714_;
}
}
else
{
lean_object* v___x_736_; lean_object* v___x_738_; 
lean_inc(v_a_727_);
v___x_736_ = lean_array_push(v_snd_723_, v_a_727_);
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 1, v___x_736_);
v___x_738_ = v___x_725_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_fst_722_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v___x_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
v_a_715_ = v___x_738_;
goto v___jp_714_;
}
}
}
else
{
lean_object* v_a_740_; uint8_t v_tag_741_; 
lean_del_object(v___x_725_);
lean_dec(v_snd_723_);
lean_dec(v_fst_722_);
v_a_740_ = lean_ctor_get(v___y_729_, 0);
lean_inc(v_a_740_);
lean_dec_ref_known(v___y_729_, 1);
v_tag_741_ = 1;
struct lean_results_1 _res = {v_a_740_, v_tag_741_};
return _res;
}
}
}
}
v___jp_714_:
{
size_t v___x_716_; size_t v___x_717_; 
v___x_716_ = ((size_t)1ULL);
v___x_717_ = lean_usize_add(v_i_707_, v___x_716_);
v_i_707_ = v___x_717_;
v_b_708_ = v_a_715_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___boxed(lean_object* v_selfId_755_, lean_object* v_as_756_, lean_object* v_sz_757_, lean_object* v_i_758_, lean_object* v_b_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
size_t v_sz_boxed_765_; size_t v_i_boxed_766_; lean_object* v_res_767_; 
v_sz_boxed_765_ = lean_unbox_usize(v_sz_757_);
lean_dec(v_sz_757_);
v_i_boxed_766_ = lean_unbox_usize(v_i_758_);
lean_dec(v_i_758_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(v_selfId_755_, v_as_756_, v_sz_boxed_765_, v_i_boxed_766_, v_b_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
lean_dec(v___y_761_);
lean_dec_ref(v___y_760_);
lean_dec_ref(v_as_756_);
lean_dec(v_selfId_755_);
return v_res_767_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(lean_object* v_selfId_770_, lean_object* v_sets_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_){
_start:
{
lean_object* v___x_777_; size_t v_sz_778_; size_t v___x_779_; lean_object* v___y_780_; uint8_t v___y_781_; 
v___x_777_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0));
v_sz_778_ = lean_array_size(v_sets_771_);
v___x_779_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(v_selfId_770_, v_sets_771_, v_sz_778_, v___x_779_, v___x_777_, v_a_772_, v_a_773_, v_a_774_, v_a_775_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
if (v___y_781_ == 0)
{
lean_object* v_fst_782_; lean_object* v_snd_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_791_; 
v_fst_782_ = lean_ctor_get(v___y_780_, 0);
v_snd_783_ = lean_ctor_get(v___y_780_, 1);
v_isSharedCheck_791_ = !lean_is_exclusive(v___y_780_);
if (v_isSharedCheck_791_ == 0)
{
v___x_785_ = v___y_780_;
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_snd_783_);
lean_inc(v_fst_782_);
lean_dec(v___y_780_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_791_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_788_; 
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 1, v_fst_782_);
lean_ctor_set(v___x_785_, 0, v_snd_783_);
v___x_788_ = v___x_785_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_snd_783_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_fst_782_);
v___x_788_ = v_reuseFailAlloc_790_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
uint8_t v_tag_789_; 
v_tag_789_ = 0;
struct lean_results_1 _res = {v___x_788_, v_tag_789_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_780_, v___y_781_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___boxed(lean_object* v_selfId_792_, lean_object* v_sets_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
lean_object* v_res_799_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(v_selfId_792_, v_sets_793_, v_a_794_, v_a_795_, v_a_796_, v_a_797_);
v_res_799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_799_, 0, _res.v0);
}
lean_dec(v_a_797_);
lean_dec_ref(v_a_796_);
lean_dec(v_a_795_);
lean_dec_ref(v_a_794_);
lean_dec_ref(v_sets_793_);
lean_dec(v_selfId_792_);
return v_res_799_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(lean_object* v_target_800_, lean_object* v_a_801_){
_start:
{
lean_object* v_snd_803_; 
v_snd_803_ = lean_ctor_get(v_a_801_, 1);
lean_inc(v_snd_803_);
switch(lean_obj_tag(v_snd_803_))
{
case 7:
{
lean_object* v_fst_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_823_; 
v_fst_804_ = lean_ctor_get(v_a_801_, 0);
v_isSharedCheck_823_ = !lean_is_exclusive(v_a_801_);
if (v_isSharedCheck_823_ == 0)
{
lean_object* v_unused_824_; 
v_unused_824_ = lean_ctor_get(v_a_801_, 1);
lean_dec(v_unused_824_);
v___x_806_ = v_a_801_;
v_isShared_807_ = v_isSharedCheck_823_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_fst_804_);
lean_dec(v_a_801_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_823_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
lean_object* v_fvarId_808_; lean_object* v_k_809_; uint8_t v___x_810_; 
v_fvarId_808_ = lean_ctor_get(v_snd_803_, 0);
v_k_809_ = lean_ctor_get(v_snd_803_, 3);
v___x_810_ = l_Lean_instBEqFVarId_beq(v_target_800_, v_fvarId_808_);
if (v___x_810_ == 0)
{
lean_object* v___x_812_; 
if (v_isShared_807_ == 0)
{
v___x_812_ = v___x_806_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_fst_804_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v_snd_803_);
v___x_812_ = v_reuseFailAlloc_814_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
uint8_t v_tag_813_; 
v_tag_813_ = 0;
struct lean_results_1 _res = {v___x_812_, v_tag_813_};
return _res;
}
}
else
{
uint8_t v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_819_; 
lean_inc_ref(v_k_809_);
v___x_815_ = 1;
v___x_816_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_815_, v_snd_803_);
lean_dec_ref_known(v_snd_803_, 4);
v___x_817_ = lean_array_push(v_fst_804_, v___x_816_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 1, v_k_809_);
lean_ctor_set(v___x_806_, 0, v___x_817_);
v___x_819_ = v___x_806_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v___x_817_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v_k_809_);
v___x_819_ = v_reuseFailAlloc_822_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
v_a_801_ = v___x_819_;
goto _start;
}
}
}
}
case 9:
{
lean_object* v_fst_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_844_; 
v_fst_825_ = lean_ctor_get(v_a_801_, 0);
v_isSharedCheck_844_ = !lean_is_exclusive(v_a_801_);
if (v_isSharedCheck_844_ == 0)
{
lean_object* v_unused_845_; 
v_unused_845_ = lean_ctor_get(v_a_801_, 1);
lean_dec(v_unused_845_);
v___x_827_ = v_a_801_;
v_isShared_828_ = v_isSharedCheck_844_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_fst_825_);
lean_dec(v_a_801_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_844_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v_fvarId_829_; lean_object* v_k_830_; uint8_t v___x_831_; 
v_fvarId_829_ = lean_ctor_get(v_snd_803_, 0);
v_k_830_ = lean_ctor_get(v_snd_803_, 5);
v___x_831_ = l_Lean_instBEqFVarId_beq(v_target_800_, v_fvarId_829_);
if (v___x_831_ == 0)
{
lean_object* v___x_833_; 
if (v_isShared_828_ == 0)
{
v___x_833_ = v___x_827_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_fst_825_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_snd_803_);
v___x_833_ = v_reuseFailAlloc_835_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
uint8_t v_tag_834_; 
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_833_, v_tag_834_};
return _res;
}
}
else
{
uint8_t v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_840_; 
lean_inc_ref(v_k_830_);
v___x_836_ = 1;
v___x_837_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_836_, v_snd_803_);
lean_dec_ref_known(v_snd_803_, 6);
v___x_838_ = lean_array_push(v_fst_825_, v___x_837_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 1, v_k_830_);
lean_ctor_set(v___x_827_, 0, v___x_838_);
v___x_840_ = v___x_827_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_838_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v_k_830_);
v___x_840_ = v_reuseFailAlloc_843_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
v_a_801_ = v___x_840_;
goto _start;
}
}
}
}
case 8:
{
lean_object* v_fst_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_865_; 
v_fst_846_ = lean_ctor_get(v_a_801_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v_a_801_);
if (v_isSharedCheck_865_ == 0)
{
lean_object* v_unused_866_; 
v_unused_866_ = lean_ctor_get(v_a_801_, 1);
lean_dec(v_unused_866_);
v___x_848_ = v_a_801_;
v_isShared_849_ = v_isSharedCheck_865_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_fst_846_);
lean_dec(v_a_801_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_865_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v_fvarId_850_; lean_object* v_k_851_; uint8_t v___x_852_; 
v_fvarId_850_ = lean_ctor_get(v_snd_803_, 0);
v_k_851_ = lean_ctor_get(v_snd_803_, 3);
v___x_852_ = l_Lean_instBEqFVarId_beq(v_target_800_, v_fvarId_850_);
if (v___x_852_ == 0)
{
lean_object* v___x_854_; 
if (v_isShared_849_ == 0)
{
v___x_854_ = v___x_848_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_fst_846_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_snd_803_);
v___x_854_ = v_reuseFailAlloc_856_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
uint8_t v_tag_855_; 
v_tag_855_ = 0;
struct lean_results_1 _res = {v___x_854_, v_tag_855_};
return _res;
}
}
else
{
uint8_t v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_861_; 
lean_inc_ref(v_k_851_);
v___x_857_ = 1;
v___x_858_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_857_, v_snd_803_);
lean_dec_ref_known(v_snd_803_, 4);
v___x_859_ = lean_array_push(v_fst_846_, v___x_858_);
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 1, v_k_851_);
lean_ctor_set(v___x_848_, 0, v___x_859_);
v___x_861_ = v___x_848_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_864_, 1, v_k_851_);
v___x_861_ = v_reuseFailAlloc_864_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
v_a_801_ = v___x_861_;
goto _start;
}
}
}
}
default: 
{
lean_object* v_fst_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_875_; 
v_fst_867_ = lean_ctor_get(v_a_801_, 0);
v_isSharedCheck_875_ = !lean_is_exclusive(v_a_801_);
if (v_isSharedCheck_875_ == 0)
{
lean_object* v_unused_876_; 
v_unused_876_ = lean_ctor_get(v_a_801_, 1);
lean_dec(v_unused_876_);
v___x_869_ = v_a_801_;
v_isShared_870_ = v_isSharedCheck_875_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_fst_867_);
lean_dec(v_a_801_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_875_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_872_; 
if (v_isShared_870_ == 0)
{
v___x_872_ = v___x_869_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_fst_867_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_snd_803_);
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
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___boxed(lean_object* v_target_877_, lean_object* v_a_878_, lean_object* v___y_879_){
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_877_, v_a_878_);
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
lean_dec(v_target_877_);
return v_res_880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(lean_object* v_target_881_, lean_object* v_k_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_sets_888_; lean_object* v___x_889_; lean_object* v___y_890_; uint8_t v___y_891_; 
v_sets_888_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_889_, 0, v_sets_888_);
lean_ctor_set(v___x_889_, 1, v_k_882_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_881_, v___x_889_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
if (v___y_891_ == 0)
{
lean_object* v_fst_892_; lean_object* v_snd_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_901_; 
v_fst_892_ = lean_ctor_get(v___y_890_, 0);
v_snd_893_ = lean_ctor_get(v___y_890_, 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v___y_890_);
if (v_isSharedCheck_901_ == 0)
{
v___x_895_ = v___y_890_;
v_isShared_896_ = v_isSharedCheck_901_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_snd_893_);
lean_inc(v_fst_892_);
lean_dec(v___y_890_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_901_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_898_; 
if (v_isShared_896_ == 0)
{
v___x_898_ = v___x_895_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_fst_892_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_snd_893_);
v___x_898_ = v_reuseFailAlloc_900_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
uint8_t v_tag_899_; 
v_tag_899_ = 0;
struct lean_results_1 _res = {v___x_898_, v_tag_899_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_890_, v___y_891_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets___boxed(lean_object* v_target_902_, lean_object* v_k_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_){
_start:
{
lean_object* v_res_909_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(v_target_902_, v_k_903_, v_a_904_, v_a_905_, v_a_906_, v_a_907_);
v_res_909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_909_, 0, _res.v0);
}
lean_dec(v_a_907_);
lean_dec_ref(v_a_906_);
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_target_902_);
return v_res_909_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(lean_object* v_target_910_, lean_object* v_inst_911_, lean_object* v_a_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_910_, v_a_912_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___boxed(lean_object* v_target_920_, lean_object* v_inst_921_, lean_object* v_a_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_){
_start:
{
lean_object* v_res_928_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(v_target_920_, v_inst_921_, v_a_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_);
v_res_928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_928_, 0, _res.v0);
}
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec(v_target_920_);
return v_res_928_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_935_ = lean_box(0);
v___x_936_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__3));
v___x_937_ = l_Lean_Expr_const___override(v___x_936_, v___x_935_);
return v___x_937_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(lean_object* v_upperBound_938_, lean_object* v_mask_939_, lean_object* v_origAllocId_940_, lean_object* v_a_941_, lean_object* v_b_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
lean_object* v_a_949_; uint8_t v___x_954_; 
v___x_954_ = lean_nat_dec_lt(v_a_941_, v_upperBound_938_);
if (v___x_954_ == 0)
{
uint8_t v_tag_955_; 
lean_dec(v_a_941_);
lean_dec(v_origAllocId_940_);
v_tag_955_ = 0;
struct lean_results_1 _res = {v_b_942_, v_tag_955_};
return _res;
}
else
{
lean_object* v___x_956_; 
v___x_956_ = lean_array_fget_borrowed(v_mask_939_, v_a_941_);
if (!lean_is_scalar(v___x_956_))
{
v_a_949_ = v_b_942_;
goto v___jp_948_;
}
else
{
uint8_t v___x_957_; uint8_t v___x_958_; lean_object* v___x_959_; lean_object* v___y_960_; uint8_t v___y_961_; 
v___x_957_ = 1;
v___x_958_ = 0;
v___x_959_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_959_, v___y_944_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___y_964_; uint8_t v___y_965_; 
v___x_962_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4);
lean_inc(v_origAllocId_940_);
lean_inc(v_a_941_);
v___x_963_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_963_, 0, v_a_941_);
lean_ctor_set(v___x_963_, 1, v_origAllocId_940_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_957_, v___y_960_, v___x_962_, v___x_963_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
if (v___y_965_ == 0)
{
lean_object* v_fvarId_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v_fvarId_966_ = lean_ctor_get(v___y_964_, 0);
v___x_967_ = lean_unsigned_to_nat(1u);
v___x_968_ = lean_box(0);
lean_inc(v_fvarId_966_);
v___x_969_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_969_, 0, v_fvarId_966_);
lean_ctor_set(v___x_969_, 1, v___x_967_);
lean_ctor_set(v___x_969_, 2, v___x_968_);
lean_ctor_set(v___x_969_, 3, v_b_942_);
lean_ctor_set_uint8(v___x_969_, sizeof(void*)*4, v___x_954_);
lean_ctor_set_uint8(v___x_969_, sizeof(void*)*4 + 1, v___x_958_);
v___x_970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_970_, 0, v___y_964_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
v_a_949_ = v___x_970_;
goto v___jp_948_;
}
else
{
uint8_t v_tag_971_; 
lean_dec_ref(v_b_942_);
lean_dec(v_a_941_);
lean_dec(v_origAllocId_940_);
v_tag_971_ = 1;
struct lean_results_1 _res = {v___y_964_, v_tag_971_};
return _res;
}
}
else
{
uint8_t v_tag_972_; 
lean_dec_ref(v_b_942_);
lean_dec(v_a_941_);
lean_dec(v_origAllocId_940_);
v_tag_972_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_972_};
return _res;
}
}
}
v___jp_948_:
{
lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_950_ = lean_unsigned_to_nat(1u);
v___x_951_ = lean_nat_add(v_a_941_, v___x_950_);
lean_dec(v_a_941_);
v_a_941_ = v___x_951_;
v_b_942_ = v_a_949_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___boxed(lean_object* v_upperBound_973_, lean_object* v_mask_974_, lean_object* v_origAllocId_975_, lean_object* v_a_976_, lean_object* v_b_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
lean_object* v_res_983_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v_upperBound_973_, v_mask_974_, v_origAllocId_975_, v_a_976_, v_b_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v_res_983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_983_, 0, _res.v0);
}
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
lean_dec_ref(v_mask_974_);
lean_dec(v_upperBound_973_);
return v_res_983_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(lean_object* v_origAllocId_984_, lean_object* v_mask_985_, lean_object* v_resetJpId_986_, lean_object* v_isSharedId_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v_code_1001_; 
lean_inc(v_origAllocId_984_);
v___x_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_993_, 0, v_origAllocId_984_);
v___x_994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_994_, 0, v_isSharedId_987_);
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = lean_array_get_size(v_mask_985_);
v___x_997_ = lean_unsigned_to_nat(2u);
v___x_998_ = lean_mk_empty_array_with_capacity(v___x_997_);
v___x_999_ = lean_array_push(v___x_998_, v___x_993_);
v___x_1000_ = lean_array_push(v___x_999_, v___x_994_);
v_code_1001_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_1001_, 0, v_resetJpId_986_);
lean_ctor_set(v_code_1001_, 1, v___x_1000_);
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v___x_996_, v_mask_985_, v_origAllocId_984_, v___x_995_, v_code_1001_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath___boxed(lean_object* v_origAllocId_1004_, lean_object* v_mask_1005_, lean_object* v_resetJpId_1006_, lean_object* v_isSharedId_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v_res_1013_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(v_origAllocId_1004_, v_mask_1005_, v_resetJpId_1006_, v_isSharedId_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_);
v_res_1013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1013_, 0, _res.v0);
}
lean_dec(v_a_1011_);
lean_dec_ref(v_a_1010_);
lean_dec(v_a_1009_);
lean_dec_ref(v_a_1008_);
lean_dec_ref(v_mask_1005_);
return v_res_1013_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(lean_object* v_upperBound_1014_, lean_object* v_mask_1015_, lean_object* v_origAllocId_1016_, lean_object* v_inst_1017_, lean_object* v_R_1018_, lean_object* v_a_1019_, lean_object* v_b_1020_, lean_object* v_c_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v_upperBound_1014_, v_mask_1015_, v_origAllocId_1016_, v_a_1019_, v_b_1020_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___boxed(lean_object* v_upperBound_1029_, lean_object* v_mask_1030_, lean_object* v_origAllocId_1031_, lean_object* v_inst_1032_, lean_object* v_R_1033_, lean_object* v_a_1034_, lean_object* v_b_1035_, lean_object* v_c_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(v_upperBound_1029_, v_mask_1030_, v_origAllocId_1031_, v_inst_1032_, v_R_1033_, v_a_1034_, v_b_1035_, v_c_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec_ref(v_mask_1030_);
lean_dec(v_upperBound_1029_);
return v_res_1042_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(lean_object* v_as_1043_, size_t v_sz_1044_, size_t v_i_1045_, lean_object* v_b_1046_){
_start:
{
lean_object* v_a_1049_; uint8_t v___x_1054_; 
v___x_1054_ = lean_usize_dec_lt(v_i_1045_, v_sz_1044_);
if (v___x_1054_ == 0)
{
uint8_t v_tag_1055_; 
v_tag_1055_ = 0;
struct lean_results_1 _res = {v_b_1046_, v_tag_1055_};
return _res;
}
else
{
lean_object* v_a_1056_; 
v_a_1056_ = lean_array_uget_borrowed(v_as_1043_, v_i_1045_);
if (lean_obj_tag(v_a_1056_) == 1)
{
lean_object* v_val_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; lean_object* v___x_1060_; 
v_val_1057_ = lean_ctor_get(v_a_1056_, 0);
v___x_1058_ = lean_unsigned_to_nat(1u);
v___x_1059_ = 0;
lean_inc(v_val_1057_);
v___x_1060_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_1060_, 0, v_val_1057_);
lean_ctor_set(v___x_1060_, 1, v___x_1058_);
lean_ctor_set(v___x_1060_, 2, v_b_1046_);
lean_ctor_set_uint8(v___x_1060_, sizeof(void*)*3, v___x_1054_);
lean_ctor_set_uint8(v___x_1060_, sizeof(void*)*3 + 1, v___x_1059_);
v_a_1049_ = v___x_1060_;
goto v___jp_1048_;
}
else
{
v_a_1049_ = v_b_1046_;
goto v___jp_1048_;
}
}
v___jp_1048_:
{
size_t v___x_1050_; size_t v___x_1051_; 
v___x_1050_ = ((size_t)1ULL);
v___x_1051_ = lean_usize_add(v_i_1045_, v___x_1050_);
v_i_1045_ = v___x_1051_;
v_b_1046_ = v_a_1049_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg___boxed(lean_object* v_as_1061_, lean_object* v_sz_1062_, lean_object* v_i_1063_, lean_object* v_b_1064_, lean_object* v___y_1065_){
_start:
{
size_t v_sz_boxed_1066_; size_t v_i_boxed_1067_; lean_object* v_res_1068_; 
v_sz_boxed_1066_ = lean_unbox_usize(v_sz_1062_);
lean_dec(v_sz_1062_);
v_i_boxed_1067_ = lean_unbox_usize(v_i_1063_);
lean_dec(v_i_1063_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_as_1061_, v_sz_boxed_1066_, v_i_boxed_1067_, v_b_1064_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec_ref(v_as_1061_);
return v_res_1068_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0(void){
_start:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1069_ = lean_box(0);
v___x_1070_ = lean_unsigned_to_nat(2u);
v___x_1071_ = lean_mk_empty_array_with_capacity(v___x_1070_);
v___x_1072_ = lean_array_push(v___x_1071_, v___x_1069_);
return v___x_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(lean_object* v_origAllocId_1073_, lean_object* v_mask_1074_, lean_object* v_resetJpId_1075_, lean_object* v_isSharedId_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v_code_1085_; lean_object* v___x_1086_; uint8_t v___x_1087_; uint8_t v___x_1088_; lean_object* v___x_1089_; lean_object* v_code_1090_; size_t v_sz_1091_; size_t v___x_1092_; 
v___x_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1082_, 0, v_isSharedId_1076_);
v___x_1083_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0);
v___x_1084_ = lean_array_push(v___x_1083_, v___x_1082_);
v_code_1085_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_1085_, 0, v_resetJpId_1075_);
lean_ctor_set(v_code_1085_, 1, v___x_1084_);
v___x_1086_ = lean_unsigned_to_nat(1u);
v___x_1087_ = 1;
v___x_1088_ = 0;
v___x_1089_ = lean_box(0);
v_code_1090_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_code_1090_, 0, v_origAllocId_1073_);
lean_ctor_set(v_code_1090_, 1, v___x_1086_);
lean_ctor_set(v_code_1090_, 2, v___x_1089_);
lean_ctor_set(v_code_1090_, 3, v_code_1085_);
lean_ctor_set_uint8(v_code_1090_, sizeof(void*)*4, v___x_1087_);
lean_ctor_set_uint8(v_code_1090_, sizeof(void*)*4 + 1, v___x_1088_);
v_sz_1091_ = lean_array_size(v_mask_1074_);
v___x_1092_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_mask_1074_, v_sz_1091_, v___x_1092_, v_code_1090_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___boxed(lean_object* v_origAllocId_1095_, lean_object* v_mask_1096_, lean_object* v_resetJpId_1097_, lean_object* v_isSharedId_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_){
_start:
{
lean_object* v_res_1104_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(v_origAllocId_1095_, v_mask_1096_, v_resetJpId_1097_, v_isSharedId_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
v_res_1104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1104_, 0, _res.v0);
}
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec(v_a_1100_);
lean_dec_ref(v_a_1099_);
lean_dec_ref(v_mask_1096_);
return v_res_1104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(lean_object* v_as_1105_, size_t v_sz_1106_, size_t v_i_1107_, lean_object* v_b_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_as_1105_, v_sz_1106_, v_i_1107_, v_b_1108_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___boxed(lean_object* v_as_1116_, lean_object* v_sz_1117_, lean_object* v_i_1118_, lean_object* v_b_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
size_t v_sz_boxed_1125_; size_t v_i_boxed_1126_; lean_object* v_res_1127_; 
v_sz_boxed_1125_ = lean_unbox_usize(v_sz_1117_);
lean_dec(v_sz_1117_);
v_i_boxed_1126_ = lean_unbox_usize(v_i_1118_);
lean_dec(v_i_1118_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(v_as_1116_, v_sz_boxed_1125_, v_i_boxed_1126_, v_b_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec_ref(v_as_1116_);
return v_res_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(lean_object* v_upperBound_1128_, lean_object* v_args_1129_, lean_object* v_origAllocId_1130_, lean_object* v_resetTokenId_1131_, lean_object* v_a_1132_, lean_object* v_b_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v_a_1137_; uint8_t v___x_1142_; 
v___x_1142_ = lean_nat_dec_lt(v_a_1132_, v_upperBound_1128_);
if (v___x_1142_ == 0)
{
uint8_t v_tag_1143_; 
lean_dec(v_a_1132_);
lean_dec(v_resetTokenId_1131_);
v_tag_1143_ = 0;
struct lean_results_1 _res = {v_b_1133_, v_tag_1143_};
return _res;
}
else
{
lean_object* v___x_1144_; lean_object* v___y_1145_; uint8_t v___y_1146_; 
v___x_1144_ = lean_array_fget_borrowed(v_args_1129_, v_a_1132_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_origAllocId_1130_, v_a_1132_, v___x_1144_, v___y_1134_);
v___y_1145_ = _res.v0;
v___y_1146_ = _res.v1;
}
if (v___y_1146_ == 0)
{
uint8_t v___x_1147_; 
v___x_1147_ = lean_unbox(v___y_1145_);
lean_dec(v___y_1145_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; 
lean_inc(v___x_1144_);
lean_inc(v_a_1132_);
lean_inc(v_resetTokenId_1131_);
v___x_1148_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v___x_1148_, 0, v_resetTokenId_1131_);
lean_ctor_set(v___x_1148_, 1, v_a_1132_);
lean_ctor_set(v___x_1148_, 2, v___x_1144_);
lean_ctor_set(v___x_1148_, 3, v_b_1133_);
v_a_1137_ = v___x_1148_;
goto v___jp_1136_;
}
else
{
v_a_1137_ = v_b_1133_;
goto v___jp_1136_;
}
}
else
{
uint8_t v_tag_1149_; 
lean_dec_ref(v_b_1133_);
lean_dec(v_a_1132_);
lean_dec(v_resetTokenId_1131_);
v_tag_1149_ = 1;
struct lean_results_1 _res = {v___y_1145_, v_tag_1149_};
return _res;
}
}
v___jp_1136_:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1138_ = lean_unsigned_to_nat(1u);
v___x_1139_ = lean_nat_add(v_a_1132_, v___x_1138_);
lean_dec(v_a_1132_);
v_a_1132_ = v___x_1139_;
v_b_1133_ = v_a_1137_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg___boxed(lean_object* v_upperBound_1150_, lean_object* v_args_1151_, lean_object* v_origAllocId_1152_, lean_object* v_resetTokenId_1153_, lean_object* v_a_1154_, lean_object* v_b_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_res_1158_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v_upperBound_1150_, v_args_1151_, v_origAllocId_1152_, v_resetTokenId_1153_, v_a_1154_, v_b_1155_, v___y_1156_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v___y_1156_);
lean_dec(v_origAllocId_1152_);
lean_dec_ref(v_args_1151_);
lean_dec(v_upperBound_1150_);
return v_res_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(lean_object* v_resetTokenId_1159_, lean_object* v_info_1160_, uint8_t v_update_1161_, lean_object* v_args_1162_, lean_object* v_contJpId_1163_, lean_object* v_origAllocId_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_){
_start:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v_code_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; 
lean_inc_n(v_resetTokenId_1159_, 2);
v___x_1170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1170_, 0, v_resetTokenId_1159_);
v___x_1171_ = lean_unsigned_to_nat(0u);
v___x_1172_ = lean_array_get_size(v_args_1162_);
v___x_1173_ = lean_unsigned_to_nat(1u);
v___x_1174_ = lean_mk_empty_array_with_capacity(v___x_1173_);
v___x_1175_ = lean_array_push(v___x_1174_, v___x_1170_);
v_code_1176_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_1176_, 0, v_contJpId_1163_);
lean_ctor_set(v_code_1176_, 1, v___x_1175_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v___x_1172_, v_args_1162_, v_origAllocId_1164_, v_resetTokenId_1159_, v___x_1171_, v_code_1176_, v_a_1166_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
if (v_update_1161_ == 0)
{
lean_dec(v_resetTokenId_1159_);
struct lean_results_1 _res = {v___y_1177_, v___y_1178_};
return _res;
}
else
{
lean_object* v_cidx_1179_; lean_object* v___x_1180_; uint8_t v_tag_1181_; 
v_cidx_1179_ = lean_ctor_get(v_info_1160_, 1);
lean_inc(v_cidx_1179_);
v___x_1180_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1180_, 0, v_resetTokenId_1159_);
lean_ctor_set(v___x_1180_, 1, v_cidx_1179_);
lean_ctor_set(v___x_1180_, 2, v___y_1177_);
v_tag_1181_ = 0;
struct lean_results_1 _res = {v___x_1180_, v_tag_1181_};
return _res;
}
}
else
{
lean_dec(v_resetTokenId_1159_);
struct lean_results_1 _res = {v___y_1177_, v___y_1178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath___boxed(lean_object* v_resetTokenId_1182_, lean_object* v_info_1183_, lean_object* v_update_1184_, lean_object* v_args_1185_, lean_object* v_contJpId_1186_, lean_object* v_origAllocId_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_){
_start:
{
uint8_t v_update_boxed_1193_; lean_object* v_res_1194_; 
v_update_boxed_1193_ = lean_unbox(v_update_1184_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(v_resetTokenId_1182_, v_info_1183_, v_update_boxed_1193_, v_args_1185_, v_contJpId_1186_, v_origAllocId_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
lean_dec(v_a_1189_);
lean_dec_ref(v_a_1188_);
lean_dec(v_origAllocId_1187_);
lean_dec_ref(v_args_1185_);
lean_dec_ref(v_info_1183_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(lean_object* v_upperBound_1195_, lean_object* v_args_1196_, lean_object* v_origAllocId_1197_, lean_object* v_resetTokenId_1198_, lean_object* v_inst_1199_, lean_object* v_R_1200_, lean_object* v_a_1201_, lean_object* v_b_1202_, lean_object* v_c_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v_upperBound_1195_, v_args_1196_, v_origAllocId_1197_, v_resetTokenId_1198_, v_a_1201_, v_b_1202_, v___y_1205_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___boxed(lean_object* v_upperBound_1211_, lean_object* v_args_1212_, lean_object* v_origAllocId_1213_, lean_object* v_resetTokenId_1214_, lean_object* v_inst_1215_, lean_object* v_R_1216_, lean_object* v_a_1217_, lean_object* v_b_1218_, lean_object* v_c_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v_res_1225_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(v_upperBound_1211_, v_args_1212_, v_origAllocId_1213_, v_resetTokenId_1214_, v_inst_1215_, v_R_1216_, v_a_1217_, v_b_1218_, v_c_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
v_res_1225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1225_, 0, _res.v0);
}
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v_origAllocId_1213_);
lean_dec_ref(v_args_1212_);
lean_dec(v_upperBound_1211_);
return v_res_1225_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(lean_object* v_decl_1229_, lean_object* v_info_1230_, lean_object* v_args_1231_, lean_object* v_contJpId_1232_, lean_object* v_selfSets_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v___x_1239_; lean_object* v___y_1240_; uint8_t v___y_1241_; 
v___x_1239_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1239_, v_a_1235_);
v___y_1240_ = _res.v0;
v___y_1241_ = _res.v1;
}
if (v___y_1241_ == 0)
{
lean_object* v_type_1242_; uint8_t v___x_1243_; lean_object* v___x_1244_; lean_object* v___y_1245_; uint8_t v___y_1246_; 
v_type_1242_ = lean_ctor_get(v_decl_1229_, 2);
lean_inc_ref(v_type_1242_);
lean_dec_ref(v_decl_1229_);
v___x_1243_ = 1;
v___x_1244_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1244_, 0, v_info_1230_);
lean_ctor_set(v___x_1244_, 1, v_args_1231_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1243_, v___y_1240_, v_type_1242_, v___x_1244_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_);
v___y_1245_ = _res.v0;
v___y_1246_ = _res.v1;
}
if (v___y_1246_ == 0)
{
lean_object* v_fvarId_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___y_1253_; uint8_t v___y_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v_tag_1257_; 
v_fvarId_1247_ = lean_ctor_get(v___y_1245_, 0);
lean_inc_n(v_fvarId_1247_, 2);
v___x_1248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1248_, 0, v_fvarId_1247_);
v___x_1249_ = lean_unsigned_to_nat(1u);
v___x_1250_ = lean_mk_empty_array_with_capacity(v___x_1249_);
v___x_1251_ = lean_array_push(v___x_1250_, v___x_1248_);
v___x_1252_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1252_, 0, v_contJpId_1232_);
lean_ctor_set(v___x_1252_, 1, v___x_1251_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_fvarId_1247_, v_selfSets_1233_);
v___y_1253_ = _res.v0;
v___y_1254_ = _res.v1;
}
v___x_1255_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_1253_, v___x_1252_);
lean_dec(v___y_1253_);
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___y_1245_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
v_tag_1257_ = 0;
struct lean_results_1 _res = {v___x_1256_, v_tag_1257_};
return _res;
}
else
{
uint8_t v_tag_1258_; 
lean_dec_ref(v_selfSets_1233_);
lean_dec(v_contJpId_1232_);
v_tag_1258_ = 1;
struct lean_results_1 _res = {v___y_1245_, v_tag_1258_};
return _res;
}
}
else
{
uint8_t v_tag_1259_; 
lean_dec_ref(v_selfSets_1233_);
lean_dec(v_contJpId_1232_);
lean_dec_ref(v_args_1231_);
lean_dec_ref(v_info_1230_);
lean_dec_ref(v_decl_1229_);
v_tag_1259_ = 1;
struct lean_results_1 _res = {v___y_1240_, v_tag_1259_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___boxed(lean_object* v_decl_1260_, lean_object* v_info_1261_, lean_object* v_args_1262_, lean_object* v_contJpId_1263_, lean_object* v_selfSets_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_){
_start:
{
lean_object* v_res_1270_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(v_decl_1260_, v_info_1261_, v_args_1262_, v_contJpId_1263_, v_selfSets_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v_res_1270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1270_, 0, _res.v0);
}
lean_dec(v_a_1268_);
lean_dec_ref(v_a_1267_);
lean_dec(v_a_1266_);
lean_dec_ref(v_a_1265_);
return v_res_1270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(lean_object* v_alt_1271_, lean_object* v_f_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
lean_object* v___y_1279_; 
switch(lean_ptr_tag(v_alt_1271_))
{
case 0:
{
lean_object* v_code_1286_; 
v_code_1286_ = lean_ctor_get(v_alt_1271_, 2);
lean_inc_ref(v_code_1286_);
v___y_1279_ = v_code_1286_;
goto v___jp_1278_;
}
case 1:
{
lean_object* v_code_1287_; 
v_code_1287_ = lean_ctor_get(v_alt_1271_, 1);
lean_inc_ref(v_code_1287_);
v___y_1279_ = v_code_1287_;
goto v___jp_1278_;
}
case 2:
{
lean_object* v_code_1288_; 
v_code_1288_ = lean_ctor_get(v_alt_1271_, 0);
lean_inc_ref(v_code_1288_);
v___y_1279_ = v_code_1288_;
goto v___jp_1278_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1278_:
{
lean_object* v___x_1280_; 
lean_inc(v___y_1276_);
lean_inc_ref(v___y_1275_);
lean_inc(v___y_1274_);
lean_inc_ref(v___y_1273_);
v___x_1280_ = lean_apply_6(v_f_1272_, v___y_1279_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, lean_box(0));
if (lean_ptr_tag(v___x_1280_) == 0)
{
lean_object* v_a_1281_; lean_object* v___x_1282_; uint8_t v_tag_1283_; 
v_a_1281_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1281_);
lean_dec_ref_known(v___x_1280_, 1);
v___x_1282_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_1271_, v_a_1281_);
v_tag_1283_ = 0;
struct lean_results_1 _res = {v___x_1282_, v_tag_1283_};
return _res;
}
else
{
lean_object* v_a_1284_; uint8_t v_tag_1285_; 
lean_dec_ref(v_alt_1271_);
v_a_1284_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1284_);
lean_dec_ref_known(v___x_1280_, 1);
v_tag_1285_ = 1;
struct lean_results_1 _res = {v_a_1284_, v_tag_1285_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg___boxed(lean_object* v_alt_1289_, lean_object* v_f_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_){
_start:
{
lean_object* v_res_1296_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_alt_1289_, v_f_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_);
v_res_1296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1296_, 0, _res.v0);
}
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
return v_res_1296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(uint8_t v_pu_1297_, lean_object* v_alt_1298_, lean_object* v_f_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_alt_1298_, v_f_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___boxed(lean_object* v_pu_1307_, lean_object* v_alt_1308_, lean_object* v_f_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
uint8_t v_pu_boxed_1315_; lean_object* v_res_1316_; 
v_pu_boxed_1315_ = lean_unbox(v_pu_1307_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(v_pu_boxed_1315_, v_alt_1308_, v_f_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
v_res_1316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1316_, 0, _res.v0);
}
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
return v_res_1316_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1317_; 
v___x_1317_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1317_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(lean_object* v_msg_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v_toApplicative_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1359_; 
v___x_1324_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0);
v___x_1325_ = l_StateRefT_x27_instMonad___redArg(v___x_1324_);
v_toApplicative_1326_ = lean_ctor_get(v___x_1325_, 0);
v_isSharedCheck_1359_ = !lean_is_exclusive(v___x_1325_);
if (v_isSharedCheck_1359_ == 0)
{
lean_object* v_unused_1360_; 
v_unused_1360_ = lean_ctor_get(v___x_1325_, 1);
lean_dec(v_unused_1360_);
v___x_1328_ = v___x_1325_;
v_isShared_1329_ = v_isSharedCheck_1359_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_toApplicative_1326_);
lean_dec(v___x_1325_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1359_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v_toFunctor_1330_; lean_object* v_toSeq_1331_; lean_object* v_toSeqLeft_1332_; lean_object* v_toSeqRight_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1357_; 
v_toFunctor_1330_ = lean_ctor_get(v_toApplicative_1326_, 0);
v_toSeq_1331_ = lean_ctor_get(v_toApplicative_1326_, 2);
v_toSeqLeft_1332_ = lean_ctor_get(v_toApplicative_1326_, 3);
v_toSeqRight_1333_ = lean_ctor_get(v_toApplicative_1326_, 4);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_toApplicative_1326_);
if (v_isSharedCheck_1357_ == 0)
{
lean_object* v_unused_1358_; 
v_unused_1358_ = lean_ctor_get(v_toApplicative_1326_, 1);
lean_dec(v_unused_1358_);
v___x_1335_ = v_toApplicative_1326_;
v_isShared_1336_ = v_isSharedCheck_1357_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_toSeqRight_1333_);
lean_inc(v_toSeqLeft_1332_);
lean_inc(v_toSeq_1331_);
lean_inc(v_toFunctor_1330_);
lean_dec(v_toApplicative_1326_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1357_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v___f_1337_; lean_object* v___f_1338_; lean_object* v___f_1339_; lean_object* v___f_1340_; lean_object* v___x_1341_; lean_object* v___f_1342_; lean_object* v___f_1343_; lean_object* v___f_1344_; lean_object* v___x_1346_; 
v___f_1337_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1));
v___f_1338_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1330_);
v___f_1339_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1339_, 0, v_toFunctor_1330_);
v___f_1340_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1340_, 0, v_toFunctor_1330_);
v___x_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1341_, 0, v___f_1339_);
lean_ctor_set(v___x_1341_, 1, v___f_1340_);
v___f_1342_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1342_, 0, v_toSeqRight_1333_);
v___f_1343_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1343_, 0, v_toSeqLeft_1332_);
v___f_1344_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1344_, 0, v_toSeq_1331_);
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 4, v___f_1342_);
lean_ctor_set(v___x_1335_, 3, v___f_1343_);
lean_ctor_set(v___x_1335_, 2, v___f_1344_);
lean_ctor_set(v___x_1335_, 1, v___f_1337_);
lean_ctor_set(v___x_1335_, 0, v___x_1341_);
v___x_1346_ = v___x_1335_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1341_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v___f_1337_);
lean_ctor_set(v_reuseFailAlloc_1356_, 2, v___f_1344_);
lean_ctor_set(v_reuseFailAlloc_1356_, 3, v___f_1343_);
lean_ctor_set(v_reuseFailAlloc_1356_, 4, v___f_1342_);
v___x_1346_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
lean_object* v___x_1348_; 
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 1, v___f_1338_);
lean_ctor_set(v___x_1328_, 0, v___x_1346_);
v___x_1348_ = v___x_1328_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1346_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v___f_1338_);
v___x_1348_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___f_1352_; lean_object* v___x_5347__overap_1353_; lean_object* v___x_1354_; 
v___x_1349_ = l_StateRefT_x27_instMonad___redArg(v___x_1348_);
v___x_1350_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0);
v___x_1351_ = l_instInhabitedOfMonad___redArg(v___x_1349_, v___x_1350_);
v___f_1352_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1352_, 0, v___x_1351_);
v___x_5347__overap_1353_ = lean_panic_fn_borrowed(v___f_1352_, v_msg_1318_);
lean_dec_ref(v___f_1352_);
lean_inc(v___y_1322_);
lean_inc_ref(v___y_1321_);
lean_inc(v___y_1320_);
lean_inc_ref(v___y_1319_);
v___x_1354_ = lean_apply_5(v___x_5347__overap_1353_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1354_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1354_);
lean_dec_ref(v___x_1354_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___boxed(lean_object* v_msg_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v_res_1367_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(v_msg_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_);
v_res_1367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1367_, 0, _res.v0);
}
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
return v_res_1367_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4(void){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1374_ = lean_box(0);
v___x_1375_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__3));
v___x_1376_ = l_Lean_Expr_const___override(v___x_1375_, v___x_1374_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0___boxed(lean_object* v_resetTokenId_1377_, lean_object* v_origAllocId_1378_, lean_object* v_isSharedId_1379_, lean_object* v_resultType_1380_, lean_object* v_x_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v_res_1387_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(v_resetTokenId_1377_, v_origAllocId_1378_, v_isSharedId_1379_, v_resultType_1380_, v_x_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
v_res_1387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1387_, 0, _res.v0);
}
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
return v_res_1387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(lean_object* v_resetTokenId_1388_, lean_object* v_origAllocId_1389_, lean_object* v_isSharedId_1390_, lean_object* v_resultType_1391_, lean_object* v_i_1392_, lean_object* v_as_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
lean_object* v___x_1399_; uint8_t v___x_1400_; 
v___x_1399_ = lean_array_get_size(v_as_1393_);
v___x_1400_ = lean_nat_dec_lt(v_i_1392_, v___x_1399_);
if (v___x_1400_ == 0)
{
uint8_t v_tag_1401_; 
lean_dec(v_i_1392_);
lean_dec_ref(v_resultType_1391_);
lean_dec(v_isSharedId_1390_);
lean_dec(v_origAllocId_1389_);
lean_dec(v_resetTokenId_1388_);
v_tag_1401_ = 0;
struct lean_results_1 _res = {v_as_1393_, v_tag_1401_};
return _res;
}
else
{
lean_object* v___f_1402_; lean_object* v_a_1403_; lean_object* v___y_1404_; uint8_t v___y_1405_; 
lean_inc_ref(v_resultType_1391_);
lean_inc(v_isSharedId_1390_);
lean_inc(v_origAllocId_1389_);
lean_inc(v_resetTokenId_1388_);
v___f_1402_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1402_, 0, v_resetTokenId_1388_);
lean_closure_set(v___f_1402_, 1, v_origAllocId_1389_);
lean_closure_set(v___f_1402_, 2, v_isSharedId_1390_);
lean_closure_set(v___f_1402_, 3, v_resultType_1391_);
v_a_1403_ = lean_array_fget_borrowed(v_as_1393_, v_i_1392_);
lean_inc(v_a_1403_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_a_1403_, v___f_1402_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v___y_1404_ = _res.v0;
v___y_1405_ = _res.v1;
}
if (v___y_1405_ == 0)
{
size_t v___x_1406_; size_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1406_ = lean_ptr_addr(v_a_1403_);
v___x_1407_ = lean_ptr_addr(v___y_1404_);
v___x_1408_ = lean_usize_dec_eq(v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1409_ = lean_unsigned_to_nat(1u);
v___x_1410_ = lean_nat_add(v_i_1392_, v___x_1409_);
v___x_1411_ = lean_array_fset(v_as_1393_, v_i_1392_, v___y_1404_);
lean_dec(v_i_1392_);
v_i_1392_ = v___x_1410_;
v_as_1393_ = v___x_1411_;
goto _start;
}
else
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
lean_dec(v___y_1404_);
v___x_1414_ = lean_unsigned_to_nat(1u);
v___x_1415_ = lean_nat_add(v_i_1392_, v___x_1414_);
lean_dec(v_i_1392_);
v_i_1392_ = v___x_1415_;
goto _start;
}
}
else
{
uint8_t v_tag_1418_; 
lean_dec_ref(v_as_1393_);
lean_dec(v_i_1392_);
lean_dec_ref(v_resultType_1391_);
lean_dec(v_isSharedId_1390_);
lean_dec(v_origAllocId_1389_);
lean_dec(v_resetTokenId_1388_);
v_tag_1418_ = 1;
struct lean_results_1 _res = {v___y_1404_, v_tag_1418_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7(void){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
v___x_1421_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6));
v___x_1422_ = lean_unsigned_to_nat(6u);
v___x_1423_ = lean_unsigned_to_nat(208u);
v___x_1424_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5));
v___x_1425_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_1426_ = l_mkPanicMessageWithDecl(v___x_1425_, v___x_1424_, v___x_1423_, v___x_1422_, v___x_1421_);
return v___x_1426_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(lean_object* v_resetTokenId_1427_, lean_object* v_code_1428_, lean_object* v_origAllocId_1429_, lean_object* v_isSharedId_1430_, lean_object* v_currentRetType_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_){
_start:
{
switch(lean_ptr_tag(v_code_1428_))
{
case 0:
{
lean_object* v_decl_1437_; lean_object* v_value_1438_; 
v_decl_1437_ = lean_ctor_get(v_code_1428_, 0);
v_value_1438_ = lean_ctor_get(v_decl_1437_, 3);
lean_inc(v_value_1438_);
if (lean_obj_tag(v_value_1438_) == 12)
{
lean_object* v_k_1439_; lean_object* v_fvarId_1440_; lean_object* v_binderName_1441_; lean_object* v_type_1442_; lean_object* v_var_1443_; lean_object* v_i_1444_; uint8_t v_updateHeader_1445_; lean_object* v_args_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1514_; 
v_k_1439_ = lean_ctor_get(v_code_1428_, 1);
v_fvarId_1440_ = lean_ctor_get(v_decl_1437_, 0);
v_binderName_1441_ = lean_ctor_get(v_decl_1437_, 1);
v_type_1442_ = lean_ctor_get(v_decl_1437_, 2);
v_var_1443_ = lean_ctor_get(v_value_1438_, 0);
v_i_1444_ = lean_ctor_get(v_value_1438_, 1);
v_updateHeader_1445_ = lean_ctor_get_uint8(v_value_1438_, sizeof(void*)*3);
v_args_1446_ = lean_ctor_get(v_value_1438_, 2);
v_isSharedCheck_1514_ = !lean_is_exclusive(v_value_1438_);
if (v_isSharedCheck_1514_ == 0)
{
v___x_1448_ = v_value_1438_;
v_isShared_1449_ = v_isSharedCheck_1514_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_args_1446_);
lean_inc(v_i_1444_);
lean_inc(v_var_1443_);
lean_dec(v_value_1438_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1514_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
uint8_t v___x_1450_; 
v___x_1450_ = l_Lean_instBEqFVarId_beq(v_resetTokenId_1427_, v_var_1443_);
lean_dec(v_var_1443_);
if (v___x_1450_ == 0)
{
lean_object* v___y_1451_; uint8_t v___y_1452_; 
lean_del_object(v___x_1448_);
lean_dec_ref(v_args_1446_);
lean_dec_ref(v_i_1444_);
lean_inc_ref(v_k_1439_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1439_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
if (v___y_1452_ == 0)
{
size_t v___x_1453_; size_t v___x_1454_; uint8_t v___x_1455_; 
v___x_1453_ = lean_ptr_addr(v_k_1439_);
v___x_1454_ = lean_ptr_addr(v___y_1451_);
v___x_1455_ = lean_usize_dec_eq(v___x_1453_, v___x_1454_);
if (v___x_1455_ == 0)
{
lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1463_; 
lean_inc_ref(v_decl_1437_);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1463_ == 0)
{
lean_object* v_unused_1464_; lean_object* v_unused_1465_; 
v_unused_1464_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1465_);
v___x_1457_ = v_code_1428_;
v_isShared_1458_ = v_isSharedCheck_1463_;
goto v_resetjp_1456_;
}
else
{
lean_dec(v_code_1428_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1463_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v___x_1460_; 
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 1, v___y_1451_);
v___x_1460_ = v___x_1457_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v_decl_1437_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v___y_1451_);
v___x_1460_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
uint8_t v_tag_1461_; 
v_tag_1461_ = 0;
struct lean_results_1 _res = {v___x_1460_, v_tag_1461_};
return _res;
}
}
}
else
{
uint8_t v_tag_1466_; 
lean_dec(v___y_1451_);
v_tag_1466_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1466_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 2);
struct lean_results_1 _res = {v___y_1451_, v___y_1452_};
return _res;
}
}
else
{
lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1511_; 
lean_inc_ref(v_k_1439_);
lean_inc_ref(v_decl_1437_);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1511_ == 0)
{
lean_object* v_unused_1512_; lean_object* v_unused_1513_; 
v_unused_1512_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1512_);
v_unused_1513_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1513_);
v___x_1468_ = v_code_1428_;
v_isShared_1469_ = v_isSharedCheck_1511_;
goto v_resetjp_1467_;
}
else
{
lean_dec(v_code_1428_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1511_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
uint8_t v___x_1470_; lean_object* v___y_1471_; uint8_t v___y_1472_; 
v___x_1470_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(v_fvarId_1440_, v_k_1439_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1471_ = _res.v0;
v___y_1472_ = _res.v1;
}
if (v___y_1472_ == 0)
{
lean_object* v_fst_1473_; lean_object* v_snd_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
v_fst_1473_ = lean_ctor_get(v___y_1471_, 0);
lean_inc(v_fst_1473_);
v_snd_1474_ = lean_ctor_get(v___y_1471_, 1);
lean_inc(v_snd_1474_);
lean_dec(v___y_1471_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(v_origAllocId_1429_, v_fst_1473_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
lean_dec(v_fst_1473_);
if (v___y_1476_ == 0)
{
lean_object* v_fst_1477_; lean_object* v_snd_1478_; uint8_t v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1482_; 
v_fst_1477_ = lean_ctor_get(v___y_1475_, 0);
lean_inc(v_fst_1477_);
v_snd_1478_ = lean_ctor_get(v___y_1475_, 1);
lean_inc(v_snd_1478_);
lean_dec(v___y_1475_);
v___x_1479_ = 1;
v___x_1480_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_1478_, v_snd_1474_);
lean_dec(v_snd_1478_);
lean_inc_ref(v_type_1442_);
lean_inc(v_binderName_1441_);
lean_inc(v_fvarId_1440_);
if (v_isShared_1449_ == 0)
{
lean_ctor_set_tag(v___x_1448_, 0);
lean_ctor_set(v___x_1448_, 2, v_type_1442_);
lean_ctor_set(v___x_1448_, 1, v_binderName_1441_);
lean_ctor_set(v___x_1448_, 0, v_fvarId_1440_);
v___x_1482_ = v___x_1448_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v_fvarId_1440_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_binderName_1441_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_type_1442_);
v___x_1482_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
lean_object* v___x_1483_; lean_object* v___y_1484_; uint8_t v___y_1485_; 
lean_ctor_set_uint8(v___x_1482_, sizeof(void*)*3, v___x_1470_);
v___x_1483_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1483_, v_a_1433_);
v___y_1484_ = _res.v0;
v___y_1485_ = _res.v1;
}
if (v___y_1485_ == 0)
{
lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___y_1489_; uint8_t v___y_1490_; 
v___x_1486_ = lean_unsigned_to_nat(1u);
v___x_1487_ = lean_mk_empty_array_with_capacity(v___x_1486_);
v___x_1488_ = lean_array_push(v___x_1487_, v___x_1482_);
lean_inc_ref(v_currentRetType_1431_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFunDecl(v___x_1479_, v___y_1484_, v_currentRetType_1431_, v___x_1488_, v___x_1480_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1489_ = _res.v0;
v___y_1490_ = _res.v1;
}
if (v___y_1490_ == 0)
{
lean_object* v_fvarId_1491_; lean_object* v___y_1492_; uint8_t v___y_1493_; 
v_fvarId_1491_ = lean_ctor_get(v___y_1489_, 0);
lean_inc(v_fvarId_1491_);
lean_inc_ref(v_args_1446_);
lean_inc_ref(v_i_1444_);
lean_inc_ref(v_decl_1437_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(v_decl_1437_, v_i_1444_, v_args_1446_, v_fvarId_1491_, v_fst_1477_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1492_ = _res.v0;
v___y_1493_ = _res.v1;
}
if (v___y_1493_ == 0)
{
lean_object* v___y_1494_; uint8_t v___y_1495_; 
lean_inc(v_fvarId_1491_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(v_resetTokenId_1427_, v_i_1444_, v_updateHeader_1445_, v_args_1446_, v_fvarId_1491_, v_origAllocId_1429_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1494_ = _res.v0;
v___y_1495_ = _res.v1;
}
lean_dec(v_origAllocId_1429_);
lean_dec_ref(v_args_1446_);
lean_dec_ref(v_i_1444_);
if (v___y_1495_ == 0)
{
lean_object* v___y_1496_; uint8_t v___y_1497_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_1479_, v_decl_1437_, v_a_1433_);
v___y_1496_ = _res.v0;
v___y_1497_ = _res.v1;
}
lean_dec_ref(v_decl_1437_);
if (v___y_1497_ == 0)
{
lean_object* v___x_1498_; lean_object* v___y_1499_; uint8_t v___y_1500_; 
lean_dec(v___y_1496_);
v___x_1498_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_isSharedId_1430_, v___x_1498_, v_currentRetType_1431_, v___y_1492_, v___y_1494_);
v___y_1499_ = _res.v0;
v___y_1500_ = _res.v1;
}
if (v___y_1500_ == 0)
{
lean_object* v___x_1502_; 
if (v_isShared_1469_ == 0)
{
lean_ctor_set_tag(v___x_1468_, 2);
lean_ctor_set(v___x_1468_, 1, v___y_1499_);
lean_ctor_set(v___x_1468_, 0, v___y_1489_);
v___x_1502_ = v___x_1468_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v___y_1489_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v___y_1499_);
v___x_1502_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
uint8_t v_tag_1503_; 
v_tag_1503_ = 0;
struct lean_results_1 _res = {v___x_1502_, v_tag_1503_};
return _res;
}
}
else
{
lean_dec(v___y_1489_);
lean_del_object(v___x_1468_);
struct lean_results_1 _res = {v___y_1499_, v___y_1500_};
return _res;
}
}
else
{
uint8_t v_tag_1505_; 
lean_dec(v___y_1494_);
lean_dec(v___y_1492_);
lean_dec(v___y_1489_);
lean_del_object(v___x_1468_);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
v_tag_1505_ = 1;
struct lean_results_1 _res = {v___y_1496_, v_tag_1505_};
return _res;
}
}
else
{
lean_dec(v___y_1492_);
lean_dec(v___y_1489_);
lean_del_object(v___x_1468_);
lean_dec_ref(v_decl_1437_);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
struct lean_results_1 _res = {v___y_1494_, v___y_1495_};
return _res;
}
}
else
{
lean_dec(v___y_1489_);
lean_del_object(v___x_1468_);
lean_dec_ref(v_args_1446_);
lean_dec_ref(v_i_1444_);
lean_dec_ref(v_decl_1437_);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
struct lean_results_1 _res = {v___y_1492_, v___y_1493_};
return _res;
}
}
else
{
uint8_t v_tag_1506_; 
lean_dec(v_fst_1477_);
lean_del_object(v___x_1468_);
lean_dec_ref(v_args_1446_);
lean_dec_ref(v_i_1444_);
lean_dec_ref(v_decl_1437_);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
v_tag_1506_ = 1;
struct lean_results_1 _res = {v___y_1489_, v_tag_1506_};
return _res;
}
}
else
{
uint8_t v_tag_1507_; 
lean_dec_ref(v___x_1482_);
lean_dec_ref(v___x_1480_);
lean_dec(v_fst_1477_);
lean_del_object(v___x_1468_);
lean_dec_ref(v_args_1446_);
lean_dec_ref(v_i_1444_);
lean_dec_ref(v_decl_1437_);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
v_tag_1507_ = 1;
struct lean_results_1 _res = {v___y_1484_, v_tag_1507_};
return _res;
}
}
}
else
{
uint8_t v_tag_1509_; 
lean_dec(v_snd_1474_);
lean_del_object(v___x_1468_);
lean_del_object(v___x_1448_);
lean_dec_ref(v_args_1446_);
lean_dec_ref(v_i_1444_);
lean_dec_ref(v_decl_1437_);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
v_tag_1509_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1509_};
return _res;
}
}
else
{
uint8_t v_tag_1510_; 
lean_del_object(v___x_1468_);
lean_del_object(v___x_1448_);
lean_dec_ref(v_args_1446_);
lean_dec_ref(v_i_1444_);
lean_dec_ref(v_decl_1437_);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
v_tag_1510_ = 1;
struct lean_results_1 _res = {v___y_1471_, v_tag_1510_};
return _res;
}
}
}
}
}
else
{
lean_object* v_k_1515_; lean_object* v___y_1516_; uint8_t v___y_1517_; 
lean_dec(v_value_1438_);
v_k_1515_ = lean_ctor_get(v_code_1428_, 1);
lean_inc_ref(v_k_1515_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1515_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1516_ = _res.v0;
v___y_1517_ = _res.v1;
}
if (v___y_1517_ == 0)
{
size_t v___x_1518_; size_t v___x_1519_; uint8_t v___x_1520_; 
v___x_1518_ = lean_ptr_addr(v_k_1515_);
v___x_1519_ = lean_ptr_addr(v___y_1516_);
v___x_1520_ = lean_usize_dec_eq(v___x_1518_, v___x_1519_);
if (v___x_1520_ == 0)
{
lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1528_; 
lean_inc_ref(v_decl_1437_);
v_isSharedCheck_1528_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1528_ == 0)
{
lean_object* v_unused_1529_; lean_object* v_unused_1530_; 
v_unused_1529_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1529_);
v_unused_1530_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1530_);
v___x_1522_ = v_code_1428_;
v_isShared_1523_ = v_isSharedCheck_1528_;
goto v_resetjp_1521_;
}
else
{
lean_dec(v_code_1428_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1528_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1525_; 
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 1, v___y_1516_);
v___x_1525_ = v___x_1522_;
goto v_reusejp_1524_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v_decl_1437_);
lean_ctor_set(v_reuseFailAlloc_1527_, 1, v___y_1516_);
v___x_1525_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1524_;
}
v_reusejp_1524_:
{
uint8_t v_tag_1526_; 
v_tag_1526_ = 0;
struct lean_results_1 _res = {v___x_1525_, v_tag_1526_};
return _res;
}
}
}
else
{
uint8_t v_tag_1531_; 
lean_dec(v___y_1516_);
v_tag_1531_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1531_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 2);
struct lean_results_1 _res = {v___y_1516_, v___y_1517_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_1532_; lean_object* v_k_1533_; lean_object* v_params_1534_; lean_object* v_type_1535_; lean_object* v_value_1536_; uint8_t v___x_1537_; lean_object* v___y_1538_; uint8_t v___y_1539_; 
v_decl_1532_ = lean_ctor_get(v_code_1428_, 0);
v_k_1533_ = lean_ctor_get(v_code_1428_, 1);
v_params_1534_ = lean_ctor_get(v_decl_1532_, 2);
v_type_1535_ = lean_ctor_get(v_decl_1532_, 3);
v_value_1536_ = lean_ctor_get(v_decl_1532_, 4);
v___x_1537_ = 1;
lean_inc_ref(v_type_1535_);
lean_inc(v_isSharedId_1430_);
lean_inc(v_origAllocId_1429_);
lean_inc_ref(v_value_1536_);
lean_inc(v_resetTokenId_1427_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_value_1536_, v_origAllocId_1429_, v_isSharedId_1430_, v_type_1535_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1538_ = _res.v0;
v___y_1539_ = _res.v1;
}
if (v___y_1539_ == 0)
{
lean_object* v___y_1540_; uint8_t v___y_1541_; 
lean_inc_ref(v_params_1534_);
lean_inc_ref(v_type_1535_);
lean_inc_ref(v_decl_1532_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1537_, v_decl_1532_, v_type_1535_, v_params_1534_, v___y_1538_, v_a_1433_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
lean_object* v___y_1542_; uint8_t v___y_1543_; 
lean_inc_ref(v_k_1533_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1533_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1542_ = _res.v0;
v___y_1543_ = _res.v1;
}
if (v___y_1543_ == 0)
{
size_t v___x_1544_; size_t v___x_1545_; uint8_t v___x_1546_; 
v___x_1544_ = lean_ptr_addr(v_k_1533_);
v___x_1545_ = lean_ptr_addr(v___y_1542_);
v___x_1546_ = lean_usize_dec_eq(v___x_1544_, v___x_1545_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1554_; 
v_isSharedCheck_1554_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1554_ == 0)
{
lean_object* v_unused_1555_; lean_object* v_unused_1556_; 
v_unused_1555_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1555_);
v_unused_1556_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1556_);
v___x_1548_ = v_code_1428_;
v_isShared_1549_ = v_isSharedCheck_1554_;
goto v_resetjp_1547_;
}
else
{
lean_dec(v_code_1428_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1554_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1551_; 
if (v_isShared_1549_ == 0)
{
lean_ctor_set(v___x_1548_, 1, v___y_1542_);
lean_ctor_set(v___x_1548_, 0, v___y_1540_);
v___x_1551_ = v___x_1548_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v___y_1540_);
lean_ctor_set(v_reuseFailAlloc_1553_, 1, v___y_1542_);
v___x_1551_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
uint8_t v_tag_1552_; 
v_tag_1552_ = 0;
struct lean_results_1 _res = {v___x_1551_, v_tag_1552_};
return _res;
}
}
}
else
{
size_t v___x_1557_; size_t v___x_1558_; uint8_t v___x_1559_; 
v___x_1557_ = lean_ptr_addr(v_decl_1532_);
v___x_1558_ = lean_ptr_addr(v___y_1540_);
v___x_1559_ = lean_usize_dec_eq(v___x_1557_, v___x_1558_);
if (v___x_1559_ == 0)
{
lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1567_; 
v_isSharedCheck_1567_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1567_ == 0)
{
lean_object* v_unused_1568_; lean_object* v_unused_1569_; 
v_unused_1568_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1568_);
v_unused_1569_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1569_);
v___x_1561_ = v_code_1428_;
v_isShared_1562_ = v_isSharedCheck_1567_;
goto v_resetjp_1560_;
}
else
{
lean_dec(v_code_1428_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1567_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1564_; 
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 1, v___y_1542_);
lean_ctor_set(v___x_1561_, 0, v___y_1540_);
v___x_1564_ = v___x_1561_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v___y_1540_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v___y_1542_);
v___x_1564_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
uint8_t v_tag_1565_; 
v_tag_1565_ = 0;
struct lean_results_1 _res = {v___x_1564_, v_tag_1565_};
return _res;
}
}
}
else
{
uint8_t v_tag_1570_; 
lean_dec(v___y_1542_);
lean_dec(v___y_1540_);
v_tag_1570_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1570_};
return _res;
}
}
}
else
{
lean_dec(v___y_1540_);
lean_dec_ref_known(v_code_1428_, 2);
struct lean_results_1 _res = {v___y_1542_, v___y_1543_};
return _res;
}
}
else
{
uint8_t v_tag_1571_; 
lean_dec_ref_known(v_code_1428_, 2);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
v_tag_1571_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1571_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 2);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
struct lean_results_1 _res = {v___y_1538_, v___y_1539_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1572_; lean_object* v_typeName_1573_; lean_object* v_resultType_1574_; lean_object* v_discr_1575_; lean_object* v_alts_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1600_; 
lean_dec_ref(v_currentRetType_1431_);
v_cases_1572_ = lean_ctor_get(v_code_1428_, 0);
lean_inc_ref(v_cases_1572_);
v_typeName_1573_ = lean_ctor_get(v_cases_1572_, 0);
v_resultType_1574_ = lean_ctor_get(v_cases_1572_, 1);
v_discr_1575_ = lean_ctor_get(v_cases_1572_, 2);
v_alts_1576_ = lean_ctor_get(v_cases_1572_, 3);
v_isSharedCheck_1600_ = !lean_is_exclusive(v_cases_1572_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1578_ = v_cases_1572_;
v_isShared_1579_ = v_isSharedCheck_1600_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_alts_1576_);
lean_inc(v_discr_1575_);
lean_inc(v_resultType_1574_);
lean_inc(v_typeName_1573_);
lean_dec(v_cases_1572_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1600_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1580_; lean_object* v___y_1581_; uint8_t v___y_1582_; 
v___x_1580_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1576_);
lean_inc_ref(v_resultType_1574_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(v_resetTokenId_1427_, v_origAllocId_1429_, v_isSharedId_1430_, v_resultType_1574_, v___x_1580_, v_alts_1576_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1581_ = _res.v0;
v___y_1582_ = _res.v1;
}
if (v___y_1582_ == 0)
{
size_t v___x_1583_; size_t v___x_1584_; uint8_t v___x_1585_; 
v___x_1583_ = lean_ptr_addr(v_alts_1576_);
lean_dec_ref(v_alts_1576_);
v___x_1584_ = lean_ptr_addr(v___y_1581_);
v___x_1585_ = lean_usize_dec_eq(v___x_1583_, v___x_1584_);
if (v___x_1585_ == 0)
{
lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1596_; 
v_isSharedCheck_1596_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1596_ == 0)
{
lean_object* v_unused_1597_; 
v_unused_1597_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1597_);
v___x_1587_ = v_code_1428_;
v_isShared_1588_ = v_isSharedCheck_1596_;
goto v_resetjp_1586_;
}
else
{
lean_dec(v_code_1428_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1596_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v___x_1590_; 
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 3, v___y_1581_);
v___x_1590_ = v___x_1578_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_typeName_1573_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v_resultType_1574_);
lean_ctor_set(v_reuseFailAlloc_1595_, 2, v_discr_1575_);
lean_ctor_set(v_reuseFailAlloc_1595_, 3, v___y_1581_);
v___x_1590_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
lean_object* v___x_1592_; 
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 0, v___x_1590_);
v___x_1592_ = v___x_1587_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___x_1590_);
v___x_1592_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
uint8_t v_tag_1593_; 
v_tag_1593_ = 0;
struct lean_results_1 _res = {v___x_1592_, v_tag_1593_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1598_; 
lean_dec(v___y_1581_);
lean_del_object(v___x_1578_);
lean_dec(v_discr_1575_);
lean_dec_ref(v_resultType_1574_);
lean_dec(v_typeName_1573_);
v_tag_1598_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1598_};
return _res;
}
}
else
{
uint8_t v_tag_1599_; 
lean_del_object(v___x_1578_);
lean_dec_ref(v_alts_1576_);
lean_dec(v_discr_1575_);
lean_dec_ref(v_resultType_1574_);
lean_dec(v_typeName_1573_);
lean_dec_ref_known(v_code_1428_, 1);
v_tag_1599_ = 1;
struct lean_results_1 _res = {v___y_1581_, v_tag_1599_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_1601_; lean_object* v_i_1602_; lean_object* v_y_1603_; lean_object* v_k_1604_; lean_object* v___y_1605_; uint8_t v___y_1606_; 
v_fvarId_1601_ = lean_ctor_get(v_code_1428_, 0);
v_i_1602_ = lean_ctor_get(v_code_1428_, 1);
v_y_1603_ = lean_ctor_get(v_code_1428_, 2);
v_k_1604_ = lean_ctor_get(v_code_1428_, 3);
lean_inc_ref(v_k_1604_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1604_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1605_ = _res.v0;
v___y_1606_ = _res.v1;
}
if (v___y_1606_ == 0)
{
size_t v___x_1607_; size_t v___x_1608_; uint8_t v___x_1609_; 
v___x_1607_ = lean_ptr_addr(v_k_1604_);
v___x_1608_ = lean_ptr_addr(v___y_1605_);
v___x_1609_ = lean_usize_dec_eq(v___x_1607_, v___x_1608_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1617_; 
lean_inc(v_y_1603_);
lean_inc(v_i_1602_);
lean_inc(v_fvarId_1601_);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1617_ == 0)
{
lean_object* v_unused_1618_; lean_object* v_unused_1619_; lean_object* v_unused_1620_; lean_object* v_unused_1621_; 
v_unused_1618_ = lean_ctor_get(v_code_1428_, 3);
lean_dec(v_unused_1618_);
v_unused_1619_ = lean_ctor_get(v_code_1428_, 2);
lean_dec(v_unused_1619_);
v_unused_1620_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1620_);
v_unused_1621_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1621_);
v___x_1611_ = v_code_1428_;
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
else
{
lean_dec(v_code_1428_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1614_; 
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 3, v___y_1605_);
v___x_1614_ = v___x_1611_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_fvarId_1601_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_i_1602_);
lean_ctor_set(v_reuseFailAlloc_1616_, 2, v_y_1603_);
lean_ctor_set(v_reuseFailAlloc_1616_, 3, v___y_1605_);
v___x_1614_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
uint8_t v_tag_1615_; 
v_tag_1615_ = 0;
struct lean_results_1 _res = {v___x_1614_, v_tag_1615_};
return _res;
}
}
}
else
{
uint8_t v_tag_1622_; 
lean_dec(v___y_1605_);
v_tag_1622_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1622_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 4);
struct lean_results_1 _res = {v___y_1605_, v___y_1606_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_1623_; lean_object* v_i_1624_; lean_object* v_y_1625_; lean_object* v_k_1626_; lean_object* v___y_1627_; uint8_t v___y_1628_; 
v_fvarId_1623_ = lean_ctor_get(v_code_1428_, 0);
v_i_1624_ = lean_ctor_get(v_code_1428_, 1);
v_y_1625_ = lean_ctor_get(v_code_1428_, 2);
v_k_1626_ = lean_ctor_get(v_code_1428_, 3);
lean_inc_ref(v_k_1626_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1626_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1627_ = _res.v0;
v___y_1628_ = _res.v1;
}
if (v___y_1628_ == 0)
{
size_t v___x_1629_; size_t v___x_1630_; uint8_t v___x_1631_; 
v___x_1629_ = lean_ptr_addr(v_k_1626_);
v___x_1630_ = lean_ptr_addr(v___y_1627_);
v___x_1631_ = lean_usize_dec_eq(v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1639_; 
lean_inc(v_y_1625_);
lean_inc(v_i_1624_);
lean_inc(v_fvarId_1623_);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; lean_object* v_unused_1641_; lean_object* v_unused_1642_; lean_object* v_unused_1643_; 
v_unused_1640_ = lean_ctor_get(v_code_1428_, 3);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_code_1428_, 2);
lean_dec(v_unused_1641_);
v_unused_1642_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1642_);
v_unused_1643_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1643_);
v___x_1633_ = v_code_1428_;
v_isShared_1634_ = v_isSharedCheck_1639_;
goto v_resetjp_1632_;
}
else
{
lean_dec(v_code_1428_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1639_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 3, v___y_1627_);
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_fvarId_1623_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_i_1624_);
lean_ctor_set(v_reuseFailAlloc_1638_, 2, v_y_1625_);
lean_ctor_set(v_reuseFailAlloc_1638_, 3, v___y_1627_);
v___x_1636_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
uint8_t v_tag_1637_; 
v_tag_1637_ = 0;
struct lean_results_1 _res = {v___x_1636_, v_tag_1637_};
return _res;
}
}
}
else
{
uint8_t v_tag_1644_; 
lean_dec(v___y_1627_);
v_tag_1644_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1644_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 4);
struct lean_results_1 _res = {v___y_1627_, v___y_1628_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_1645_; lean_object* v_i_1646_; lean_object* v_offset_1647_; lean_object* v_y_1648_; lean_object* v_ty_1649_; lean_object* v_k_1650_; lean_object* v___y_1651_; uint8_t v___y_1652_; 
v_fvarId_1645_ = lean_ctor_get(v_code_1428_, 0);
v_i_1646_ = lean_ctor_get(v_code_1428_, 1);
v_offset_1647_ = lean_ctor_get(v_code_1428_, 2);
v_y_1648_ = lean_ctor_get(v_code_1428_, 3);
v_ty_1649_ = lean_ctor_get(v_code_1428_, 4);
v_k_1650_ = lean_ctor_get(v_code_1428_, 5);
lean_inc_ref(v_k_1650_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1650_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1651_ = _res.v0;
v___y_1652_ = _res.v1;
}
if (v___y_1652_ == 0)
{
size_t v___x_1653_; size_t v___x_1654_; uint8_t v___x_1655_; 
v___x_1653_ = lean_ptr_addr(v_k_1650_);
v___x_1654_ = lean_ptr_addr(v___y_1651_);
v___x_1655_ = lean_usize_dec_eq(v___x_1653_, v___x_1654_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1663_; 
lean_inc_ref(v_ty_1649_);
lean_inc(v_y_1648_);
lean_inc(v_offset_1647_);
lean_inc(v_i_1646_);
lean_inc(v_fvarId_1645_);
v_isSharedCheck_1663_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1663_ == 0)
{
lean_object* v_unused_1664_; lean_object* v_unused_1665_; lean_object* v_unused_1666_; lean_object* v_unused_1667_; lean_object* v_unused_1668_; lean_object* v_unused_1669_; 
v_unused_1664_ = lean_ctor_get(v_code_1428_, 5);
lean_dec(v_unused_1664_);
v_unused_1665_ = lean_ctor_get(v_code_1428_, 4);
lean_dec(v_unused_1665_);
v_unused_1666_ = lean_ctor_get(v_code_1428_, 3);
lean_dec(v_unused_1666_);
v_unused_1667_ = lean_ctor_get(v_code_1428_, 2);
lean_dec(v_unused_1667_);
v_unused_1668_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1668_);
v_unused_1669_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1669_);
v___x_1657_ = v_code_1428_;
v_isShared_1658_ = v_isSharedCheck_1663_;
goto v_resetjp_1656_;
}
else
{
lean_dec(v_code_1428_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1663_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
lean_object* v___x_1660_; 
if (v_isShared_1658_ == 0)
{
lean_ctor_set(v___x_1657_, 5, v___y_1651_);
v___x_1660_ = v___x_1657_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_fvarId_1645_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_i_1646_);
lean_ctor_set(v_reuseFailAlloc_1662_, 2, v_offset_1647_);
lean_ctor_set(v_reuseFailAlloc_1662_, 3, v_y_1648_);
lean_ctor_set(v_reuseFailAlloc_1662_, 4, v_ty_1649_);
lean_ctor_set(v_reuseFailAlloc_1662_, 5, v___y_1651_);
v___x_1660_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
uint8_t v_tag_1661_; 
v_tag_1661_ = 0;
struct lean_results_1 _res = {v___x_1660_, v_tag_1661_};
return _res;
}
}
}
else
{
uint8_t v_tag_1670_; 
lean_dec(v___y_1651_);
v_tag_1670_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1670_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 6);
struct lean_results_1 _res = {v___y_1651_, v___y_1652_};
return _res;
}
}
case 10:
{
lean_object* v_fvarId_1671_; lean_object* v_cidx_1672_; lean_object* v_k_1673_; lean_object* v___y_1674_; uint8_t v___y_1675_; 
v_fvarId_1671_ = lean_ctor_get(v_code_1428_, 0);
v_cidx_1672_ = lean_ctor_get(v_code_1428_, 1);
v_k_1673_ = lean_ctor_get(v_code_1428_, 2);
lean_inc_ref(v_k_1673_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1673_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1674_ = _res.v0;
v___y_1675_ = _res.v1;
}
if (v___y_1675_ == 0)
{
size_t v___x_1676_; size_t v___x_1677_; uint8_t v___x_1678_; 
v___x_1676_ = lean_ptr_addr(v_k_1673_);
v___x_1677_ = lean_ptr_addr(v___y_1674_);
v___x_1678_ = lean_usize_dec_eq(v___x_1676_, v___x_1677_);
if (v___x_1678_ == 0)
{
lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1686_; 
lean_inc(v_cidx_1672_);
lean_inc(v_fvarId_1671_);
v_isSharedCheck_1686_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1686_ == 0)
{
lean_object* v_unused_1687_; lean_object* v_unused_1688_; lean_object* v_unused_1689_; 
v_unused_1687_ = lean_ctor_get(v_code_1428_, 2);
lean_dec(v_unused_1687_);
v_unused_1688_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1688_);
v_unused_1689_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1689_);
v___x_1680_ = v_code_1428_;
v_isShared_1681_ = v_isSharedCheck_1686_;
goto v_resetjp_1679_;
}
else
{
lean_dec(v_code_1428_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1686_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1683_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 2, v___y_1674_);
v___x_1683_ = v___x_1680_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v_fvarId_1671_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v_cidx_1672_);
lean_ctor_set(v_reuseFailAlloc_1685_, 2, v___y_1674_);
v___x_1683_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
uint8_t v_tag_1684_; 
v_tag_1684_ = 0;
struct lean_results_1 _res = {v___x_1683_, v_tag_1684_};
return _res;
}
}
}
else
{
uint8_t v_tag_1690_; 
lean_dec(v___y_1674_);
v_tag_1690_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1690_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 3);
struct lean_results_1 _res = {v___y_1674_, v___y_1675_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_1691_; lean_object* v_n_1692_; uint8_t v_check_1693_; uint8_t v_persistent_1694_; lean_object* v_k_1695_; lean_object* v___y_1696_; uint8_t v___y_1697_; 
v_fvarId_1691_ = lean_ctor_get(v_code_1428_, 0);
v_n_1692_ = lean_ctor_get(v_code_1428_, 1);
v_check_1693_ = lean_ctor_get_uint8(v_code_1428_, sizeof(void*)*3);
v_persistent_1694_ = lean_ctor_get_uint8(v_code_1428_, sizeof(void*)*3 + 1);
v_k_1695_ = lean_ctor_get(v_code_1428_, 2);
lean_inc_ref(v_k_1695_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1695_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1696_ = _res.v0;
v___y_1697_ = _res.v1;
}
if (v___y_1697_ == 0)
{
size_t v___x_1698_; size_t v___x_1699_; uint8_t v___x_1700_; 
v___x_1698_ = lean_ptr_addr(v_k_1695_);
v___x_1699_ = lean_ptr_addr(v___y_1696_);
v___x_1700_ = lean_usize_dec_eq(v___x_1698_, v___x_1699_);
if (v___x_1700_ == 0)
{
lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1708_; 
lean_inc(v_n_1692_);
lean_inc(v_fvarId_1691_);
v_isSharedCheck_1708_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1708_ == 0)
{
lean_object* v_unused_1709_; lean_object* v_unused_1710_; lean_object* v_unused_1711_; 
v_unused_1709_ = lean_ctor_get(v_code_1428_, 2);
lean_dec(v_unused_1709_);
v_unused_1710_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1710_);
v_unused_1711_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1711_);
v___x_1702_ = v_code_1428_;
v_isShared_1703_ = v_isSharedCheck_1708_;
goto v_resetjp_1701_;
}
else
{
lean_dec(v_code_1428_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1708_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1705_; 
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 2, v___y_1696_);
v___x_1705_ = v___x_1702_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_fvarId_1691_);
lean_ctor_set(v_reuseFailAlloc_1707_, 1, v_n_1692_);
lean_ctor_set(v_reuseFailAlloc_1707_, 2, v___y_1696_);
lean_ctor_set_uint8(v_reuseFailAlloc_1707_, sizeof(void*)*3, v_check_1693_);
lean_ctor_set_uint8(v_reuseFailAlloc_1707_, sizeof(void*)*3 + 1, v_persistent_1694_);
v___x_1705_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
uint8_t v_tag_1706_; 
v_tag_1706_ = 0;
struct lean_results_1 _res = {v___x_1705_, v_tag_1706_};
return _res;
}
}
}
else
{
uint8_t v_tag_1712_; 
lean_dec(v___y_1696_);
v_tag_1712_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1712_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 3);
struct lean_results_1 _res = {v___y_1696_, v___y_1697_};
return _res;
}
}
case 12:
{
lean_object* v_fvarId_1713_; lean_object* v_n_1714_; uint8_t v_check_1715_; uint8_t v_persistent_1716_; lean_object* v_objs_x3f_1717_; lean_object* v_k_1718_; uint8_t v___x_1719_; 
v_fvarId_1713_ = lean_ctor_get(v_code_1428_, 0);
v_n_1714_ = lean_ctor_get(v_code_1428_, 1);
v_check_1715_ = lean_ctor_get_uint8(v_code_1428_, sizeof(void*)*4);
v_persistent_1716_ = lean_ctor_get_uint8(v_code_1428_, sizeof(void*)*4 + 1);
v_objs_x3f_1717_ = lean_ctor_get(v_code_1428_, 2);
v_k_1718_ = lean_ctor_get(v_code_1428_, 3);
v___x_1719_ = l_Lean_instBEqFVarId_beq(v_resetTokenId_1427_, v_fvarId_1713_);
if (v___x_1719_ == 0)
{
lean_object* v___y_1720_; uint8_t v___y_1721_; 
lean_inc_ref(v_k_1718_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1718_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1720_ = _res.v0;
v___y_1721_ = _res.v1;
}
if (v___y_1721_ == 0)
{
size_t v___x_1722_; size_t v___x_1723_; uint8_t v___x_1724_; 
v___x_1722_ = lean_ptr_addr(v_k_1718_);
v___x_1723_ = lean_ptr_addr(v___y_1720_);
v___x_1724_ = lean_usize_dec_eq(v___x_1722_, v___x_1723_);
if (v___x_1724_ == 0)
{
lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1732_; 
lean_inc(v_objs_x3f_1717_);
lean_inc(v_n_1714_);
lean_inc(v_fvarId_1713_);
v_isSharedCheck_1732_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1732_ == 0)
{
lean_object* v_unused_1733_; lean_object* v_unused_1734_; lean_object* v_unused_1735_; lean_object* v_unused_1736_; 
v_unused_1733_ = lean_ctor_get(v_code_1428_, 3);
lean_dec(v_unused_1733_);
v_unused_1734_ = lean_ctor_get(v_code_1428_, 2);
lean_dec(v_unused_1734_);
v_unused_1735_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1735_);
v_unused_1736_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1736_);
v___x_1726_ = v_code_1428_;
v_isShared_1727_ = v_isSharedCheck_1732_;
goto v_resetjp_1725_;
}
else
{
lean_dec(v_code_1428_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1732_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___x_1729_; 
if (v_isShared_1727_ == 0)
{
lean_ctor_set(v___x_1726_, 3, v___y_1720_);
v___x_1729_ = v___x_1726_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_fvarId_1713_);
lean_ctor_set(v_reuseFailAlloc_1731_, 1, v_n_1714_);
lean_ctor_set(v_reuseFailAlloc_1731_, 2, v_objs_x3f_1717_);
lean_ctor_set(v_reuseFailAlloc_1731_, 3, v___y_1720_);
lean_ctor_set_uint8(v_reuseFailAlloc_1731_, sizeof(void*)*4, v_check_1715_);
lean_ctor_set_uint8(v_reuseFailAlloc_1731_, sizeof(void*)*4 + 1, v_persistent_1716_);
v___x_1729_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
uint8_t v_tag_1730_; 
v_tag_1730_ = 0;
struct lean_results_1 _res = {v___x_1729_, v_tag_1730_};
return _res;
}
}
}
else
{
uint8_t v_tag_1737_; 
lean_dec(v___y_1720_);
v_tag_1737_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1737_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 4);
struct lean_results_1 _res = {v___y_1720_, v___y_1721_};
return _res;
}
}
else
{
lean_object* v___x_1738_; uint8_t v___x_1739_; 
lean_inc_ref(v_k_1718_);
lean_inc(v_n_1714_);
lean_dec_ref_known(v_code_1428_, 4);
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
v___x_1738_ = lean_unsigned_to_nat(1u);
v___x_1739_ = lean_nat_dec_eq(v_n_1714_, v___x_1738_);
lean_dec(v_n_1714_);
if (v___x_1739_ == 0)
{
lean_object* v___x_1740_; 
lean_dec_ref(v_k_1718_);
lean_dec(v_resetTokenId_1427_);
v___x_1740_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7);
return l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(v___x_1740_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
}
else
{
lean_object* v___x_1743_; uint8_t v_tag_1744_; 
v___x_1743_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1743_, 0, v_resetTokenId_1427_);
lean_ctor_set(v___x_1743_, 1, v_k_1718_);
v_tag_1744_ = 0;
struct lean_results_1 _res = {v___x_1743_, v_tag_1744_};
return _res;
}
}
}
case 13:
{
lean_object* v_fvarId_1745_; lean_object* v_k_1746_; lean_object* v___y_1747_; uint8_t v___y_1748_; 
v_fvarId_1745_ = lean_ctor_get(v_code_1428_, 0);
v_k_1746_ = lean_ctor_get(v_code_1428_, 1);
lean_inc_ref(v_k_1746_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1746_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1747_ = _res.v0;
v___y_1748_ = _res.v1;
}
if (v___y_1748_ == 0)
{
size_t v___x_1749_; size_t v___x_1750_; uint8_t v___x_1751_; 
v___x_1749_ = lean_ptr_addr(v_k_1746_);
v___x_1750_ = lean_ptr_addr(v___y_1747_);
v___x_1751_ = lean_usize_dec_eq(v___x_1749_, v___x_1750_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1759_; 
lean_inc(v_fvarId_1745_);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; lean_object* v_unused_1761_; 
v_unused_1760_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1760_);
v_unused_1761_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1761_);
v___x_1753_ = v_code_1428_;
v_isShared_1754_ = v_isSharedCheck_1759_;
goto v_resetjp_1752_;
}
else
{
lean_dec(v_code_1428_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1759_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1756_; 
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 1, v___y_1747_);
v___x_1756_ = v___x_1753_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v_fvarId_1745_);
lean_ctor_set(v_reuseFailAlloc_1758_, 1, v___y_1747_);
v___x_1756_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
uint8_t v_tag_1757_; 
v_tag_1757_ = 0;
struct lean_results_1 _res = {v___x_1756_, v_tag_1757_};
return _res;
}
}
}
else
{
uint8_t v_tag_1762_; 
lean_dec(v___y_1747_);
v_tag_1762_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1762_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 2);
struct lean_results_1 _res = {v___y_1747_, v___y_1748_};
return _res;
}
}
case 14:
{
lean_object* v_results_1763_; lean_object* v_fn_1764_; lean_object* v_args_1765_; lean_object* v_k_1766_; lean_object* v___y_1767_; uint8_t v___y_1768_; 
v_results_1763_ = lean_ctor_get(v_code_1428_, 0);
v_fn_1764_ = lean_ctor_get(v_code_1428_, 1);
v_args_1765_ = lean_ctor_get(v_code_1428_, 2);
v_k_1766_ = lean_ctor_get(v_code_1428_, 3);
lean_inc_ref(v_k_1766_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1427_, v_k_1766_, v_origAllocId_1429_, v_isSharedId_1430_, v_currentRetType_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1767_ = _res.v0;
v___y_1768_ = _res.v1;
}
if (v___y_1768_ == 0)
{
size_t v___x_1769_; size_t v___x_1770_; uint8_t v___x_1771_; 
v___x_1769_ = lean_ptr_addr(v_k_1766_);
v___x_1770_ = lean_ptr_addr(v___y_1767_);
v___x_1771_ = lean_usize_dec_eq(v___x_1769_, v___x_1770_);
if (v___x_1771_ == 0)
{
lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1779_; 
lean_inc_ref(v_args_1765_);
lean_inc(v_fn_1764_);
lean_inc_ref(v_results_1763_);
v_isSharedCheck_1779_ = !lean_is_exclusive(v_code_1428_);
if (v_isSharedCheck_1779_ == 0)
{
lean_object* v_unused_1780_; lean_object* v_unused_1781_; lean_object* v_unused_1782_; lean_object* v_unused_1783_; 
v_unused_1780_ = lean_ctor_get(v_code_1428_, 3);
lean_dec(v_unused_1780_);
v_unused_1781_ = lean_ctor_get(v_code_1428_, 2);
lean_dec(v_unused_1781_);
v_unused_1782_ = lean_ctor_get(v_code_1428_, 1);
lean_dec(v_unused_1782_);
v_unused_1783_ = lean_ctor_get(v_code_1428_, 0);
lean_dec(v_unused_1783_);
v___x_1773_ = v_code_1428_;
v_isShared_1774_ = v_isSharedCheck_1779_;
goto v_resetjp_1772_;
}
else
{
lean_dec(v_code_1428_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1779_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1776_; 
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 3, v___y_1767_);
v___x_1776_ = v___x_1773_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v_results_1763_);
lean_ctor_set(v_reuseFailAlloc_1778_, 1, v_fn_1764_);
lean_ctor_set(v_reuseFailAlloc_1778_, 2, v_args_1765_);
lean_ctor_set(v_reuseFailAlloc_1778_, 3, v___y_1767_);
v___x_1776_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
uint8_t v_tag_1777_; 
v_tag_1777_ = 0;
struct lean_results_1 _res = {v___x_1776_, v_tag_1777_};
return _res;
}
}
}
else
{
uint8_t v_tag_1784_; 
lean_dec(v___y_1767_);
v_tag_1784_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1784_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1428_, 4);
struct lean_results_1 _res = {v___y_1767_, v___y_1768_};
return _res;
}
}
default: 
{
uint8_t v_tag_1785_; 
lean_dec_ref(v_currentRetType_1431_);
lean_dec(v_isSharedId_1430_);
lean_dec(v_origAllocId_1429_);
lean_dec(v_resetTokenId_1427_);
v_tag_1785_ = 0;
struct lean_results_1 _res = {v_code_1428_, v_tag_1785_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(lean_object* v_resetTokenId_1786_, lean_object* v_origAllocId_1787_, lean_object* v_isSharedId_1788_, lean_object* v_resultType_1789_, lean_object* v_x_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1786_, v_x_1790_, v_origAllocId_1787_, v_isSharedId_1788_, v_resultType_1789_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___boxed(lean_object* v_resetTokenId_1798_, lean_object* v_origAllocId_1799_, lean_object* v_isSharedId_1800_, lean_object* v_resultType_1801_, lean_object* v_i_1802_, lean_object* v_as_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_){
_start:
{
lean_object* v_res_1809_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(v_resetTokenId_1798_, v_origAllocId_1799_, v_isSharedId_1800_, v_resultType_1801_, v_i_1802_, v_as_1803_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_);
v_res_1809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1809_, 0, _res.v0);
}
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
return v_res_1809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___boxed(lean_object* v_resetTokenId_1810_, lean_object* v_code_1811_, lean_object* v_origAllocId_1812_, lean_object* v_isSharedId_1813_, lean_object* v_currentRetType_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v_res_1820_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_1810_, v_code_1811_, v_origAllocId_1812_, v_isSharedId_1813_, v_currentRetType_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_);
v_res_1820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1820_, 0, _res.v0);
}
lean_dec(v_a_1818_);
lean_dec_ref(v_a_1817_);
lean_dec(v_a_1816_);
lean_dec_ref(v_a_1815_);
return v_res_1820_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(lean_object* v_currentRetType_1830_, lean_object* v_ds_1831_, lean_object* v_decl_1832_, lean_object* v_nFields_1833_, lean_object* v_origAllocId_1834_, lean_object* v_k_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_){
_start:
{
lean_object* v___y_1841_; uint8_t v___y_1842_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(v_nFields_1833_, v_origAllocId_1834_, v_ds_1831_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
lean_object* v_fst_1843_; lean_object* v_snd_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1904_; 
v_fst_1843_ = lean_ctor_get(v___y_1841_, 0);
v_snd_1844_ = lean_ctor_get(v___y_1841_, 1);
v_isSharedCheck_1904_ = !lean_is_exclusive(v___y_1841_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1846_ = v___y_1841_;
v_isShared_1847_ = v_isSharedCheck_1904_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_snd_1844_);
lean_inc(v_fst_1843_);
lean_dec(v___y_1841_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1904_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___x_1848_; lean_object* v___y_1849_; uint8_t v___y_1850_; 
v___x_1848_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1848_, v_a_1837_);
v___y_1849_ = _res.v0;
v___y_1850_ = _res.v1;
}
if (v___y_1850_ == 0)
{
uint8_t v___x_1851_; lean_object* v___x_1852_; uint8_t v___x_1853_; lean_object* v___y_1854_; uint8_t v___y_1855_; 
v___x_1851_ = 1;
v___x_1852_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4);
v___x_1853_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkParam(v___x_1851_, v___y_1849_, v___x_1852_, v___x_1853_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
if (v___y_1855_ == 0)
{
lean_object* v_fvarId_1856_; lean_object* v_binderName_1857_; lean_object* v_fvarId_1858_; lean_object* v___y_1859_; uint8_t v___y_1860_; 
v_fvarId_1856_ = lean_ctor_get(v_decl_1832_, 0);
v_binderName_1857_ = lean_ctor_get(v_decl_1832_, 1);
v_fvarId_1858_ = lean_ctor_get(v___y_1854_, 0);
lean_inc_ref(v_currentRetType_1830_);
lean_inc(v_fvarId_1858_);
lean_inc(v_origAllocId_1834_);
lean_inc(v_fvarId_1856_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_fvarId_1856_, v_k_1835_, v_origAllocId_1834_, v_fvarId_1858_, v_currentRetType_1830_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1859_ = _res.v0;
v___y_1860_ = _res.v1;
}
if (v___y_1860_ == 0)
{
lean_object* v___x_1861_; lean_object* v___y_1862_; uint8_t v___y_1863_; 
v___x_1861_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
lean_inc_ref(v_currentRetType_1830_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v___y_1859_, v___x_1861_, v_currentRetType_1830_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1862_ = _res.v0;
v___y_1863_ = _res.v1;
}
if (v___y_1863_ == 0)
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___y_1867_; uint8_t v___y_1868_; 
v___x_1864_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4);
lean_inc(v_binderName_1857_);
lean_inc(v_fvarId_1856_);
v___x_1865_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1865_, 0, v_fvarId_1856_);
lean_ctor_set(v___x_1865_, 1, v_binderName_1857_);
lean_ctor_set(v___x_1865_, 2, v___x_1864_);
lean_ctor_set_uint8(v___x_1865_, sizeof(void*)*3, v___x_1853_);
v___x_1866_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__3));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1866_, v_a_1837_);
v___y_1867_ = _res.v0;
v___y_1868_ = _res.v1;
}
if (v___y_1868_ == 0)
{
lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___y_1873_; uint8_t v___y_1874_; 
v___x_1869_ = lean_unsigned_to_nat(2u);
v___x_1870_ = lean_mk_empty_array_with_capacity(v___x_1869_);
v___x_1871_ = lean_array_push(v___x_1870_, v___x_1865_);
v___x_1872_ = lean_array_push(v___x_1871_, v___y_1854_);
lean_inc_ref(v_currentRetType_1830_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFunDecl(v___x_1851_, v___y_1867_, v_currentRetType_1830_, v___x_1872_, v___y_1862_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1873_ = _res.v0;
v___y_1874_ = _res.v1;
}
if (v___y_1874_ == 0)
{
lean_object* v___x_1875_; lean_object* v___y_1876_; uint8_t v___y_1877_; 
v___x_1875_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__5));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1875_, v_a_1837_);
v___y_1876_ = _res.v0;
v___y_1877_ = _res.v1;
}
if (v___y_1877_ == 0)
{
lean_object* v___x_1878_; lean_object* v___y_1879_; uint8_t v___y_1880_; 
lean_inc(v_origAllocId_1834_);
v___x_1878_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v___x_1878_, 0, v_origAllocId_1834_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1851_, v___y_1876_, v___x_1852_, v___x_1878_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1879_ = _res.v0;
v___y_1880_ = _res.v1;
}
if (v___y_1880_ == 0)
{
lean_object* v_fvarId_1881_; lean_object* v_fvarId_1882_; lean_object* v___y_1883_; uint8_t v___y_1884_; 
v_fvarId_1881_ = lean_ctor_get(v___y_1873_, 0);
v_fvarId_1882_ = lean_ctor_get(v___y_1879_, 0);
lean_inc(v_fvarId_1882_);
lean_inc(v_fvarId_1881_);
lean_inc(v_origAllocId_1834_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(v_origAllocId_1834_, v_snd_1844_, v_fvarId_1881_, v_fvarId_1882_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
lean_object* v___y_1885_; uint8_t v___y_1886_; 
lean_inc(v_fvarId_1882_);
lean_inc(v_fvarId_1881_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(v_origAllocId_1834_, v_snd_1844_, v_fvarId_1881_, v_fvarId_1882_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
lean_dec(v_snd_1844_);
if (v___y_1886_ == 0)
{
lean_object* v___y_1887_; uint8_t v___y_1888_; 
lean_inc(v_fvarId_1882_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_fvarId_1882_, v___x_1852_, v_currentRetType_1830_, v___y_1883_, v___y_1885_);
v___y_1887_ = _res.v0;
v___y_1888_ = _res.v1;
}
if (v___y_1888_ == 0)
{
lean_object* v___x_1890_; 
if (v_isShared_1847_ == 0)
{
lean_ctor_set(v___x_1846_, 1, v___y_1887_);
lean_ctor_set(v___x_1846_, 0, v___y_1879_);
v___x_1890_ = v___x_1846_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v___y_1879_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v___y_1887_);
v___x_1890_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
lean_object* v___y_1891_; uint8_t v___y_1892_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_1851_, v_decl_1832_, v_a_1837_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
lean_dec_ref(v_decl_1832_);
if (v___y_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v___x_1894_; uint8_t v_tag_1895_; 
lean_dec(v___y_1891_);
v___x_1893_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1893_, 0, v___y_1873_);
lean_ctor_set(v___x_1893_, 1, v___x_1890_);
v___x_1894_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_1843_, v___x_1893_);
lean_dec(v_fst_1843_);
v_tag_1895_ = 0;
struct lean_results_1 _res = {v___x_1894_, v_tag_1895_};
return _res;
}
else
{
uint8_t v_tag_1896_; 
lean_dec_ref(v___x_1890_);
lean_dec(v___y_1873_);
lean_dec(v_fst_1843_);
v_tag_1896_ = 1;
struct lean_results_1 _res = {v___y_1891_, v_tag_1896_};
return _res;
}
}
}
else
{
lean_dec(v___y_1879_);
lean_dec(v___y_1873_);
lean_del_object(v___x_1846_);
lean_dec(v_fst_1843_);
lean_dec_ref(v_decl_1832_);
struct lean_results_1 _res = {v___y_1887_, v___y_1888_};
return _res;
}
}
else
{
lean_dec(v___y_1883_);
lean_dec(v___y_1879_);
lean_dec(v___y_1873_);
lean_del_object(v___x_1846_);
lean_dec(v_fst_1843_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
struct lean_results_1 _res = {v___y_1885_, v___y_1886_};
return _res;
}
}
else
{
lean_dec(v___y_1879_);
lean_dec(v___y_1873_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
struct lean_results_1 _res = {v___y_1883_, v___y_1884_};
return _res;
}
}
else
{
uint8_t v_tag_1898_; 
lean_dec(v___y_1873_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
v_tag_1898_ = 1;
struct lean_results_1 _res = {v___y_1879_, v_tag_1898_};
return _res;
}
}
else
{
uint8_t v_tag_1899_; 
lean_dec(v___y_1873_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
v_tag_1899_ = 1;
struct lean_results_1 _res = {v___y_1876_, v_tag_1899_};
return _res;
}
}
else
{
uint8_t v_tag_1900_; 
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
v_tag_1900_ = 1;
struct lean_results_1 _res = {v___y_1873_, v_tag_1900_};
return _res;
}
}
else
{
uint8_t v_tag_1901_; 
lean_dec_ref_known(v___x_1865_, 3);
lean_dec(v___y_1862_);
lean_dec(v___y_1854_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
v_tag_1901_ = 1;
struct lean_results_1 _res = {v___y_1867_, v_tag_1901_};
return _res;
}
}
else
{
lean_dec(v___y_1854_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
struct lean_results_1 _res = {v___y_1862_, v___y_1863_};
return _res;
}
}
else
{
lean_dec(v___y_1854_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
struct lean_results_1 _res = {v___y_1859_, v___y_1860_};
return _res;
}
}
else
{
uint8_t v_tag_1902_; 
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec_ref(v_k_1835_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
v_tag_1902_ = 1;
struct lean_results_1 _res = {v___y_1854_, v_tag_1902_};
return _res;
}
}
else
{
uint8_t v_tag_1903_; 
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec_ref(v_k_1835_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
v_tag_1903_ = 1;
struct lean_results_1 _res = {v___y_1849_, v_tag_1903_};
return _res;
}
}
}
else
{
uint8_t v_tag_1905_; 
lean_dec_ref(v_k_1835_);
lean_dec(v_origAllocId_1834_);
lean_dec_ref(v_decl_1832_);
lean_dec_ref(v_currentRetType_1830_);
v_tag_1905_ = 1;
struct lean_results_1 _res = {v___y_1841_, v_tag_1905_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed(lean_object* v_resultType_1906_, lean_object* v_x_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_){
_start:
{
lean_object* v_res_1913_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(v_resultType_1906_, v_x_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
v_res_1913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1913_, 0, _res.v0);
}
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
return v_res_1913_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(lean_object* v_resultType_1914_, lean_object* v_i_1915_, lean_object* v_as_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
lean_object* v___x_1922_; uint8_t v___x_1923_; 
v___x_1922_ = lean_array_get_size(v_as_1916_);
v___x_1923_ = lean_nat_dec_lt(v_i_1915_, v___x_1922_);
if (v___x_1923_ == 0)
{
uint8_t v_tag_1924_; 
lean_dec(v_i_1915_);
lean_dec_ref(v_resultType_1914_);
v_tag_1924_ = 0;
struct lean_results_1 _res = {v_as_1916_, v_tag_1924_};
return _res;
}
else
{
lean_object* v___f_1925_; lean_object* v_a_1926_; lean_object* v___y_1927_; uint8_t v___y_1928_; 
lean_inc_ref(v_resultType_1914_);
v___f_1925_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1925_, 0, v_resultType_1914_);
v_a_1926_ = lean_array_fget_borrowed(v_as_1916_, v_i_1915_);
lean_inc(v_a_1926_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_a_1926_, v___f_1925_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_);
v___y_1927_ = _res.v0;
v___y_1928_ = _res.v1;
}
if (v___y_1928_ == 0)
{
size_t v___x_1929_; size_t v___x_1930_; uint8_t v___x_1931_; 
v___x_1929_ = lean_ptr_addr(v_a_1926_);
v___x_1930_ = lean_ptr_addr(v___y_1927_);
v___x_1931_ = lean_usize_dec_eq(v___x_1929_, v___x_1930_);
if (v___x_1931_ == 0)
{
lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; 
v___x_1932_ = lean_unsigned_to_nat(1u);
v___x_1933_ = lean_nat_add(v_i_1915_, v___x_1932_);
v___x_1934_ = lean_array_fset(v_as_1916_, v_i_1915_, v___y_1927_);
lean_dec(v_i_1915_);
v_i_1915_ = v___x_1933_;
v_as_1916_ = v___x_1934_;
goto _start;
}
else
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
lean_dec(v___y_1927_);
v___x_1937_ = lean_unsigned_to_nat(1u);
v___x_1938_ = lean_nat_add(v_i_1915_, v___x_1937_);
lean_dec(v_i_1915_);
v_i_1915_ = v___x_1938_;
goto _start;
}
}
else
{
uint8_t v_tag_1941_; 
lean_dec_ref(v_as_1916_);
lean_dec(v_i_1915_);
lean_dec_ref(v_resultType_1914_);
v_tag_1941_ = 1;
struct lean_results_1 _res = {v___y_1927_, v_tag_1941_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(lean_object* v_code_1942_, lean_object* v_ds_1943_, lean_object* v_currentRetType_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v_code_1951_; lean_object* v_ds_1952_; lean_object* v_k_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; 
switch(lean_ptr_tag(v_code_1942_))
{
case 0:
{
lean_object* v_decl_1963_; lean_object* v_value_1964_; 
v_decl_1963_ = lean_ctor_get(v_code_1942_, 0);
v_value_1964_ = lean_ctor_get(v_decl_1963_, 3);
if (lean_obj_tag(v_value_1964_) == 11)
{
lean_object* v_k_1965_; lean_object* v_n_1966_; lean_object* v_var_1967_; 
lean_inc_ref(v_decl_1963_);
v_k_1965_ = lean_ctor_get(v_code_1942_, 1);
lean_inc_ref(v_k_1965_);
lean_dec_ref_known(v_code_1942_, 2);
v_n_1966_ = lean_ctor_get(v_value_1964_, 0);
lean_inc(v_n_1966_);
v_var_1967_ = lean_ctor_get(v_value_1964_, 1);
lean_inc(v_var_1967_);
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(v_currentRetType_1944_, v_ds_1943_, v_decl_1963_, v_n_1966_, v_var_1967_, v_k_1965_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_);
}
else
{
lean_object* v_k_1970_; 
v_k_1970_ = lean_ctor_get(v_code_1942_, 1);
lean_inc_ref(v_k_1970_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_1970_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
}
case 2:
{
lean_object* v_decl_1971_; lean_object* v_k_1972_; lean_object* v_params_1973_; lean_object* v_type_1974_; lean_object* v_value_1975_; uint8_t v___x_1976_; lean_object* v___x_1977_; lean_object* v___y_1978_; uint8_t v___y_1979_; 
v_decl_1971_ = lean_ctor_get(v_code_1942_, 0);
lean_inc_ref(v_decl_1971_);
v_k_1972_ = lean_ctor_get(v_code_1942_, 1);
lean_inc_ref(v_k_1972_);
lean_dec_ref_known(v_code_1942_, 2);
v_params_1973_ = lean_ctor_get(v_decl_1971_, 2);
lean_inc_ref(v_params_1973_);
v_type_1974_ = lean_ctor_get(v_decl_1971_, 3);
lean_inc_ref_n(v_type_1974_, 2);
v_value_1975_ = lean_ctor_get(v_decl_1971_, 4);
v___x_1976_ = 1;
v___x_1977_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
lean_inc_ref(v_value_1975_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_value_1975_, v___x_1977_, v_type_1974_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_);
v___y_1978_ = _res.v0;
v___y_1979_ = _res.v1;
}
if (v___y_1979_ == 0)
{
lean_object* v___y_1980_; uint8_t v___y_1981_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1976_, v_decl_1971_, v_type_1974_, v_params_1973_, v___y_1978_, v_a_1946_);
v___y_1980_ = _res.v0;
v___y_1981_ = _res.v1;
}
if (v___y_1981_ == 0)
{
lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1982_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1982_, 0, v___y_1980_);
v___x_1983_ = lean_array_push(v_ds_1943_, v___x_1982_);
v_code_1942_ = v_k_1972_;
v_ds_1943_ = v___x_1983_;
goto _start;
}
else
{
uint8_t v_tag_1986_; 
lean_dec_ref(v_k_1972_);
lean_dec_ref(v_currentRetType_1944_);
lean_dec_ref(v_ds_1943_);
v_tag_1986_ = 1;
struct lean_results_1 _res = {v___y_1980_, v_tag_1986_};
return _res;
}
}
else
{
lean_dec_ref(v_type_1974_);
lean_dec_ref(v_params_1973_);
lean_dec_ref(v_k_1972_);
lean_dec_ref(v_decl_1971_);
lean_dec_ref(v_currentRetType_1944_);
lean_dec_ref(v_ds_1943_);
struct lean_results_1 _res = {v___y_1978_, v___y_1979_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1987_; lean_object* v_typeName_1988_; lean_object* v_resultType_1989_; lean_object* v_discr_1990_; lean_object* v_alts_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2017_; 
lean_dec_ref(v_currentRetType_1944_);
v_cases_1987_ = lean_ctor_get(v_code_1942_, 0);
lean_inc_ref(v_cases_1987_);
v_typeName_1988_ = lean_ctor_get(v_cases_1987_, 0);
v_resultType_1989_ = lean_ctor_get(v_cases_1987_, 1);
v_discr_1990_ = lean_ctor_get(v_cases_1987_, 2);
v_alts_1991_ = lean_ctor_get(v_cases_1987_, 3);
v_isSharedCheck_2017_ = !lean_is_exclusive(v_cases_1987_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_1993_ = v_cases_1987_;
v_isShared_1994_ = v_isSharedCheck_2017_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_alts_1991_);
lean_inc(v_discr_1990_);
lean_inc(v_resultType_1989_);
lean_inc(v_typeName_1988_);
lean_dec(v_cases_1987_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2017_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
lean_object* v___x_1995_; lean_object* v___y_1996_; uint8_t v___y_1997_; 
v___x_1995_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1991_);
lean_inc_ref(v_resultType_1989_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(v_resultType_1989_, v___x_1995_, v_alts_1991_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_);
v___y_1996_ = _res.v0;
v___y_1997_ = _res.v1;
}
if (v___y_1997_ == 0)
{
lean_object* v___y_1999_; size_t v___x_2002_; size_t v___x_2003_; uint8_t v___x_2004_; 
v___x_2002_ = lean_ptr_addr(v_alts_1991_);
lean_dec_ref(v_alts_1991_);
v___x_2003_ = lean_ptr_addr(v___y_1996_);
v___x_2004_ = lean_usize_dec_eq(v___x_2002_, v___x_2003_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2014_; 
v_isSharedCheck_2014_ = !lean_is_exclusive(v_code_1942_);
if (v_isSharedCheck_2014_ == 0)
{
lean_object* v_unused_2015_; 
v_unused_2015_ = lean_ctor_get(v_code_1942_, 0);
lean_dec(v_unused_2015_);
v___x_2006_ = v_code_1942_;
v_isShared_2007_ = v_isSharedCheck_2014_;
goto v_resetjp_2005_;
}
else
{
lean_dec(v_code_1942_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2014_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2009_; 
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 3, v___y_1996_);
v___x_2009_ = v___x_1993_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_typeName_1988_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_resultType_1989_);
lean_ctor_set(v_reuseFailAlloc_2013_, 2, v_discr_1990_);
lean_ctor_set(v_reuseFailAlloc_2013_, 3, v___y_1996_);
v___x_2009_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
lean_object* v___x_2011_; 
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 0, v___x_2009_);
v___x_2011_ = v___x_2006_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v___x_2009_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
v___y_1999_ = v___x_2011_;
goto v___jp_1998_;
}
}
}
}
else
{
lean_dec(v___y_1996_);
lean_del_object(v___x_1993_);
lean_dec(v_discr_1990_);
lean_dec_ref(v_resultType_1989_);
lean_dec(v_typeName_1988_);
v___y_1999_ = v_code_1942_;
goto v___jp_1998_;
}
v___jp_1998_:
{
lean_object* v___x_2000_; uint8_t v_tag_2001_; 
v___x_2000_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_ds_1943_, v___y_1999_);
lean_dec_ref(v_ds_1943_);
v_tag_2001_ = 0;
struct lean_results_1 _res = {v___x_2000_, v_tag_2001_};
return _res;
}
}
else
{
uint8_t v_tag_2016_; 
lean_del_object(v___x_1993_);
lean_dec_ref(v_alts_1991_);
lean_dec(v_discr_1990_);
lean_dec_ref(v_resultType_1989_);
lean_dec(v_typeName_1988_);
lean_dec_ref_known(v_code_1942_, 1);
lean_dec_ref(v_ds_1943_);
v_tag_2016_ = 1;
struct lean_results_1 _res = {v___y_1996_, v_tag_2016_};
return _res;
}
}
}
case 7:
{
lean_object* v_k_2018_; 
v_k_2018_ = lean_ctor_get(v_code_1942_, 3);
lean_inc_ref(v_k_2018_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2018_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
case 8:
{
lean_object* v_k_2019_; 
v_k_2019_ = lean_ctor_get(v_code_1942_, 3);
lean_inc_ref(v_k_2019_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2019_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
case 9:
{
lean_object* v_k_2020_; 
v_k_2020_ = lean_ctor_get(v_code_1942_, 5);
lean_inc_ref(v_k_2020_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2020_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
case 10:
{
lean_object* v_k_2021_; 
v_k_2021_ = lean_ctor_get(v_code_1942_, 2);
lean_inc_ref(v_k_2021_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2021_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
case 11:
{
lean_object* v_k_2022_; 
v_k_2022_ = lean_ctor_get(v_code_1942_, 2);
lean_inc_ref(v_k_2022_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2022_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
case 12:
{
lean_object* v_k_2023_; 
v_k_2023_ = lean_ctor_get(v_code_1942_, 3);
lean_inc_ref(v_k_2023_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2023_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
case 13:
{
lean_object* v_k_2024_; 
v_k_2024_ = lean_ctor_get(v_code_1942_, 1);
lean_inc_ref(v_k_2024_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2024_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
case 14:
{
lean_object* v_k_2025_; 
v_k_2025_ = lean_ctor_get(v_code_1942_, 3);
lean_inc_ref(v_k_2025_);
v_code_1951_ = v_code_1942_;
v_ds_1952_ = v_ds_1943_;
v_k_1953_ = v_k_2025_;
v___y_1954_ = v_a_1945_;
v___y_1955_ = v_a_1946_;
v___y_1956_ = v_a_1947_;
v___y_1957_ = v_a_1948_;
goto v___jp_1950_;
}
default: 
{
lean_object* v___x_2026_; uint8_t v_tag_2027_; 
lean_dec_ref(v_currentRetType_1944_);
v___x_2026_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_ds_1943_, v_code_1942_);
lean_dec_ref(v_ds_1943_);
v_tag_2027_ = 0;
struct lean_results_1 _res = {v___x_2026_, v_tag_2027_};
return _res;
}
}
v___jp_1950_:
{
uint8_t v___x_1958_; lean_object* v_d_1959_; lean_object* v___x_1960_; 
v___x_1958_ = 1;
v_d_1959_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1958_, v_code_1951_);
lean_dec_ref(v_code_1951_);
v___x_1960_ = lean_array_push(v_ds_1952_, v_d_1959_);
v_code_1942_ = v_k_1953_;
v_ds_1943_ = v___x_1960_;
v_a_1945_ = v___y_1954_;
v_a_1946_ = v___y_1955_;
v_a_1947_ = v___y_1956_;
v_a_1948_ = v___y_1957_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(lean_object* v_resultType_2028_, lean_object* v_x_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_x_2029_, v___x_2035_, v_resultType_2028_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___boxed(lean_object* v_resultType_2038_, lean_object* v_i_2039_, lean_object* v_as_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_){
_start:
{
lean_object* v_res_2046_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(v_resultType_2038_, v_i_2039_, v_as_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_);
v_res_2046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2046_, 0, _res.v0);
}
lean_dec(v___y_2044_);
lean_dec_ref(v___y_2043_);
lean_dec(v___y_2042_);
lean_dec_ref(v___y_2041_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse___boxed(lean_object* v_code_2047_, lean_object* v_ds_2048_, lean_object* v_currentRetType_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_code_2047_, v_ds_2048_, v_currentRetType_2049_, v_a_2050_, v_a_2051_, v_a_2052_, v_a_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v_a_2053_);
lean_dec_ref(v_a_2052_);
lean_dec(v_a_2051_);
lean_dec_ref(v_a_2050_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___boxed(lean_object* v_currentRetType_2056_, lean_object* v_ds_2057_, lean_object* v_decl_2058_, lean_object* v_nFields_2059_, lean_object* v_origAllocId_2060_, lean_object* v_k_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_){
_start:
{
lean_object* v_res_2067_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(v_currentRetType_2056_, v_ds_2057_, v_decl_2058_, v_nFields_2059_, v_origAllocId_2060_, v_k_2061_, v_a_2062_, v_a_2063_, v_a_2064_, v_a_2065_);
v_res_2067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2067_, 0, _res.v0);
}
lean_dec(v_a_2065_);
lean_dec_ref(v_a_2064_);
lean_dec(v_a_2063_);
lean_dec_ref(v_a_2062_);
return v_res_2067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(lean_object* v_f_2068_, lean_object* v_v_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
if (lean_ptr_tag(v_v_2069_) == 0)
{
lean_object* v_code_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2087_; 
v_code_2075_ = lean_ctor_get(v_v_2069_, 0);
v_isSharedCheck_2087_ = !lean_is_exclusive(v_v_2069_);
if (v_isSharedCheck_2087_ == 0)
{
v___x_2077_ = v_v_2069_;
v_isShared_2078_ = v_isSharedCheck_2087_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_code_2075_);
lean_dec(v_v_2069_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2087_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
lean_object* v___x_2079_; 
lean_inc(v___y_2073_);
lean_inc_ref(v___y_2072_);
lean_inc(v___y_2071_);
lean_inc_ref(v___y_2070_);
v___x_2079_ = lean_apply_6(v_f_2068_, v_code_2075_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, lean_box(0));
if (lean_ptr_tag(v___x_2079_) == 0)
{
lean_object* v_a_2080_; lean_object* v___x_2082_; 
v_a_2080_ = lean_ctor_get(v___x_2079_, 0);
lean_inc(v_a_2080_);
lean_dec_ref_known(v___x_2079_, 1);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 0, v_a_2080_);
v___x_2082_ = v___x_2077_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_a_2080_);
v___x_2082_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
uint8_t v_tag_2083_; 
v_tag_2083_ = 0;
struct lean_results_1 _res = {v___x_2082_, v_tag_2083_};
return _res;
}
}
else
{
lean_object* v_a_2085_; uint8_t v_tag_2086_; 
lean_del_object(v___x_2077_);
v_a_2085_ = lean_ctor_get(v___x_2079_, 0);
lean_inc(v_a_2085_);
lean_dec_ref_known(v___x_2079_, 1);
v_tag_2086_ = 1;
struct lean_results_1 _res = {v_a_2085_, v_tag_2086_};
return _res;
}
}
}
else
{
uint8_t v_tag_2088_; 
lean_dec_ref(v_f_2068_);
v_tag_2088_ = 0;
struct lean_results_1 _res = {v_v_2069_, v_tag_2088_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg___boxed(lean_object* v_f_2089_, lean_object* v_v_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_){
_start:
{
lean_object* v_res_2096_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v_f_2089_, v_v_2090_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_);
v_res_2096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2096_, 0, _res.v0);
}
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
return v_res_2096_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(uint8_t v_pu_2097_, lean_object* v_f_2098_, lean_object* v_v_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v_f_2098_, v_v_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___boxed(lean_object* v_pu_2107_, lean_object* v_f_2108_, lean_object* v_v_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
uint8_t v_pu_boxed_2115_; lean_object* v_res_2116_; 
v_pu_boxed_2115_ = lean_unbox(v_pu_2107_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(v_pu_boxed_2115_, v_f_2108_, v_v_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v_res_2116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2116_, 0, _res.v0);
}
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
return v_res_2116_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(lean_object* v_decl_2117_, lean_object* v_x_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v_toSignature_2124_; lean_object* v_type_2125_; lean_object* v___x_2126_; 
v_toSignature_2124_ = lean_ctor_get(v_decl_2117_, 0);
lean_inc_ref(v_toSignature_2124_);
lean_dec_ref(v_decl_2117_);
v_type_2125_ = lean_ctor_get(v_toSignature_2124_, 2);
lean_inc_ref(v_type_2125_);
lean_dec_ref(v_toSignature_2124_);
v___x_2126_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
return l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_x_2118_, v___x_2126_, v_type_2125_, v___y_2119_, v___y_2120_, v___y_2121_, v___y_2122_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed(lean_object* v_decl_2129_, lean_object* v_x_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_){
_start:
{
lean_object* v_res_2136_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(v_decl_2129_, v_x_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_);
v_res_2136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2136_, 0, _res.v0);
}
lean_dec(v___y_2134_);
lean_dec_ref(v___y_2133_);
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
return v_res_2136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(lean_object* v_decl_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_){
_start:
{
lean_object* v___f_2143_; lean_object* v___y_2144_; uint8_t v___y_2145_; 
lean_inc_ref(v_decl_2137_);
v___f_2143_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2143_, 0, v_decl_2137_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_2138_);
v___y_2144_ = _res.v0;
v___y_2145_ = _res.v1;
}
if (v___y_2145_ == 0)
{
uint8_t v_resetReuse_2146_; 
v_resetReuse_2146_ = lean_ctor_get_uint8(v___y_2144_, sizeof(void*)*4 + 2);
lean_dec(v___y_2144_);
if (v_resetReuse_2146_ == 0)
{
uint8_t v_tag_2147_; 
lean_dec_ref(v___f_2143_);
v_tag_2147_ = 0;
struct lean_results_1 _res = {v_decl_2137_, v_tag_2147_};
return _res;
}
else
{
lean_object* v_toSignature_2148_; lean_object* v_value_2149_; uint8_t v_recursive_2150_; lean_object* v_inlineAttr_x3f_2151_; lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2162_; 
v_toSignature_2148_ = lean_ctor_get(v_decl_2137_, 0);
v_value_2149_ = lean_ctor_get(v_decl_2137_, 1);
v_recursive_2150_ = lean_ctor_get_uint8(v_decl_2137_, sizeof(void*)*3);
v_inlineAttr_x3f_2151_ = lean_ctor_get(v_decl_2137_, 2);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_decl_2137_);
if (v_isSharedCheck_2162_ == 0)
{
v___x_2153_ = v_decl_2137_;
v_isShared_2154_ = v_isSharedCheck_2162_;
goto v_resetjp_2152_;
}
else
{
lean_inc(v_inlineAttr_x3f_2151_);
lean_inc(v_value_2149_);
lean_inc(v_toSignature_2148_);
lean_dec(v_decl_2137_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2162_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
lean_object* v___y_2155_; uint8_t v___y_2156_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v___f_2143_, v_value_2149_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_);
v___y_2155_ = _res.v0;
v___y_2156_ = _res.v1;
}
if (v___y_2156_ == 0)
{
lean_object* v___x_2158_; 
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 1, v___y_2155_);
v___x_2158_ = v___x_2153_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v_toSignature_2148_);
lean_ctor_set(v_reuseFailAlloc_2160_, 1, v___y_2155_);
lean_ctor_set(v_reuseFailAlloc_2160_, 2, v_inlineAttr_x3f_2151_);
lean_ctor_set_uint8(v_reuseFailAlloc_2160_, sizeof(void*)*3, v_recursive_2150_);
v___x_2158_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
uint8_t v_tag_2159_; 
v_tag_2159_ = 0;
struct lean_results_1 _res = {v___x_2158_, v_tag_2159_};
return _res;
}
}
else
{
uint8_t v_tag_2161_; 
lean_del_object(v___x_2153_);
lean_dec(v_inlineAttr_x3f_2151_);
lean_dec_ref(v_toSignature_2148_);
v_tag_2161_ = 1;
struct lean_results_1 _res = {v___y_2155_, v_tag_2161_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2163_; 
lean_dec_ref(v___f_2143_);
lean_dec_ref(v_decl_2137_);
v_tag_2163_ = 1;
struct lean_results_1 _res = {v___y_2144_, v_tag_2163_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___boxed(lean_object* v_decl_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_){
_start:
{
lean_object* v_res_2170_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(v_decl_2164_, v_a_2165_, v_a_2166_, v_a_2167_, v_a_2168_);
v_res_2170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2170_, 0, _res.v0);
}
lean_dec(v_a_2168_);
lean_dec_ref(v_a_2167_);
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
return v_res_2170_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_expandResetReuse___closed__3(void){
_start:
{
lean_object* v___x_2175_; lean_object* v___x_2176_; uint8_t v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; 
v___x_2175_ = lean_unsigned_to_nat(0u);
v___x_2176_ = ((lean_object*)(l_Lean_Compiler_LCNF_expandResetReuse___closed__2));
v___x_2177_ = 2;
v___x_2178_ = ((lean_object*)(l_Lean_Compiler_LCNF_expandResetReuse___closed__1));
v___x_2179_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_2178_, v___x_2177_, v___x_2176_, v___x_2175_);
return v___x_2179_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_expandResetReuse(void){
_start:
{
lean_object* v___x_2180_; 
v___x_2180_ = lean_obj_once(&l_Lean_Compiler_LCNF_expandResetReuse___closed__3, &l_Lean_Compiler_LCNF_expandResetReuse___closed__3_once, _init_l_Lean_Compiler_LCNF_expandResetReuse___closed__3);
return v___x_2180_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2236_ = lean_unsigned_to_nat(2743268278u);
v___x_2237_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2238_ = l_Lean_Name_num___override(v___x_2237_, v___x_2236_);
return v___x_2238_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; 
v___x_2240_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2241_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_2242_ = l_Lean_Name_str___override(v___x_2241_, v___x_2240_);
return v___x_2242_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2244_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2245_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_2246_ = l_Lean_Name_str___override(v___x_2245_, v___x_2244_);
return v___x_2246_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2247_ = lean_unsigned_to_nat(2u);
v___x_2248_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_2249_ = l_Lean_Name_num___override(v___x_2248_, v___x_2247_);
return v___x_2249_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2251_; uint8_t v___x_2252_; lean_object* v___x_2253_; 
v___x_2251_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_2252_ = 1;
v___x_2253_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_2251_, v___x_2252_, v___x_2253_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2____boxed(lean_object* v_a_2256_){
_start:
{
lean_object* v_res_2257_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_();
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
return v_res_2257_;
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
