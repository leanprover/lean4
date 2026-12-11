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
lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2_value;
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__3;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.partitionSelfSets"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "reuseFailAlloc"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 58, 180, 100, 190, 122, 70, 27)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "assertion violation: n == 1 -- n must be one since `resetToken := reset ...`\n      "};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "_private.Lean.Compiler.LCNF.ExpandResetReuse.0.Lean.Compiler.LCNF.processResetCont"};
static const lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(lean_object* v_msg_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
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
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___f_42_; lean_object* v___x_3988__overap_43_; lean_object* v___x_44_; 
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
v___x_3988__overap_43_ = lean_panic_fn_borrowed(v___f_42_, v_msg_5_);
lean_dec_ref(v___f_42_);
lean_inc(v___y_9_);
lean_inc_ref(v___y_8_);
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
v___x_44_ = lean_apply_5(v___x_3988__overap_43_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, lean_box(0));
return v___x_44_;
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
v_res_57_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(v_msg_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(lean_object* v_fst_58_, lean_object* v_snd_59_, lean_object* v_fst_60_, lean_object* v_x_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_67_, 0, v_fst_58_);
lean_ctor_set(v___x_67_, 1, v_snd_59_);
v___x_68_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_68_, 0, v_fst_60_);
lean_ctor_set(v___x_68_, 1, v___x_67_);
v___x_69_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
v___x_70_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0___boxed(lean_object* v_fst_71_, lean_object* v_snd_72_, lean_object* v_fst_73_, lean_object* v_x_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_71_, v_snd_72_, v_fst_73_, v_x_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(lean_object* v_targetId_91_, lean_object* v_a_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v___y_99_; lean_object* v_snd_119_; lean_object* v_fst_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_1213_; 
v_snd_119_ = lean_ctor_get(v_a_92_, 1);
v_fst_120_ = lean_ctor_get(v_a_92_, 0);
v_isSharedCheck_1213_ = !lean_is_exclusive(v_a_92_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_122_ = v_a_92_;
v_isShared_123_ = v_isSharedCheck_1213_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_snd_119_);
lean_inc(v_fst_120_);
lean_dec(v_a_92_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_1213_;
goto v_resetjp_121_;
}
v___jp_98_:
{
if (lean_obj_tag(v___y_99_) == 0)
{
lean_object* v_a_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_110_; 
v_a_100_ = lean_ctor_get(v___y_99_, 0);
v_isSharedCheck_110_ = !lean_is_exclusive(v___y_99_);
if (v_isSharedCheck_110_ == 0)
{
v___x_102_ = v___y_99_;
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_a_100_);
lean_dec(v___y_99_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
if (lean_obj_tag(v_a_100_) == 0)
{
lean_object* v_a_104_; lean_object* v___x_106_; 
v_a_104_ = lean_ctor_get(v_a_100_, 0);
lean_inc(v_a_104_);
lean_dec_ref_known(v_a_100_, 1);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 0, v_a_104_);
v___x_106_ = v___x_102_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_a_104_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
else
{
lean_object* v_a_108_; 
lean_del_object(v___x_102_);
v_a_108_ = lean_ctor_get(v_a_100_, 0);
lean_inc(v_a_108_);
lean_dec_ref_known(v_a_100_, 1);
v_a_92_ = v_a_108_;
goto _start;
}
}
}
else
{
lean_object* v_a_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_118_; 
v_a_111_ = lean_ctor_get(v___y_99_, 0);
v_isSharedCheck_118_ = !lean_is_exclusive(v___y_99_);
if (v_isSharedCheck_118_ == 0)
{
v___x_113_ = v___y_99_;
v_isShared_114_ = v_isSharedCheck_118_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_a_111_);
lean_dec(v___y_99_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_118_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___x_116_; 
if (v_isShared_114_ == 0)
{
v___x_116_ = v___x_113_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_a_111_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
return v___x_116_;
}
}
}
}
v_resetjp_121_:
{
lean_object* v_fst_124_; lean_object* v_snd_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_1212_; 
v_fst_124_ = lean_ctor_get(v_snd_119_, 0);
v_snd_125_ = lean_ctor_get(v_snd_119_, 1);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_snd_119_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_127_ = v_snd_119_;
v_isShared_128_ = v_isSharedCheck_1212_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_snd_125_);
lean_inc(v_fst_124_);
lean_dec(v_snd_119_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_1212_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_137_ = lean_unsigned_to_nat(2u);
v___x_138_ = lean_array_get_size(v_fst_120_);
v___x_139_ = lean_nat_dec_le(v___x_137_, v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v___x_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_140_, 0, v_fst_124_);
lean_ctor_set(v___x_140_, 1, v_snd_125_);
v___x_141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_141_, 0, v_fst_120_);
lean_ctor_set(v___x_141_, 1, v___x_140_);
v___x_142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
return v___x_142_;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_143_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0);
v___x_144_ = lean_unsigned_to_nat(1u);
v___x_145_ = lean_nat_sub(v___x_138_, v___x_144_);
v___x_146_ = lean_array_get(v___x_143_, v_fst_120_, v___x_145_);
lean_dec(v___x_145_);
switch(lean_obj_tag(v___x_146_))
{
case 0:
{
lean_object* v_decl_147_; lean_object* v_value_148_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_decl_147_ = lean_ctor_get(v___x_146_, 0);
lean_inc_ref(v_decl_147_);
v_value_148_ = lean_ctor_get(v_decl_147_, 3);
lean_inc(v_value_148_);
switch(lean_obj_tag(v_value_148_))
{
case 0:
{
lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_175_; 
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_175_ == 0)
{
lean_object* v_unused_176_; 
v_unused_176_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_176_);
v___x_150_ = v___x_146_;
v_isShared_151_ = v_isSharedCheck_175_;
goto v_resetjp_149_;
}
else
{
lean_dec(v___x_146_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_175_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_fvarId_152_; lean_object* v_binderName_153_; lean_object* v_type_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_173_; 
v_fvarId_152_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_153_ = lean_ctor_get(v_decl_147_, 1);
v_type_154_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_173_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_173_ == 0)
{
lean_object* v_unused_174_; 
v_unused_174_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_174_);
v___x_156_ = v_decl_147_;
v_isShared_157_ = v_isSharedCheck_173_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_type_154_);
lean_inc(v_binderName_153_);
lean_inc(v_fvarId_152_);
lean_dec(v_decl_147_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_173_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v_value_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_172_; 
v_value_158_ = lean_ctor_get(v_value_148_, 0);
v_isSharedCheck_172_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_172_ == 0)
{
v___x_160_ = v_value_148_;
v_isShared_161_ = v_isSharedCheck_172_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_value_158_);
lean_dec(v_value_148_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_172_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
lean_object* v___x_163_; 
if (v_isShared_161_ == 0)
{
v___x_163_ = v___x_160_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v_value_158_);
v___x_163_ = v_reuseFailAlloc_171_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
lean_object* v___x_165_; 
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 3, v___x_163_);
v___x_165_ = v___x_156_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_fvarId_152_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_binderName_153_);
lean_ctor_set(v_reuseFailAlloc_170_, 2, v_type_154_);
lean_ctor_set(v_reuseFailAlloc_170_, 3, v___x_163_);
v___x_165_ = v_reuseFailAlloc_170_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
lean_object* v___x_167_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 0, v___x_165_);
v___x_167_ = v___x_150_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v___x_165_);
v___x_167_ = v_reuseFailAlloc_169_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
lean_object* v___x_168_; 
v___x_168_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_167_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_167_);
v___y_99_ = v___x_168_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 1:
{
lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_196_; 
v_isSharedCheck_196_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; 
v_unused_197_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_197_);
v___x_178_ = v___x_146_;
v_isShared_179_ = v_isSharedCheck_196_;
goto v_resetjp_177_;
}
else
{
lean_dec(v___x_146_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_196_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v_fvarId_180_; lean_object* v_binderName_181_; lean_object* v_type_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_194_; 
v_fvarId_180_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_181_ = lean_ctor_get(v_decl_147_, 1);
v_type_182_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_194_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_194_ == 0)
{
lean_object* v_unused_195_; 
v_unused_195_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_195_);
v___x_184_ = v_decl_147_;
v_isShared_185_ = v_isSharedCheck_194_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_type_182_);
lean_inc(v_binderName_181_);
lean_inc(v_fvarId_180_);
lean_dec(v_decl_147_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_194_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v___x_188_; 
v___x_186_ = lean_box(1);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 3, v___x_186_);
v___x_188_ = v___x_184_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_fvarId_180_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_binderName_181_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_type_182_);
lean_ctor_set(v_reuseFailAlloc_193_, 3, v___x_186_);
v___x_188_ = v_reuseFailAlloc_193_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___x_190_; 
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 0, v___x_188_);
v___x_190_ = v___x_178_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_188_);
v___x_190_ = v_reuseFailAlloc_192_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_191_; 
v___x_191_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_190_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_190_);
v___y_99_ = v___x_191_;
goto v___jp_98_;
}
}
}
}
}
case 2:
{
lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_226_; 
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; 
v_unused_227_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_227_);
v___x_199_ = v___x_146_;
v_isShared_200_ = v_isSharedCheck_226_;
goto v_resetjp_198_;
}
else
{
lean_dec(v___x_146_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_226_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v_fvarId_201_; lean_object* v_binderName_202_; lean_object* v_type_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_224_; 
v_fvarId_201_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_202_ = lean_ctor_get(v_decl_147_, 1);
v_type_203_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_224_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; 
v_unused_225_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_225_);
v___x_205_ = v_decl_147_;
v_isShared_206_ = v_isSharedCheck_224_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_type_203_);
lean_inc(v_binderName_202_);
lean_inc(v_fvarId_201_);
lean_dec(v_decl_147_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_224_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v_typeName_207_; lean_object* v_idx_208_; lean_object* v_struct_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_223_; 
v_typeName_207_ = lean_ctor_get(v_value_148_, 0);
v_idx_208_ = lean_ctor_get(v_value_148_, 1);
v_struct_209_ = lean_ctor_get(v_value_148_, 2);
v_isSharedCheck_223_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_223_ == 0)
{
v___x_211_ = v_value_148_;
v_isShared_212_ = v_isSharedCheck_223_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_struct_209_);
lean_inc(v_idx_208_);
lean_inc(v_typeName_207_);
lean_dec(v_value_148_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_223_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_214_; 
if (v_isShared_212_ == 0)
{
v___x_214_ = v___x_211_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v_typeName_207_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_idx_208_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_struct_209_);
v___x_214_ = v_reuseFailAlloc_222_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_216_; 
if (v_isShared_206_ == 0)
{
lean_ctor_set(v___x_205_, 3, v___x_214_);
v___x_216_ = v___x_205_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v_fvarId_201_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_binderName_202_);
lean_ctor_set(v_reuseFailAlloc_221_, 2, v_type_203_);
lean_ctor_set(v_reuseFailAlloc_221_, 3, v___x_214_);
v___x_216_ = v_reuseFailAlloc_221_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
lean_object* v___x_218_; 
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v___x_216_);
v___x_218_ = v___x_199_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_216_);
v___x_218_ = v_reuseFailAlloc_220_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_object* v___x_219_; 
v___x_219_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_218_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_218_);
v___y_99_ = v___x_219_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 3:
{
lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_256_; 
v_isSharedCheck_256_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; 
v_unused_257_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_257_);
v___x_229_ = v___x_146_;
v_isShared_230_ = v_isSharedCheck_256_;
goto v_resetjp_228_;
}
else
{
lean_dec(v___x_146_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_256_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v_fvarId_231_; lean_object* v_binderName_232_; lean_object* v_type_233_; lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_254_; 
v_fvarId_231_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_232_ = lean_ctor_get(v_decl_147_, 1);
v_type_233_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_254_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; 
v_unused_255_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_255_);
v___x_235_ = v_decl_147_;
v_isShared_236_ = v_isSharedCheck_254_;
goto v_resetjp_234_;
}
else
{
lean_inc(v_type_233_);
lean_inc(v_binderName_232_);
lean_inc(v_fvarId_231_);
lean_dec(v_decl_147_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_254_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v_declName_237_; lean_object* v_us_238_; lean_object* v_args_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_253_; 
v_declName_237_ = lean_ctor_get(v_value_148_, 0);
v_us_238_ = lean_ctor_get(v_value_148_, 1);
v_args_239_ = lean_ctor_get(v_value_148_, 2);
v_isSharedCheck_253_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_253_ == 0)
{
v___x_241_ = v_value_148_;
v_isShared_242_ = v_isSharedCheck_253_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_args_239_);
lean_inc(v_us_238_);
lean_inc(v_declName_237_);
lean_dec(v_value_148_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_253_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_244_; 
if (v_isShared_242_ == 0)
{
v___x_244_ = v___x_241_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_declName_237_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_us_238_);
lean_ctor_set(v_reuseFailAlloc_252_, 2, v_args_239_);
v___x_244_ = v_reuseFailAlloc_252_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
lean_object* v___x_246_; 
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 3, v___x_244_);
v___x_246_ = v___x_235_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_fvarId_231_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_binderName_232_);
lean_ctor_set(v_reuseFailAlloc_251_, 2, v_type_233_);
lean_ctor_set(v_reuseFailAlloc_251_, 3, v___x_244_);
v___x_246_ = v_reuseFailAlloc_251_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_248_; 
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 0, v___x_246_);
v___x_248_ = v___x_229_;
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
v___x_249_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_248_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_248_);
v___y_99_ = v___x_249_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 4:
{
lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_285_; 
v_isSharedCheck_285_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_285_ == 0)
{
lean_object* v_unused_286_; 
v_unused_286_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_286_);
v___x_259_ = v___x_146_;
v_isShared_260_ = v_isSharedCheck_285_;
goto v_resetjp_258_;
}
else
{
lean_dec(v___x_146_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_285_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v_fvarId_261_; lean_object* v_binderName_262_; lean_object* v_type_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_283_; 
v_fvarId_261_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_262_ = lean_ctor_get(v_decl_147_, 1);
v_type_263_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_283_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_283_ == 0)
{
lean_object* v_unused_284_; 
v_unused_284_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_284_);
v___x_265_ = v_decl_147_;
v_isShared_266_ = v_isSharedCheck_283_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_type_263_);
lean_inc(v_binderName_262_);
lean_inc(v_fvarId_261_);
lean_dec(v_decl_147_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_283_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v_fvarId_267_; lean_object* v_args_268_; lean_object* v___x_270_; uint8_t v_isShared_271_; uint8_t v_isSharedCheck_282_; 
v_fvarId_267_ = lean_ctor_get(v_value_148_, 0);
v_args_268_ = lean_ctor_get(v_value_148_, 1);
v_isSharedCheck_282_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_282_ == 0)
{
v___x_270_ = v_value_148_;
v_isShared_271_ = v_isSharedCheck_282_;
goto v_resetjp_269_;
}
else
{
lean_inc(v_args_268_);
lean_inc(v_fvarId_267_);
lean_dec(v_value_148_);
v___x_270_ = lean_box(0);
v_isShared_271_ = v_isSharedCheck_282_;
goto v_resetjp_269_;
}
v_resetjp_269_:
{
lean_object* v___x_273_; 
if (v_isShared_271_ == 0)
{
v___x_273_ = v___x_270_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_fvarId_267_);
lean_ctor_set(v_reuseFailAlloc_281_, 1, v_args_268_);
v___x_273_ = v_reuseFailAlloc_281_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_275_; 
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 3, v___x_273_);
v___x_275_ = v___x_265_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v_fvarId_261_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v_binderName_262_);
lean_ctor_set(v_reuseFailAlloc_280_, 2, v_type_263_);
lean_ctor_set(v_reuseFailAlloc_280_, 3, v___x_273_);
v___x_275_ = v_reuseFailAlloc_280_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
lean_object* v___x_277_; 
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 0, v___x_275_);
v___x_277_ = v___x_259_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_275_);
v___x_277_ = v_reuseFailAlloc_279_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
lean_object* v___x_278_; 
v___x_278_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_277_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_277_);
v___y_99_ = v___x_278_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 5:
{
lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_314_; 
v_isSharedCheck_314_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; 
v_unused_315_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_315_);
v___x_288_ = v___x_146_;
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
else
{
lean_dec(v___x_146_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v_fvarId_290_; lean_object* v_binderName_291_; lean_object* v_type_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_312_; 
v_fvarId_290_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_291_ = lean_ctor_get(v_decl_147_, 1);
v_type_292_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_312_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_312_ == 0)
{
lean_object* v_unused_313_; 
v_unused_313_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_313_);
v___x_294_ = v_decl_147_;
v_isShared_295_ = v_isSharedCheck_312_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_type_292_);
lean_inc(v_binderName_291_);
lean_inc(v_fvarId_290_);
lean_dec(v_decl_147_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_312_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v_i_296_; lean_object* v_args_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_311_; 
v_i_296_ = lean_ctor_get(v_value_148_, 0);
v_args_297_ = lean_ctor_get(v_value_148_, 1);
v_isSharedCheck_311_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_311_ == 0)
{
v___x_299_ = v_value_148_;
v_isShared_300_ = v_isSharedCheck_311_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_args_297_);
lean_inc(v_i_296_);
lean_dec(v_value_148_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_311_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_302_; 
if (v_isShared_300_ == 0)
{
v___x_302_ = v___x_299_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_i_296_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v_args_297_);
v___x_302_ = v_reuseFailAlloc_310_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_304_; 
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 3, v___x_302_);
v___x_304_ = v___x_294_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_fvarId_290_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_binderName_291_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v_type_292_);
lean_ctor_set(v_reuseFailAlloc_309_, 3, v___x_302_);
v___x_304_ = v_reuseFailAlloc_309_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_306_; 
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v___x_304_);
v___x_306_ = v___x_288_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_304_);
v___x_306_ = v_reuseFailAlloc_308_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
lean_object* v___x_307_; 
v___x_307_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_306_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_306_);
v___y_99_ = v___x_307_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 6:
{
lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_343_; 
v_isSharedCheck_343_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_343_ == 0)
{
lean_object* v_unused_344_; 
v_unused_344_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_344_);
v___x_317_ = v___x_146_;
v_isShared_318_ = v_isSharedCheck_343_;
goto v_resetjp_316_;
}
else
{
lean_dec(v___x_146_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_343_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v_fvarId_319_; lean_object* v_binderName_320_; lean_object* v_type_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_341_; 
v_fvarId_319_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_320_ = lean_ctor_get(v_decl_147_, 1);
v_type_321_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_341_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_341_ == 0)
{
lean_object* v_unused_342_; 
v_unused_342_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_342_);
v___x_323_ = v_decl_147_;
v_isShared_324_ = v_isSharedCheck_341_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_type_321_);
lean_inc(v_binderName_320_);
lean_inc(v_fvarId_319_);
lean_dec(v_decl_147_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_341_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v_i_325_; lean_object* v_var_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_340_; 
v_i_325_ = lean_ctor_get(v_value_148_, 0);
v_var_326_ = lean_ctor_get(v_value_148_, 1);
v_isSharedCheck_340_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_340_ == 0)
{
v___x_328_ = v_value_148_;
v_isShared_329_ = v_isSharedCheck_340_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_var_326_);
lean_inc(v_i_325_);
lean_dec(v_value_148_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_340_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_331_; 
if (v_isShared_329_ == 0)
{
v___x_331_ = v___x_328_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_i_325_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_var_326_);
v___x_331_ = v_reuseFailAlloc_339_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
lean_object* v___x_333_; 
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 3, v___x_331_);
v___x_333_ = v___x_323_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_fvarId_319_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_binderName_320_);
lean_ctor_set(v_reuseFailAlloc_338_, 2, v_type_321_);
lean_ctor_set(v_reuseFailAlloc_338_, 3, v___x_331_);
v___x_333_ = v_reuseFailAlloc_338_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_335_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v___x_333_);
v___x_335_ = v___x_317_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_333_);
v___x_335_ = v_reuseFailAlloc_337_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_336_; 
v___x_336_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_335_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_335_);
v___y_99_ = v___x_336_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 9:
{
lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_372_; 
v_isSharedCheck_372_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_372_ == 0)
{
lean_object* v_unused_373_; 
v_unused_373_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_373_);
v___x_346_ = v___x_146_;
v_isShared_347_ = v_isSharedCheck_372_;
goto v_resetjp_345_;
}
else
{
lean_dec(v___x_146_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_372_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v_fvarId_348_; lean_object* v_binderName_349_; lean_object* v_type_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_370_; 
v_fvarId_348_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_349_ = lean_ctor_get(v_decl_147_, 1);
v_type_350_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_370_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_370_ == 0)
{
lean_object* v_unused_371_; 
v_unused_371_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_371_);
v___x_352_ = v_decl_147_;
v_isShared_353_ = v_isSharedCheck_370_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_type_350_);
lean_inc(v_binderName_349_);
lean_inc(v_fvarId_348_);
lean_dec(v_decl_147_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_370_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v_fn_354_; lean_object* v_args_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_369_; 
v_fn_354_ = lean_ctor_get(v_value_148_, 0);
v_args_355_ = lean_ctor_get(v_value_148_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_369_ == 0)
{
v___x_357_ = v_value_148_;
v_isShared_358_ = v_isSharedCheck_369_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_args_355_);
lean_inc(v_fn_354_);
lean_dec(v_value_148_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_369_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_360_; 
if (v_isShared_358_ == 0)
{
v___x_360_ = v___x_357_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_fn_354_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_args_355_);
v___x_360_ = v_reuseFailAlloc_368_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
lean_object* v___x_362_; 
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 3, v___x_360_);
v___x_362_ = v___x_352_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_fvarId_348_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_binderName_349_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v_type_350_);
lean_ctor_set(v_reuseFailAlloc_367_, 3, v___x_360_);
v___x_362_ = v_reuseFailAlloc_367_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
lean_object* v___x_364_; 
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 0, v___x_362_);
v___x_364_ = v___x_346_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_362_);
v___x_364_ = v_reuseFailAlloc_366_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_365_; 
v___x_365_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_364_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_364_);
v___y_99_ = v___x_365_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 10:
{
lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_401_; 
v_isSharedCheck_401_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_401_ == 0)
{
lean_object* v_unused_402_; 
v_unused_402_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_402_);
v___x_375_ = v___x_146_;
v_isShared_376_ = v_isSharedCheck_401_;
goto v_resetjp_374_;
}
else
{
lean_dec(v___x_146_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_401_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v_fvarId_377_; lean_object* v_binderName_378_; lean_object* v_type_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_399_; 
v_fvarId_377_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_378_ = lean_ctor_get(v_decl_147_, 1);
v_type_379_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_399_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_399_ == 0)
{
lean_object* v_unused_400_; 
v_unused_400_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_400_);
v___x_381_ = v_decl_147_;
v_isShared_382_ = v_isSharedCheck_399_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_type_379_);
lean_inc(v_binderName_378_);
lean_inc(v_fvarId_377_);
lean_dec(v_decl_147_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_399_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v_fn_383_; lean_object* v_args_384_; lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_398_; 
v_fn_383_ = lean_ctor_get(v_value_148_, 0);
v_args_384_ = lean_ctor_get(v_value_148_, 1);
v_isSharedCheck_398_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_398_ == 0)
{
v___x_386_ = v_value_148_;
v_isShared_387_ = v_isSharedCheck_398_;
goto v_resetjp_385_;
}
else
{
lean_inc(v_args_384_);
lean_inc(v_fn_383_);
lean_dec(v_value_148_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_398_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v___x_389_; 
if (v_isShared_387_ == 0)
{
v___x_389_ = v___x_386_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_fn_383_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_args_384_);
v___x_389_ = v_reuseFailAlloc_397_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_391_; 
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 3, v___x_389_);
v___x_391_ = v___x_381_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_fvarId_377_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_binderName_378_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_type_379_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v___x_389_);
v___x_391_ = v_reuseFailAlloc_396_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
lean_object* v___x_393_; 
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 0, v___x_391_);
v___x_393_ = v___x_375_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_391_);
v___x_393_ = v_reuseFailAlloc_395_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_394_; 
v___x_394_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_393_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_393_);
v___y_99_ = v___x_394_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 11:
{
lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_430_; 
v_isSharedCheck_430_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; 
v_unused_431_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_431_);
v___x_404_ = v___x_146_;
v_isShared_405_ = v_isSharedCheck_430_;
goto v_resetjp_403_;
}
else
{
lean_dec(v___x_146_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_430_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v_fvarId_406_; lean_object* v_binderName_407_; lean_object* v_type_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_428_; 
v_fvarId_406_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_407_ = lean_ctor_get(v_decl_147_, 1);
v_type_408_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_428_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_428_ == 0)
{
lean_object* v_unused_429_; 
v_unused_429_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_429_);
v___x_410_ = v_decl_147_;
v_isShared_411_ = v_isSharedCheck_428_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_type_408_);
lean_inc(v_binderName_407_);
lean_inc(v_fvarId_406_);
lean_dec(v_decl_147_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_428_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v_n_412_; lean_object* v_var_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_427_; 
v_n_412_ = lean_ctor_get(v_value_148_, 0);
v_var_413_ = lean_ctor_get(v_value_148_, 1);
v_isSharedCheck_427_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_427_ == 0)
{
v___x_415_ = v_value_148_;
v_isShared_416_ = v_isSharedCheck_427_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_var_413_);
lean_inc(v_n_412_);
lean_dec(v_value_148_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_427_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_418_; 
if (v_isShared_416_ == 0)
{
v___x_418_ = v___x_415_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_n_412_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_var_413_);
v___x_418_ = v_reuseFailAlloc_426_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
lean_object* v___x_420_; 
if (v_isShared_411_ == 0)
{
lean_ctor_set(v___x_410_, 3, v___x_418_);
v___x_420_ = v___x_410_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_fvarId_406_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_binderName_407_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_type_408_);
lean_ctor_set(v_reuseFailAlloc_425_, 3, v___x_418_);
v___x_420_ = v_reuseFailAlloc_425_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v___x_422_; 
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 0, v___x_420_);
v___x_422_ = v___x_404_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_420_);
v___x_422_ = v_reuseFailAlloc_424_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
lean_object* v___x_423_; 
v___x_423_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_422_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_422_);
v___y_99_ = v___x_423_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 12:
{
lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_461_; 
v_isSharedCheck_461_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_461_ == 0)
{
lean_object* v_unused_462_; 
v_unused_462_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_462_);
v___x_433_ = v___x_146_;
v_isShared_434_ = v_isSharedCheck_461_;
goto v_resetjp_432_;
}
else
{
lean_dec(v___x_146_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_461_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v_fvarId_435_; lean_object* v_binderName_436_; lean_object* v_type_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_459_; 
v_fvarId_435_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_436_ = lean_ctor_get(v_decl_147_, 1);
v_type_437_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_459_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_459_ == 0)
{
lean_object* v_unused_460_; 
v_unused_460_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_460_);
v___x_439_ = v_decl_147_;
v_isShared_440_ = v_isSharedCheck_459_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_type_437_);
lean_inc(v_binderName_436_);
lean_inc(v_fvarId_435_);
lean_dec(v_decl_147_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_459_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v_var_441_; lean_object* v_i_442_; uint8_t v_updateHeader_443_; lean_object* v_args_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_458_; 
v_var_441_ = lean_ctor_get(v_value_148_, 0);
v_i_442_ = lean_ctor_get(v_value_148_, 1);
v_updateHeader_443_ = lean_ctor_get_uint8(v_value_148_, sizeof(void*)*3);
v_args_444_ = lean_ctor_get(v_value_148_, 2);
v_isSharedCheck_458_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_458_ == 0)
{
v___x_446_ = v_value_148_;
v_isShared_447_ = v_isSharedCheck_458_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_args_444_);
lean_inc(v_i_442_);
lean_inc(v_var_441_);
lean_dec(v_value_148_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_458_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_447_ == 0)
{
v___x_449_ = v___x_446_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(12, 3, 1);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v_var_441_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v_i_442_);
lean_ctor_set(v_reuseFailAlloc_457_, 2, v_args_444_);
lean_ctor_set_uint8(v_reuseFailAlloc_457_, sizeof(void*)*3, v_updateHeader_443_);
v___x_449_ = v_reuseFailAlloc_457_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 3, v___x_449_);
v___x_451_ = v___x_439_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_fvarId_435_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_binderName_436_);
lean_ctor_set(v_reuseFailAlloc_456_, 2, v_type_437_);
lean_ctor_set(v_reuseFailAlloc_456_, 3, v___x_449_);
v___x_451_ = v_reuseFailAlloc_456_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___x_453_; 
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 0, v___x_451_);
v___x_453_ = v___x_433_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_451_);
v___x_453_ = v_reuseFailAlloc_455_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
lean_object* v___x_454_; 
v___x_454_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_453_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_453_);
v___y_99_ = v___x_454_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 13:
{
lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_490_; 
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_490_ == 0)
{
lean_object* v_unused_491_; 
v_unused_491_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_491_);
v___x_464_ = v___x_146_;
v_isShared_465_ = v_isSharedCheck_490_;
goto v_resetjp_463_;
}
else
{
lean_dec(v___x_146_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_490_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v_fvarId_466_; lean_object* v_binderName_467_; lean_object* v_type_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_488_; 
v_fvarId_466_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_467_ = lean_ctor_get(v_decl_147_, 1);
v_type_468_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_488_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_488_ == 0)
{
lean_object* v_unused_489_; 
v_unused_489_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_489_);
v___x_470_ = v_decl_147_;
v_isShared_471_ = v_isSharedCheck_488_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_type_468_);
lean_inc(v_binderName_467_);
lean_inc(v_fvarId_466_);
lean_dec(v_decl_147_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_488_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v_ty_472_; lean_object* v_fvarId_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_487_; 
v_ty_472_ = lean_ctor_get(v_value_148_, 0);
v_fvarId_473_ = lean_ctor_get(v_value_148_, 1);
v_isSharedCheck_487_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_487_ == 0)
{
v___x_475_ = v_value_148_;
v_isShared_476_ = v_isSharedCheck_487_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_fvarId_473_);
lean_inc(v_ty_472_);
lean_dec(v_value_148_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_487_;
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
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v_ty_472_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v_fvarId_473_);
v___x_478_ = v_reuseFailAlloc_486_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
lean_object* v___x_480_; 
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 3, v___x_478_);
v___x_480_ = v___x_470_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_fvarId_466_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v_binderName_467_);
lean_ctor_set(v_reuseFailAlloc_485_, 2, v_type_468_);
lean_ctor_set(v_reuseFailAlloc_485_, 3, v___x_478_);
v___x_480_ = v_reuseFailAlloc_485_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
lean_object* v___x_482_; 
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 0, v___x_480_);
v___x_482_ = v___x_464_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v___x_480_);
v___x_482_ = v_reuseFailAlloc_484_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v___x_483_; 
v___x_483_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_482_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_482_);
v___y_99_ = v___x_483_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 14:
{
lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_518_; 
v_isSharedCheck_518_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_518_ == 0)
{
lean_object* v_unused_519_; 
v_unused_519_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_519_);
v___x_493_ = v___x_146_;
v_isShared_494_ = v_isSharedCheck_518_;
goto v_resetjp_492_;
}
else
{
lean_dec(v___x_146_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_518_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v_fvarId_495_; lean_object* v_binderName_496_; lean_object* v_type_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_516_; 
v_fvarId_495_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_496_ = lean_ctor_get(v_decl_147_, 1);
v_type_497_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_516_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_516_ == 0)
{
lean_object* v_unused_517_; 
v_unused_517_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_517_);
v___x_499_ = v_decl_147_;
v_isShared_500_ = v_isSharedCheck_516_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_type_497_);
lean_inc(v_binderName_496_);
lean_inc(v_fvarId_495_);
lean_dec(v_decl_147_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_516_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v_fvarId_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_515_; 
v_fvarId_501_ = lean_ctor_get(v_value_148_, 0);
v_isSharedCheck_515_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_515_ == 0)
{
v___x_503_ = v_value_148_;
v_isShared_504_ = v_isSharedCheck_515_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_fvarId_501_);
lean_dec(v_value_148_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_515_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_506_; 
if (v_isShared_504_ == 0)
{
v___x_506_ = v___x_503_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_fvarId_501_);
v___x_506_ = v_reuseFailAlloc_514_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
lean_object* v___x_508_; 
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 3, v___x_506_);
v___x_508_ = v___x_499_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_fvarId_495_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_binderName_496_);
lean_ctor_set(v_reuseFailAlloc_513_, 2, v_type_497_);
lean_ctor_set(v_reuseFailAlloc_513_, 3, v___x_506_);
v___x_508_ = v_reuseFailAlloc_513_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_510_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_508_);
v___x_510_ = v___x_493_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_508_);
v___x_510_ = v_reuseFailAlloc_512_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; 
v___x_511_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_510_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_510_);
v___y_99_ = v___x_511_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 15:
{
lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_546_; 
v_isSharedCheck_546_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_546_ == 0)
{
lean_object* v_unused_547_; 
v_unused_547_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_547_);
v___x_521_ = v___x_146_;
v_isShared_522_ = v_isSharedCheck_546_;
goto v_resetjp_520_;
}
else
{
lean_dec(v___x_146_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_546_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
lean_object* v_fvarId_523_; lean_object* v_binderName_524_; lean_object* v_type_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_544_; 
v_fvarId_523_ = lean_ctor_get(v_decl_147_, 0);
v_binderName_524_ = lean_ctor_get(v_decl_147_, 1);
v_type_525_ = lean_ctor_get(v_decl_147_, 2);
v_isSharedCheck_544_ = !lean_is_exclusive(v_decl_147_);
if (v_isSharedCheck_544_ == 0)
{
lean_object* v_unused_545_; 
v_unused_545_ = lean_ctor_get(v_decl_147_, 3);
lean_dec(v_unused_545_);
v___x_527_ = v_decl_147_;
v_isShared_528_ = v_isSharedCheck_544_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_type_525_);
lean_inc(v_binderName_524_);
lean_inc(v_fvarId_523_);
lean_dec(v_decl_147_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_544_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v_fvarId_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_543_; 
v_fvarId_529_ = lean_ctor_get(v_value_148_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v_value_148_);
if (v_isSharedCheck_543_ == 0)
{
v___x_531_ = v_value_148_;
v_isShared_532_ = v_isSharedCheck_543_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_fvarId_529_);
lean_dec(v_value_148_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_543_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_fvarId_529_);
v___x_534_ = v_reuseFailAlloc_542_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
lean_object* v___x_536_; 
if (v_isShared_528_ == 0)
{
lean_ctor_set(v___x_527_, 3, v___x_534_);
v___x_536_ = v___x_527_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v_fvarId_523_);
lean_ctor_set(v_reuseFailAlloc_541_, 1, v_binderName_524_);
lean_ctor_set(v_reuseFailAlloc_541_, 2, v_type_525_);
lean_ctor_set(v_reuseFailAlloc_541_, 3, v___x_534_);
v___x_536_ = v_reuseFailAlloc_541_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
lean_object* v___x_538_; 
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 0, v___x_536_);
v___x_538_ = v___x_521_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_536_);
v___x_538_ = v_reuseFailAlloc_540_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_539_; 
v___x_539_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_538_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_538_);
v___y_99_ = v___x_539_;
goto v___jp_98_;
}
}
}
}
}
}
}
default: 
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
lean_dec(v_value_148_);
lean_dec_ref(v_decl_147_);
v___x_548_ = lean_array_pop(v_fst_120_);
v___x_549_ = lean_array_push(v_fst_124_, v___x_146_);
v___x_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_550_, 0, v___x_549_);
lean_ctor_set(v___x_550_, 1, v_snd_125_);
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v___x_548_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
v_a_92_ = v___x_551_;
goto _start;
}
}
}
case 1:
{
lean_object* v_decl_553_; lean_object* v___x_555_; uint8_t v_isShared_556_; uint8_t v_isSharedCheck_561_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_decl_553_ = lean_ctor_get(v___x_146_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_561_ == 0)
{
v___x_555_ = v___x_146_;
v_isShared_556_ = v_isSharedCheck_561_;
goto v_resetjp_554_;
}
else
{
lean_inc(v_decl_553_);
lean_dec(v___x_146_);
v___x_555_ = lean_box(0);
v_isShared_556_ = v_isSharedCheck_561_;
goto v_resetjp_554_;
}
v_resetjp_554_:
{
lean_object* v___x_558_; 
if (v_isShared_556_ == 0)
{
v___x_558_ = v___x_555_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v_decl_553_);
v___x_558_ = v_reuseFailAlloc_560_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
lean_object* v___x_559_; 
v___x_559_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_558_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_558_);
v___y_99_ = v___x_559_;
goto v___jp_98_;
}
}
}
case 2:
{
lean_object* v_decl_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_570_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_decl_562_ = lean_ctor_get(v___x_146_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_570_ == 0)
{
v___x_564_ = v___x_146_;
v_isShared_565_ = v_isSharedCheck_570_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_decl_562_);
lean_dec(v___x_146_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_570_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v___x_567_; 
if (v_isShared_565_ == 0)
{
v___x_567_ = v___x_564_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_decl_562_);
v___x_567_ = v_reuseFailAlloc_569_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_568_; 
v___x_568_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_567_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_567_);
v___y_99_ = v___x_568_;
goto v___jp_98_;
}
}
}
case 3:
{
lean_object* v_fvarId_571_; lean_object* v_i_572_; lean_object* v_y_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_581_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_571_ = lean_ctor_get(v___x_146_, 0);
v_i_572_ = lean_ctor_get(v___x_146_, 1);
v_y_573_ = lean_ctor_get(v___x_146_, 2);
v_isSharedCheck_581_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_581_ == 0)
{
v___x_575_ = v___x_146_;
v_isShared_576_ = v_isSharedCheck_581_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_y_573_);
lean_inc(v_i_572_);
lean_inc(v_fvarId_571_);
lean_dec(v___x_146_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_581_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_578_; 
if (v_isShared_576_ == 0)
{
v___x_578_ = v___x_575_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v_fvarId_571_);
lean_ctor_set(v_reuseFailAlloc_580_, 1, v_i_572_);
lean_ctor_set(v_reuseFailAlloc_580_, 2, v_y_573_);
v___x_578_ = v_reuseFailAlloc_580_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_579_; 
v___x_579_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_578_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_578_);
v___y_99_ = v___x_579_;
goto v___jp_98_;
}
}
}
case 4:
{
lean_object* v_fvarId_582_; lean_object* v_i_583_; lean_object* v_y_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_592_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_582_ = lean_ctor_get(v___x_146_, 0);
v_i_583_ = lean_ctor_get(v___x_146_, 1);
v_y_584_ = lean_ctor_get(v___x_146_, 2);
v_isSharedCheck_592_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_592_ == 0)
{
v___x_586_ = v___x_146_;
v_isShared_587_ = v_isSharedCheck_592_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_y_584_);
lean_inc(v_i_583_);
lean_inc(v_fvarId_582_);
lean_dec(v___x_146_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_592_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v___x_589_; 
if (v_isShared_587_ == 0)
{
v___x_589_ = v___x_586_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_fvarId_582_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_i_583_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v_y_584_);
v___x_589_ = v_reuseFailAlloc_591_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_590_; 
v___x_590_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_589_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_589_);
v___y_99_ = v___x_590_;
goto v___jp_98_;
}
}
}
case 5:
{
lean_object* v_fvarId_593_; lean_object* v_i_594_; lean_object* v_offset_595_; lean_object* v_y_596_; lean_object* v_ty_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_605_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_593_ = lean_ctor_get(v___x_146_, 0);
v_i_594_ = lean_ctor_get(v___x_146_, 1);
v_offset_595_ = lean_ctor_get(v___x_146_, 2);
v_y_596_ = lean_ctor_get(v___x_146_, 3);
v_ty_597_ = lean_ctor_get(v___x_146_, 4);
v_isSharedCheck_605_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_605_ == 0)
{
v___x_599_ = v___x_146_;
v_isShared_600_ = v_isSharedCheck_605_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_ty_597_);
lean_inc(v_y_596_);
lean_inc(v_offset_595_);
lean_inc(v_i_594_);
lean_inc(v_fvarId_593_);
lean_dec(v___x_146_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_605_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_602_; 
if (v_isShared_600_ == 0)
{
v___x_602_ = v___x_599_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(5, 5, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v_fvarId_593_);
lean_ctor_set(v_reuseFailAlloc_604_, 1, v_i_594_);
lean_ctor_set(v_reuseFailAlloc_604_, 2, v_offset_595_);
lean_ctor_set(v_reuseFailAlloc_604_, 3, v_y_596_);
lean_ctor_set(v_reuseFailAlloc_604_, 4, v_ty_597_);
v___x_602_ = v_reuseFailAlloc_604_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; 
v___x_603_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_602_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_602_);
v___y_99_ = v___x_603_;
goto v___jp_98_;
}
}
}
case 6:
{
lean_object* v_fvarId_606_; lean_object* v_cidx_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_615_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_606_ = lean_ctor_get(v___x_146_, 0);
v_cidx_607_ = lean_ctor_get(v___x_146_, 1);
v_isSharedCheck_615_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_615_ == 0)
{
v___x_609_ = v___x_146_;
v_isShared_610_ = v_isSharedCheck_615_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_cidx_607_);
lean_inc(v_fvarId_606_);
lean_dec(v___x_146_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_615_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_612_; 
if (v_isShared_610_ == 0)
{
v___x_612_ = v___x_609_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_fvarId_606_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_cidx_607_);
v___x_612_ = v_reuseFailAlloc_614_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
lean_object* v___x_613_; 
v___x_613_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_612_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_612_);
v___y_99_ = v___x_613_;
goto v___jp_98_;
}
}
}
case 7:
{
lean_object* v_fvarId_616_; lean_object* v_n_617_; uint8_t v_check_618_; uint8_t v_persistent_619_; lean_object* v___x_620_; uint8_t v___x_621_; 
v_fvarId_616_ = lean_ctor_get(v___x_146_, 0);
v_n_617_ = lean_ctor_get(v___x_146_, 1);
v_check_618_ = lean_ctor_get_uint8(v___x_146_, sizeof(void*)*2);
v_persistent_619_ = lean_ctor_get_uint8(v___x_146_, sizeof(void*)*2 + 1);
v___x_620_ = lean_unsigned_to_nat(0u);
v___x_621_ = lean_nat_dec_lt(v___x_620_, v_n_617_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; lean_object* v___x_623_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_dec(v_snd_125_);
lean_dec(v_fst_124_);
lean_del_object(v___x_122_);
lean_dec(v_fst_120_);
v___x_622_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__4);
v___x_623_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0(v___x_622_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v___y_99_ = v___x_623_;
goto v___jp_98_;
}
else
{
lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_624_ = lean_nat_sub(v___x_138_, v___x_137_);
v___x_625_ = lean_array_get(v___x_143_, v_fst_120_, v___x_624_);
lean_dec(v___x_624_);
switch(lean_obj_tag(v___x_625_))
{
case 0:
{
lean_object* v_decl_626_; lean_object* v_value_627_; 
v_decl_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc_ref(v_decl_626_);
v_value_627_ = lean_ctor_get(v_decl_626_, 3);
lean_inc(v_value_627_);
switch(lean_obj_tag(v_value_627_))
{
case 0:
{
lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_654_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_654_ == 0)
{
lean_object* v_unused_655_; 
v_unused_655_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_655_);
v___x_629_ = v___x_625_;
v_isShared_630_ = v_isSharedCheck_654_;
goto v_resetjp_628_;
}
else
{
lean_dec(v___x_625_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_654_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v_fvarId_631_; lean_object* v_binderName_632_; lean_object* v_type_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_652_; 
v_fvarId_631_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_632_ = lean_ctor_get(v_decl_626_, 1);
v_type_633_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_652_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_652_ == 0)
{
lean_object* v_unused_653_; 
v_unused_653_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_653_);
v___x_635_ = v_decl_626_;
v_isShared_636_ = v_isSharedCheck_652_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_type_633_);
lean_inc(v_binderName_632_);
lean_inc(v_fvarId_631_);
lean_dec(v_decl_626_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_652_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v_value_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_651_; 
v_value_637_ = lean_ctor_get(v_value_627_, 0);
v_isSharedCheck_651_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_651_ == 0)
{
v___x_639_ = v_value_627_;
v_isShared_640_ = v_isSharedCheck_651_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_value_637_);
lean_dec(v_value_627_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_651_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_642_; 
if (v_isShared_640_ == 0)
{
v___x_642_ = v___x_639_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_value_637_);
v___x_642_ = v_reuseFailAlloc_650_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
lean_object* v___x_644_; 
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 3, v___x_642_);
v___x_644_ = v___x_635_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_fvarId_631_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_binderName_632_);
lean_ctor_set(v_reuseFailAlloc_649_, 2, v_type_633_);
lean_ctor_set(v_reuseFailAlloc_649_, 3, v___x_642_);
v___x_644_ = v_reuseFailAlloc_649_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_646_; 
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 0, v___x_644_);
v___x_646_ = v___x_629_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_644_);
v___x_646_ = v_reuseFailAlloc_648_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v___x_647_; 
v___x_647_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_646_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_646_);
v___y_99_ = v___x_647_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 1:
{
lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_675_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_675_ == 0)
{
lean_object* v_unused_676_; 
v_unused_676_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_676_);
v___x_657_ = v___x_625_;
v_isShared_658_ = v_isSharedCheck_675_;
goto v_resetjp_656_;
}
else
{
lean_dec(v___x_625_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_675_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v_fvarId_659_; lean_object* v_binderName_660_; lean_object* v_type_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_673_; 
v_fvarId_659_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_660_ = lean_ctor_get(v_decl_626_, 1);
v_type_661_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_673_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_673_ == 0)
{
lean_object* v_unused_674_; 
v_unused_674_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_674_);
v___x_663_ = v_decl_626_;
v_isShared_664_ = v_isSharedCheck_673_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_type_661_);
lean_inc(v_binderName_660_);
lean_inc(v_fvarId_659_);
lean_dec(v_decl_626_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_673_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_665_ = lean_box(1);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 3, v___x_665_);
v___x_667_ = v___x_663_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_fvarId_659_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_binderName_660_);
lean_ctor_set(v_reuseFailAlloc_672_, 2, v_type_661_);
lean_ctor_set(v_reuseFailAlloc_672_, 3, v___x_665_);
v___x_667_ = v_reuseFailAlloc_672_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
lean_object* v___x_669_; 
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 0, v___x_667_);
v___x_669_ = v___x_657_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v___x_667_);
v___x_669_ = v_reuseFailAlloc_671_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
lean_object* v___x_670_; 
v___x_670_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_669_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_669_);
v___y_99_ = v___x_670_;
goto v___jp_98_;
}
}
}
}
}
case 2:
{
lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_705_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_705_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_705_ == 0)
{
lean_object* v_unused_706_; 
v_unused_706_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_706_);
v___x_678_ = v___x_625_;
v_isShared_679_ = v_isSharedCheck_705_;
goto v_resetjp_677_;
}
else
{
lean_dec(v___x_625_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_705_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v_fvarId_680_; lean_object* v_binderName_681_; lean_object* v_type_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_703_; 
v_fvarId_680_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_681_ = lean_ctor_get(v_decl_626_, 1);
v_type_682_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_703_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_703_ == 0)
{
lean_object* v_unused_704_; 
v_unused_704_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_704_);
v___x_684_ = v_decl_626_;
v_isShared_685_ = v_isSharedCheck_703_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_type_682_);
lean_inc(v_binderName_681_);
lean_inc(v_fvarId_680_);
lean_dec(v_decl_626_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_703_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v_typeName_686_; lean_object* v_idx_687_; lean_object* v_struct_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_702_; 
v_typeName_686_ = lean_ctor_get(v_value_627_, 0);
v_idx_687_ = lean_ctor_get(v_value_627_, 1);
v_struct_688_ = lean_ctor_get(v_value_627_, 2);
v_isSharedCheck_702_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_702_ == 0)
{
v___x_690_ = v_value_627_;
v_isShared_691_ = v_isSharedCheck_702_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_struct_688_);
lean_inc(v_idx_687_);
lean_inc(v_typeName_686_);
lean_dec(v_value_627_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_702_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_693_; 
if (v_isShared_691_ == 0)
{
v___x_693_ = v___x_690_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_typeName_686_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_idx_687_);
lean_ctor_set(v_reuseFailAlloc_701_, 2, v_struct_688_);
v___x_693_ = v_reuseFailAlloc_701_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_695_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 3, v___x_693_);
v___x_695_ = v___x_684_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v_fvarId_680_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v_binderName_681_);
lean_ctor_set(v_reuseFailAlloc_700_, 2, v_type_682_);
lean_ctor_set(v_reuseFailAlloc_700_, 3, v___x_693_);
v___x_695_ = v_reuseFailAlloc_700_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_697_; 
if (v_isShared_679_ == 0)
{
lean_ctor_set(v___x_678_, 0, v___x_695_);
v___x_697_ = v___x_678_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_695_);
v___x_697_ = v_reuseFailAlloc_699_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; 
v___x_698_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_697_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_697_);
v___y_99_ = v___x_698_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 3:
{
lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_735_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_735_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_735_ == 0)
{
lean_object* v_unused_736_; 
v_unused_736_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_736_);
v___x_708_ = v___x_625_;
v_isShared_709_ = v_isSharedCheck_735_;
goto v_resetjp_707_;
}
else
{
lean_dec(v___x_625_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_735_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v_fvarId_710_; lean_object* v_binderName_711_; lean_object* v_type_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_733_; 
v_fvarId_710_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_711_ = lean_ctor_get(v_decl_626_, 1);
v_type_712_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_733_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_733_ == 0)
{
lean_object* v_unused_734_; 
v_unused_734_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_734_);
v___x_714_ = v_decl_626_;
v_isShared_715_ = v_isSharedCheck_733_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_type_712_);
lean_inc(v_binderName_711_);
lean_inc(v_fvarId_710_);
lean_dec(v_decl_626_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_733_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v_declName_716_; lean_object* v_us_717_; lean_object* v_args_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_732_; 
v_declName_716_ = lean_ctor_get(v_value_627_, 0);
v_us_717_ = lean_ctor_get(v_value_627_, 1);
v_args_718_ = lean_ctor_get(v_value_627_, 2);
v_isSharedCheck_732_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_732_ == 0)
{
v___x_720_ = v_value_627_;
v_isShared_721_ = v_isSharedCheck_732_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_args_718_);
lean_inc(v_us_717_);
lean_inc(v_declName_716_);
lean_dec(v_value_627_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_732_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_723_; 
if (v_isShared_721_ == 0)
{
v___x_723_ = v___x_720_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_declName_716_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_us_717_);
lean_ctor_set(v_reuseFailAlloc_731_, 2, v_args_718_);
v___x_723_ = v_reuseFailAlloc_731_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_725_; 
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 3, v___x_723_);
v___x_725_ = v___x_714_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_fvarId_710_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_binderName_711_);
lean_ctor_set(v_reuseFailAlloc_730_, 2, v_type_712_);
lean_ctor_set(v_reuseFailAlloc_730_, 3, v___x_723_);
v___x_725_ = v_reuseFailAlloc_730_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_object* v___x_727_; 
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 0, v___x_725_);
v___x_727_ = v___x_708_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_725_);
v___x_727_ = v_reuseFailAlloc_729_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
lean_object* v___x_728_; 
v___x_728_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_727_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_727_);
v___y_99_ = v___x_728_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 4:
{
lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_764_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_764_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_764_ == 0)
{
lean_object* v_unused_765_; 
v_unused_765_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_765_);
v___x_738_ = v___x_625_;
v_isShared_739_ = v_isSharedCheck_764_;
goto v_resetjp_737_;
}
else
{
lean_dec(v___x_625_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_764_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v_fvarId_740_; lean_object* v_binderName_741_; lean_object* v_type_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_762_; 
v_fvarId_740_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_741_ = lean_ctor_get(v_decl_626_, 1);
v_type_742_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_762_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_762_ == 0)
{
lean_object* v_unused_763_; 
v_unused_763_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_763_);
v___x_744_ = v_decl_626_;
v_isShared_745_ = v_isSharedCheck_762_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_type_742_);
lean_inc(v_binderName_741_);
lean_inc(v_fvarId_740_);
lean_dec(v_decl_626_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_762_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v_fvarId_746_; lean_object* v_args_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_761_; 
v_fvarId_746_ = lean_ctor_get(v_value_627_, 0);
v_args_747_ = lean_ctor_get(v_value_627_, 1);
v_isSharedCheck_761_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_761_ == 0)
{
v___x_749_ = v_value_627_;
v_isShared_750_ = v_isSharedCheck_761_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_args_747_);
lean_inc(v_fvarId_746_);
lean_dec(v_value_627_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_761_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_752_; 
if (v_isShared_750_ == 0)
{
v___x_752_ = v___x_749_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v_fvarId_746_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_args_747_);
v___x_752_ = v_reuseFailAlloc_760_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_754_; 
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 3, v___x_752_);
v___x_754_ = v___x_744_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_fvarId_740_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_binderName_741_);
lean_ctor_set(v_reuseFailAlloc_759_, 2, v_type_742_);
lean_ctor_set(v_reuseFailAlloc_759_, 3, v___x_752_);
v___x_754_ = v_reuseFailAlloc_759_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
lean_object* v___x_756_; 
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 0, v___x_754_);
v___x_756_ = v___x_738_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v___x_754_);
v___x_756_ = v_reuseFailAlloc_758_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___x_757_; 
v___x_757_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_756_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_756_);
v___y_99_ = v___x_757_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 5:
{
lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_793_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_793_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_793_ == 0)
{
lean_object* v_unused_794_; 
v_unused_794_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_794_);
v___x_767_ = v___x_625_;
v_isShared_768_ = v_isSharedCheck_793_;
goto v_resetjp_766_;
}
else
{
lean_dec(v___x_625_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_793_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v_fvarId_769_; lean_object* v_binderName_770_; lean_object* v_type_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_791_; 
v_fvarId_769_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_770_ = lean_ctor_get(v_decl_626_, 1);
v_type_771_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_791_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_791_ == 0)
{
lean_object* v_unused_792_; 
v_unused_792_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_792_);
v___x_773_ = v_decl_626_;
v_isShared_774_ = v_isSharedCheck_791_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_type_771_);
lean_inc(v_binderName_770_);
lean_inc(v_fvarId_769_);
lean_dec(v_decl_626_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_791_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v_i_775_; lean_object* v_args_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_790_; 
v_i_775_ = lean_ctor_get(v_value_627_, 0);
v_args_776_ = lean_ctor_get(v_value_627_, 1);
v_isSharedCheck_790_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_790_ == 0)
{
v___x_778_ = v_value_627_;
v_isShared_779_ = v_isSharedCheck_790_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_args_776_);
lean_inc(v_i_775_);
lean_dec(v_value_627_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_790_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_781_; 
if (v_isShared_779_ == 0)
{
v___x_781_ = v___x_778_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_i_775_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_args_776_);
v___x_781_ = v_reuseFailAlloc_789_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
lean_object* v___x_783_; 
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 3, v___x_781_);
v___x_783_ = v___x_773_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_fvarId_769_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_binderName_770_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v_type_771_);
lean_ctor_set(v_reuseFailAlloc_788_, 3, v___x_781_);
v___x_783_ = v_reuseFailAlloc_788_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_785_; 
if (v_isShared_768_ == 0)
{
lean_ctor_set(v___x_767_, 0, v___x_783_);
v___x_785_ = v___x_767_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v___x_783_);
v___x_785_ = v_reuseFailAlloc_787_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
lean_object* v___x_786_; 
v___x_786_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_785_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_785_);
v___y_99_ = v___x_786_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 6:
{
lean_object* v_fvarId_795_; lean_object* v_i_796_; lean_object* v_var_797_; uint8_t v___x_798_; 
v_fvarId_795_ = lean_ctor_get(v_decl_626_, 0);
lean_inc(v_fvarId_795_);
lean_dec_ref(v_decl_626_);
v_i_796_ = lean_ctor_get(v_value_627_, 0);
lean_inc(v_i_796_);
v_var_797_ = lean_ctor_get(v_value_627_, 1);
lean_inc(v_var_797_);
lean_dec_ref_known(v_value_627_, 2);
v___x_798_ = l_Lean_instBEqFVarId_beq(v_fvarId_795_, v_fvarId_616_);
lean_dec(v_fvarId_795_);
if (v___x_798_ == 0)
{
lean_dec(v_var_797_);
lean_dec(v_i_796_);
lean_dec_ref_known(v___x_625_, 1);
lean_dec_ref_known(v___x_146_, 2);
goto v___jp_129_;
}
else
{
uint8_t v___x_799_; 
v___x_799_ = l_Lean_instBEqFVarId_beq(v_targetId_91_, v_var_797_);
lean_dec(v_var_797_);
if (v___x_799_ == 0)
{
lean_dec(v_i_796_);
lean_dec_ref_known(v___x_625_, 1);
lean_dec_ref_known(v___x_146_, 2);
goto v___jp_129_;
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v___x_800_ = lean_box(0);
v___x_801_ = lean_array_get_borrowed(v___x_800_, v_snd_125_, v_i_796_);
if (lean_obj_tag(v___x_801_) == 0)
{
lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_821_; 
lean_inc(v_n_617_);
lean_inc(v_fvarId_616_);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_821_ == 0)
{
lean_object* v_unused_822_; lean_object* v_unused_823_; 
v_unused_822_ = lean_ctor_get(v___x_146_, 1);
lean_dec(v_unused_822_);
v_unused_823_ = lean_ctor_get(v___x_146_, 0);
lean_dec(v_unused_823_);
v___x_803_ = v___x_146_;
v_isShared_804_ = v_isSharedCheck_821_;
goto v_resetjp_802_;
}
else
{
lean_dec(v___x_146_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_821_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___y_810_; lean_object* v___x_814_; uint8_t v___x_815_; 
v___x_805_ = lean_array_pop(v_fst_120_);
v___x_806_ = lean_array_pop(v___x_805_);
lean_inc(v_fvarId_616_);
v___x_807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_807_, 0, v_fvarId_616_);
v___x_808_ = lean_array_set(v_snd_125_, v_i_796_, v___x_807_);
lean_dec(v_i_796_);
v___x_814_ = lean_array_push(v_fst_124_, v___x_625_);
v___x_815_ = lean_nat_dec_eq(v_n_617_, v___x_144_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; lean_object* v___x_818_; 
v___x_816_ = lean_nat_sub(v_n_617_, v___x_144_);
lean_dec(v_n_617_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 1, v___x_816_);
v___x_818_ = v___x_803_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(7, 2, 2);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_fvarId_616_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v___x_816_);
lean_ctor_set_uint8(v_reuseFailAlloc_820_, sizeof(void*)*2, v_check_618_);
lean_ctor_set_uint8(v_reuseFailAlloc_820_, sizeof(void*)*2 + 1, v_persistent_619_);
v___x_818_ = v_reuseFailAlloc_820_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
lean_object* v___x_819_; 
v___x_819_ = lean_array_push(v___x_814_, v___x_818_);
v___y_810_ = v___x_819_;
goto v___jp_809_;
}
}
else
{
lean_del_object(v___x_803_);
lean_dec(v_n_617_);
lean_dec(v_fvarId_616_);
v___y_810_ = v___x_814_;
goto v___jp_809_;
}
v___jp_809_:
{
lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v___y_810_);
lean_ctor_set(v___x_811_, 1, v___x_808_);
v___x_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_812_, 0, v___x_806_);
lean_ctor_set(v___x_812_, 1, v___x_811_);
v_a_92_ = v___x_812_;
goto _start;
}
}
}
else
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
lean_dec(v_i_796_);
v___x_824_ = lean_array_push(v_fst_124_, v___x_146_);
v___x_825_ = lean_array_push(v___x_824_, v___x_625_);
v___x_826_ = lean_array_pop(v_fst_120_);
v___x_827_ = lean_array_pop(v___x_826_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_825_);
lean_ctor_set(v___x_828_, 1, v_snd_125_);
v___x_829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_827_);
lean_ctor_set(v___x_829_, 1, v___x_828_);
v_a_92_ = v___x_829_;
goto _start;
}
}
}
}
case 7:
{
lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_858_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; 
v_unused_859_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_859_);
v___x_832_ = v___x_625_;
v_isShared_833_ = v_isSharedCheck_858_;
goto v_resetjp_831_;
}
else
{
lean_dec(v___x_625_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_858_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v_fvarId_834_; lean_object* v_binderName_835_; lean_object* v_type_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_856_; 
v_fvarId_834_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_835_ = lean_ctor_get(v_decl_626_, 1);
v_type_836_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_856_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; 
v_unused_857_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_857_);
v___x_838_ = v_decl_626_;
v_isShared_839_ = v_isSharedCheck_856_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_type_836_);
lean_inc(v_binderName_835_);
lean_inc(v_fvarId_834_);
lean_dec(v_decl_626_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_856_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v_i_840_; lean_object* v_var_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_855_; 
v_i_840_ = lean_ctor_get(v_value_627_, 0);
v_var_841_ = lean_ctor_get(v_value_627_, 1);
v_isSharedCheck_855_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_855_ == 0)
{
v___x_843_ = v_value_627_;
v_isShared_844_ = v_isSharedCheck_855_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_var_841_);
lean_inc(v_i_840_);
lean_dec(v_value_627_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_855_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_846_; 
if (v_isShared_844_ == 0)
{
v___x_846_ = v___x_843_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_i_840_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_var_841_);
v___x_846_ = v_reuseFailAlloc_854_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_848_; 
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 3, v___x_846_);
v___x_848_ = v___x_838_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_fvarId_834_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_binderName_835_);
lean_ctor_set(v_reuseFailAlloc_853_, 2, v_type_836_);
lean_ctor_set(v_reuseFailAlloc_853_, 3, v___x_846_);
v___x_848_ = v_reuseFailAlloc_853_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_850_; 
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 0, v___x_848_);
v___x_850_ = v___x_832_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_848_);
v___x_850_ = v_reuseFailAlloc_852_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_851_; 
v___x_851_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_850_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_850_);
v___y_99_ = v___x_851_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 8:
{
lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_888_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; 
v_unused_889_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_889_);
v___x_861_ = v___x_625_;
v_isShared_862_ = v_isSharedCheck_888_;
goto v_resetjp_860_;
}
else
{
lean_dec(v___x_625_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_888_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v_fvarId_863_; lean_object* v_binderName_864_; lean_object* v_type_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_886_; 
v_fvarId_863_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_864_ = lean_ctor_get(v_decl_626_, 1);
v_type_865_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_886_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_886_ == 0)
{
lean_object* v_unused_887_; 
v_unused_887_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_887_);
v___x_867_ = v_decl_626_;
v_isShared_868_ = v_isSharedCheck_886_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_type_865_);
lean_inc(v_binderName_864_);
lean_inc(v_fvarId_863_);
lean_dec(v_decl_626_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_886_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v_n_869_; lean_object* v_offset_870_; lean_object* v_var_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_885_; 
v_n_869_ = lean_ctor_get(v_value_627_, 0);
v_offset_870_ = lean_ctor_get(v_value_627_, 1);
v_var_871_ = lean_ctor_get(v_value_627_, 2);
v_isSharedCheck_885_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_885_ == 0)
{
v___x_873_ = v_value_627_;
v_isShared_874_ = v_isSharedCheck_885_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_var_871_);
lean_inc(v_offset_870_);
lean_inc(v_n_869_);
lean_dec(v_value_627_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_885_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___x_876_; 
if (v_isShared_874_ == 0)
{
v___x_876_ = v___x_873_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(8, 3, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v_n_869_);
lean_ctor_set(v_reuseFailAlloc_884_, 1, v_offset_870_);
lean_ctor_set(v_reuseFailAlloc_884_, 2, v_var_871_);
v___x_876_ = v_reuseFailAlloc_884_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
lean_object* v___x_878_; 
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 3, v___x_876_);
v___x_878_ = v___x_867_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_fvarId_863_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_binderName_864_);
lean_ctor_set(v_reuseFailAlloc_883_, 2, v_type_865_);
lean_ctor_set(v_reuseFailAlloc_883_, 3, v___x_876_);
v___x_878_ = v_reuseFailAlloc_883_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
lean_object* v___x_880_; 
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v___x_878_);
v___x_880_ = v___x_861_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_878_);
v___x_880_ = v_reuseFailAlloc_882_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
lean_object* v___x_881_; 
v___x_881_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_880_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_880_);
v___y_99_ = v___x_881_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 9:
{
lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_917_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_917_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_917_ == 0)
{
lean_object* v_unused_918_; 
v_unused_918_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_918_);
v___x_891_ = v___x_625_;
v_isShared_892_ = v_isSharedCheck_917_;
goto v_resetjp_890_;
}
else
{
lean_dec(v___x_625_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_917_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v_fvarId_893_; lean_object* v_binderName_894_; lean_object* v_type_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_915_; 
v_fvarId_893_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_894_ = lean_ctor_get(v_decl_626_, 1);
v_type_895_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_915_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_915_ == 0)
{
lean_object* v_unused_916_; 
v_unused_916_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_916_);
v___x_897_ = v_decl_626_;
v_isShared_898_ = v_isSharedCheck_915_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_type_895_);
lean_inc(v_binderName_894_);
lean_inc(v_fvarId_893_);
lean_dec(v_decl_626_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_915_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v_fn_899_; lean_object* v_args_900_; lean_object* v___x_902_; uint8_t v_isShared_903_; uint8_t v_isSharedCheck_914_; 
v_fn_899_ = lean_ctor_get(v_value_627_, 0);
v_args_900_ = lean_ctor_get(v_value_627_, 1);
v_isSharedCheck_914_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_914_ == 0)
{
v___x_902_ = v_value_627_;
v_isShared_903_ = v_isSharedCheck_914_;
goto v_resetjp_901_;
}
else
{
lean_inc(v_args_900_);
lean_inc(v_fn_899_);
lean_dec(v_value_627_);
v___x_902_ = lean_box(0);
v_isShared_903_ = v_isSharedCheck_914_;
goto v_resetjp_901_;
}
v_resetjp_901_:
{
lean_object* v___x_905_; 
if (v_isShared_903_ == 0)
{
v___x_905_ = v___x_902_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_fn_899_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_args_900_);
v___x_905_ = v_reuseFailAlloc_913_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
lean_object* v___x_907_; 
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 3, v___x_905_);
v___x_907_ = v___x_897_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_fvarId_893_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_binderName_894_);
lean_ctor_set(v_reuseFailAlloc_912_, 2, v_type_895_);
lean_ctor_set(v_reuseFailAlloc_912_, 3, v___x_905_);
v___x_907_ = v_reuseFailAlloc_912_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
lean_object* v___x_909_; 
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 0, v___x_907_);
v___x_909_ = v___x_891_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v___x_907_);
v___x_909_ = v_reuseFailAlloc_911_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
lean_object* v___x_910_; 
v___x_910_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_909_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_909_);
v___y_99_ = v___x_910_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 10:
{
lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_946_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_946_ == 0)
{
lean_object* v_unused_947_; 
v_unused_947_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_947_);
v___x_920_ = v___x_625_;
v_isShared_921_ = v_isSharedCheck_946_;
goto v_resetjp_919_;
}
else
{
lean_dec(v___x_625_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_946_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v_fvarId_922_; lean_object* v_binderName_923_; lean_object* v_type_924_; lean_object* v___x_926_; uint8_t v_isShared_927_; uint8_t v_isSharedCheck_944_; 
v_fvarId_922_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_923_ = lean_ctor_get(v_decl_626_, 1);
v_type_924_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_944_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_944_ == 0)
{
lean_object* v_unused_945_; 
v_unused_945_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_945_);
v___x_926_ = v_decl_626_;
v_isShared_927_ = v_isSharedCheck_944_;
goto v_resetjp_925_;
}
else
{
lean_inc(v_type_924_);
lean_inc(v_binderName_923_);
lean_inc(v_fvarId_922_);
lean_dec(v_decl_626_);
v___x_926_ = lean_box(0);
v_isShared_927_ = v_isSharedCheck_944_;
goto v_resetjp_925_;
}
v_resetjp_925_:
{
lean_object* v_fn_928_; lean_object* v_args_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_943_; 
v_fn_928_ = lean_ctor_get(v_value_627_, 0);
v_args_929_ = lean_ctor_get(v_value_627_, 1);
v_isSharedCheck_943_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_943_ == 0)
{
v___x_931_ = v_value_627_;
v_isShared_932_ = v_isSharedCheck_943_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_args_929_);
lean_inc(v_fn_928_);
lean_dec(v_value_627_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_943_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_934_; 
if (v_isShared_932_ == 0)
{
v___x_934_ = v___x_931_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v_fn_928_);
lean_ctor_set(v_reuseFailAlloc_942_, 1, v_args_929_);
v___x_934_ = v_reuseFailAlloc_942_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
lean_object* v___x_936_; 
if (v_isShared_927_ == 0)
{
lean_ctor_set(v___x_926_, 3, v___x_934_);
v___x_936_ = v___x_926_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_fvarId_922_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_binderName_923_);
lean_ctor_set(v_reuseFailAlloc_941_, 2, v_type_924_);
lean_ctor_set(v_reuseFailAlloc_941_, 3, v___x_934_);
v___x_936_ = v_reuseFailAlloc_941_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
lean_object* v___x_938_; 
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 0, v___x_936_);
v___x_938_ = v___x_920_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v___x_936_);
v___x_938_ = v_reuseFailAlloc_940_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
lean_object* v___x_939_; 
v___x_939_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_938_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_938_);
v___y_99_ = v___x_939_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 11:
{
lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_975_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_975_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_975_ == 0)
{
lean_object* v_unused_976_; 
v_unused_976_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_976_);
v___x_949_ = v___x_625_;
v_isShared_950_ = v_isSharedCheck_975_;
goto v_resetjp_948_;
}
else
{
lean_dec(v___x_625_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_975_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
lean_object* v_fvarId_951_; lean_object* v_binderName_952_; lean_object* v_type_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_973_; 
v_fvarId_951_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_952_ = lean_ctor_get(v_decl_626_, 1);
v_type_953_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_973_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_973_ == 0)
{
lean_object* v_unused_974_; 
v_unused_974_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_974_);
v___x_955_ = v_decl_626_;
v_isShared_956_ = v_isSharedCheck_973_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_type_953_);
lean_inc(v_binderName_952_);
lean_inc(v_fvarId_951_);
lean_dec(v_decl_626_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_973_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v_n_957_; lean_object* v_var_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_972_; 
v_n_957_ = lean_ctor_get(v_value_627_, 0);
v_var_958_ = lean_ctor_get(v_value_627_, 1);
v_isSharedCheck_972_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_972_ == 0)
{
v___x_960_ = v_value_627_;
v_isShared_961_ = v_isSharedCheck_972_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_var_958_);
lean_inc(v_n_957_);
lean_dec(v_value_627_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_972_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v___x_963_; 
if (v_isShared_961_ == 0)
{
v___x_963_ = v___x_960_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v_n_957_);
lean_ctor_set(v_reuseFailAlloc_971_, 1, v_var_958_);
v___x_963_ = v_reuseFailAlloc_971_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
lean_object* v___x_965_; 
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 3, v___x_963_);
v___x_965_ = v___x_955_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_fvarId_951_);
lean_ctor_set(v_reuseFailAlloc_970_, 1, v_binderName_952_);
lean_ctor_set(v_reuseFailAlloc_970_, 2, v_type_953_);
lean_ctor_set(v_reuseFailAlloc_970_, 3, v___x_963_);
v___x_965_ = v_reuseFailAlloc_970_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_object* v___x_967_; 
if (v_isShared_950_ == 0)
{
lean_ctor_set(v___x_949_, 0, v___x_965_);
v___x_967_ = v___x_949_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_965_);
v___x_967_ = v_reuseFailAlloc_969_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
lean_object* v___x_968_; 
v___x_968_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_967_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_967_);
v___y_99_ = v___x_968_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 12:
{
lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_1006_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1006_ == 0)
{
lean_object* v_unused_1007_; 
v_unused_1007_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_1007_);
v___x_978_ = v___x_625_;
v_isShared_979_ = v_isSharedCheck_1006_;
goto v_resetjp_977_;
}
else
{
lean_dec(v___x_625_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_1006_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v_fvarId_980_; lean_object* v_binderName_981_; lean_object* v_type_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1004_; 
v_fvarId_980_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_981_ = lean_ctor_get(v_decl_626_, 1);
v_type_982_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_1004_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_1004_ == 0)
{
lean_object* v_unused_1005_; 
v_unused_1005_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_1005_);
v___x_984_ = v_decl_626_;
v_isShared_985_ = v_isSharedCheck_1004_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_type_982_);
lean_inc(v_binderName_981_);
lean_inc(v_fvarId_980_);
lean_dec(v_decl_626_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1004_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v_var_986_; lean_object* v_i_987_; uint8_t v_updateHeader_988_; lean_object* v_args_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1003_; 
v_var_986_ = lean_ctor_get(v_value_627_, 0);
v_i_987_ = lean_ctor_get(v_value_627_, 1);
v_updateHeader_988_ = lean_ctor_get_uint8(v_value_627_, sizeof(void*)*3);
v_args_989_ = lean_ctor_get(v_value_627_, 2);
v_isSharedCheck_1003_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_991_ = v_value_627_;
v_isShared_992_ = v_isSharedCheck_1003_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_args_989_);
lean_inc(v_i_987_);
lean_inc(v_var_986_);
lean_dec(v_value_627_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1003_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(12, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_var_986_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v_i_987_);
lean_ctor_set(v_reuseFailAlloc_1002_, 2, v_args_989_);
lean_ctor_set_uint8(v_reuseFailAlloc_1002_, sizeof(void*)*3, v_updateHeader_988_);
v___x_994_ = v_reuseFailAlloc_1002_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_996_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 3, v___x_994_);
v___x_996_ = v___x_984_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v_fvarId_980_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v_binderName_981_);
lean_ctor_set(v_reuseFailAlloc_1001_, 2, v_type_982_);
lean_ctor_set(v_reuseFailAlloc_1001_, 3, v___x_994_);
v___x_996_ = v_reuseFailAlloc_1001_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
lean_object* v___x_998_; 
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 0, v___x_996_);
v___x_998_ = v___x_978_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v___x_996_);
v___x_998_ = v_reuseFailAlloc_1000_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
lean_object* v___x_999_; 
v___x_999_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_998_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_998_);
v___y_99_ = v___x_999_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 13:
{
lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1035_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1035_ == 0)
{
lean_object* v_unused_1036_; 
v_unused_1036_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_1036_);
v___x_1009_ = v___x_625_;
v_isShared_1010_ = v_isSharedCheck_1035_;
goto v_resetjp_1008_;
}
else
{
lean_dec(v___x_625_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1035_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v_fvarId_1011_; lean_object* v_binderName_1012_; lean_object* v_type_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1033_; 
v_fvarId_1011_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_1012_ = lean_ctor_get(v_decl_626_, 1);
v_type_1013_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_1033_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_1033_ == 0)
{
lean_object* v_unused_1034_; 
v_unused_1034_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_1034_);
v___x_1015_ = v_decl_626_;
v_isShared_1016_ = v_isSharedCheck_1033_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_type_1013_);
lean_inc(v_binderName_1012_);
lean_inc(v_fvarId_1011_);
lean_dec(v_decl_626_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1033_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_ty_1017_; lean_object* v_fvarId_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1032_; 
v_ty_1017_ = lean_ctor_get(v_value_627_, 0);
v_fvarId_1018_ = lean_ctor_get(v_value_627_, 1);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1020_ = v_value_627_;
v_isShared_1021_ = v_isSharedCheck_1032_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_fvarId_1018_);
lean_inc(v_ty_1017_);
lean_dec(v_value_627_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1032_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v___x_1023_; 
if (v_isShared_1021_ == 0)
{
v___x_1023_ = v___x_1020_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_ty_1017_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v_fvarId_1018_);
v___x_1023_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
lean_object* v___x_1025_; 
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 3, v___x_1023_);
v___x_1025_ = v___x_1015_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1030_; 
v_reuseFailAlloc_1030_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1030_, 0, v_fvarId_1011_);
lean_ctor_set(v_reuseFailAlloc_1030_, 1, v_binderName_1012_);
lean_ctor_set(v_reuseFailAlloc_1030_, 2, v_type_1013_);
lean_ctor_set(v_reuseFailAlloc_1030_, 3, v___x_1023_);
v___x_1025_ = v_reuseFailAlloc_1030_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
lean_object* v___x_1027_; 
if (v_isShared_1010_ == 0)
{
lean_ctor_set(v___x_1009_, 0, v___x_1025_);
v___x_1027_ = v___x_1009_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v___x_1025_);
v___x_1027_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
lean_object* v___x_1028_; 
v___x_1028_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1027_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1027_);
v___y_99_ = v___x_1028_;
goto v___jp_98_;
}
}
}
}
}
}
}
case 14:
{
lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1063_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1063_ == 0)
{
lean_object* v_unused_1064_; 
v_unused_1064_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_1064_);
v___x_1038_ = v___x_625_;
v_isShared_1039_ = v_isSharedCheck_1063_;
goto v_resetjp_1037_;
}
else
{
lean_dec(v___x_625_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1063_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v_fvarId_1040_; lean_object* v_binderName_1041_; lean_object* v_type_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1061_; 
v_fvarId_1040_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_1041_ = lean_ctor_get(v_decl_626_, 1);
v_type_1042_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_1061_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_1061_ == 0)
{
lean_object* v_unused_1062_; 
v_unused_1062_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_1062_);
v___x_1044_ = v_decl_626_;
v_isShared_1045_ = v_isSharedCheck_1061_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_type_1042_);
lean_inc(v_binderName_1041_);
lean_inc(v_fvarId_1040_);
lean_dec(v_decl_626_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1061_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v_fvarId_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1060_; 
v_fvarId_1046_ = lean_ctor_get(v_value_627_, 0);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1048_ = v_value_627_;
v_isShared_1049_ = v_isSharedCheck_1060_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_fvarId_1046_);
lean_dec(v_value_627_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1060_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1051_; 
if (v_isShared_1049_ == 0)
{
v___x_1051_ = v___x_1048_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(14, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v_fvarId_1046_);
v___x_1051_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
lean_object* v___x_1053_; 
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 3, v___x_1051_);
v___x_1053_ = v___x_1044_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_fvarId_1040_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v_binderName_1041_);
lean_ctor_set(v_reuseFailAlloc_1058_, 2, v_type_1042_);
lean_ctor_set(v_reuseFailAlloc_1058_, 3, v___x_1051_);
v___x_1053_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1055_; 
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 0, v___x_1053_);
v___x_1055_ = v___x_1038_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
lean_object* v___x_1056_; 
v___x_1056_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1055_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1055_);
v___y_99_ = v___x_1056_;
goto v___jp_98_;
}
}
}
}
}
}
}
default: 
{
lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1091_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_isSharedCheck_1091_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1091_ == 0)
{
lean_object* v_unused_1092_; 
v_unused_1092_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_1092_);
v___x_1066_ = v___x_625_;
v_isShared_1067_ = v_isSharedCheck_1091_;
goto v_resetjp_1065_;
}
else
{
lean_dec(v___x_625_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1091_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v_fvarId_1068_; lean_object* v_binderName_1069_; lean_object* v_type_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1089_; 
v_fvarId_1068_ = lean_ctor_get(v_decl_626_, 0);
v_binderName_1069_ = lean_ctor_get(v_decl_626_, 1);
v_type_1070_ = lean_ctor_get(v_decl_626_, 2);
v_isSharedCheck_1089_ = !lean_is_exclusive(v_decl_626_);
if (v_isSharedCheck_1089_ == 0)
{
lean_object* v_unused_1090_; 
v_unused_1090_ = lean_ctor_get(v_decl_626_, 3);
lean_dec(v_unused_1090_);
v___x_1072_ = v_decl_626_;
v_isShared_1073_ = v_isSharedCheck_1089_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_type_1070_);
lean_inc(v_binderName_1069_);
lean_inc(v_fvarId_1068_);
lean_dec(v_decl_626_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1089_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v_fvarId_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1088_; 
v_fvarId_1074_ = lean_ctor_get(v_value_627_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v_value_627_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1076_ = v_value_627_;
v_isShared_1077_ = v_isSharedCheck_1088_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_fvarId_1074_);
lean_dec(v_value_627_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1088_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1079_; 
if (v_isShared_1077_ == 0)
{
v___x_1079_ = v___x_1076_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_fvarId_1074_);
v___x_1079_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
lean_object* v___x_1081_; 
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 3, v___x_1079_);
v___x_1081_ = v___x_1072_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v_fvarId_1068_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v_binderName_1069_);
lean_ctor_set(v_reuseFailAlloc_1086_, 2, v_type_1070_);
lean_ctor_set(v_reuseFailAlloc_1086_, 3, v___x_1079_);
v___x_1081_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
lean_object* v___x_1083_; 
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 0, v___x_1081_);
v___x_1083_ = v___x_1066_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v___x_1081_);
v___x_1083_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
lean_object* v___x_1084_; 
v___x_1084_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1083_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1083_);
v___y_99_ = v___x_1084_;
goto v___jp_98_;
}
}
}
}
}
}
}
}
}
case 1:
{
lean_object* v_decl_1093_; lean_object* v___x_1095_; uint8_t v_isShared_1096_; uint8_t v_isSharedCheck_1101_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_decl_1093_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_1101_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1101_ == 0)
{
v___x_1095_ = v___x_625_;
v_isShared_1096_ = v_isSharedCheck_1101_;
goto v_resetjp_1094_;
}
else
{
lean_inc(v_decl_1093_);
lean_dec(v___x_625_);
v___x_1095_ = lean_box(0);
v_isShared_1096_ = v_isSharedCheck_1101_;
goto v_resetjp_1094_;
}
v_resetjp_1094_:
{
lean_object* v___x_1098_; 
if (v_isShared_1096_ == 0)
{
v___x_1098_ = v___x_1095_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_decl_1093_);
v___x_1098_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
lean_object* v___x_1099_; 
v___x_1099_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1098_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1098_);
v___y_99_ = v___x_1099_;
goto v___jp_98_;
}
}
}
case 2:
{
lean_object* v_decl_1102_; lean_object* v___x_1104_; uint8_t v_isShared_1105_; uint8_t v_isSharedCheck_1110_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_decl_1102_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_1110_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1110_ == 0)
{
v___x_1104_ = v___x_625_;
v_isShared_1105_ = v_isSharedCheck_1110_;
goto v_resetjp_1103_;
}
else
{
lean_inc(v_decl_1102_);
lean_dec(v___x_625_);
v___x_1104_ = lean_box(0);
v_isShared_1105_ = v_isSharedCheck_1110_;
goto v_resetjp_1103_;
}
v_resetjp_1103_:
{
lean_object* v___x_1107_; 
if (v_isShared_1105_ == 0)
{
v___x_1107_ = v___x_1104_;
goto v_reusejp_1106_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v_decl_1102_);
v___x_1107_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1106_;
}
v_reusejp_1106_:
{
lean_object* v___x_1108_; 
v___x_1108_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1107_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1107_);
v___y_99_ = v___x_1108_;
goto v___jp_98_;
}
}
}
case 3:
{
lean_object* v_fvarId_1111_; lean_object* v_i_1112_; lean_object* v_y_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1121_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1111_ = lean_ctor_get(v___x_625_, 0);
v_i_1112_ = lean_ctor_get(v___x_625_, 1);
v_y_1113_ = lean_ctor_get(v___x_625_, 2);
v_isSharedCheck_1121_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1115_ = v___x_625_;
v_isShared_1116_ = v_isSharedCheck_1121_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_y_1113_);
lean_inc(v_i_1112_);
lean_inc(v_fvarId_1111_);
lean_dec(v___x_625_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1121_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v_fvarId_1111_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v_i_1112_);
lean_ctor_set(v_reuseFailAlloc_1120_, 2, v_y_1113_);
v___x_1118_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
lean_object* v___x_1119_; 
v___x_1119_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1118_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1118_);
v___y_99_ = v___x_1119_;
goto v___jp_98_;
}
}
}
case 4:
{
lean_object* v_fvarId_1122_; lean_object* v_i_1123_; lean_object* v_y_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1132_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1122_ = lean_ctor_get(v___x_625_, 0);
v_i_1123_ = lean_ctor_get(v___x_625_, 1);
v_y_1124_ = lean_ctor_get(v___x_625_, 2);
v_isSharedCheck_1132_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1132_ == 0)
{
v___x_1126_ = v___x_625_;
v_isShared_1127_ = v_isSharedCheck_1132_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_y_1124_);
lean_inc(v_i_1123_);
lean_inc(v_fvarId_1122_);
lean_dec(v___x_625_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1132_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1129_; 
if (v_isShared_1127_ == 0)
{
v___x_1129_ = v___x_1126_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1131_; 
v_reuseFailAlloc_1131_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1131_, 0, v_fvarId_1122_);
lean_ctor_set(v_reuseFailAlloc_1131_, 1, v_i_1123_);
lean_ctor_set(v_reuseFailAlloc_1131_, 2, v_y_1124_);
v___x_1129_ = v_reuseFailAlloc_1131_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
lean_object* v___x_1130_; 
v___x_1130_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1129_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1129_);
v___y_99_ = v___x_1130_;
goto v___jp_98_;
}
}
}
case 5:
{
lean_object* v_fvarId_1133_; lean_object* v_i_1134_; lean_object* v_offset_1135_; lean_object* v_y_1136_; lean_object* v_ty_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1145_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1133_ = lean_ctor_get(v___x_625_, 0);
v_i_1134_ = lean_ctor_get(v___x_625_, 1);
v_offset_1135_ = lean_ctor_get(v___x_625_, 2);
v_y_1136_ = lean_ctor_get(v___x_625_, 3);
v_ty_1137_ = lean_ctor_get(v___x_625_, 4);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1139_ = v___x_625_;
v_isShared_1140_ = v_isSharedCheck_1145_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_ty_1137_);
lean_inc(v_y_1136_);
lean_inc(v_offset_1135_);
lean_inc(v_i_1134_);
lean_inc(v_fvarId_1133_);
lean_dec(v___x_625_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1145_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v___x_1142_; 
if (v_isShared_1140_ == 0)
{
v___x_1142_ = v___x_1139_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(5, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_fvarId_1133_);
lean_ctor_set(v_reuseFailAlloc_1144_, 1, v_i_1134_);
lean_ctor_set(v_reuseFailAlloc_1144_, 2, v_offset_1135_);
lean_ctor_set(v_reuseFailAlloc_1144_, 3, v_y_1136_);
lean_ctor_set(v_reuseFailAlloc_1144_, 4, v_ty_1137_);
v___x_1142_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
lean_object* v___x_1143_; 
v___x_1143_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1142_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1142_);
v___y_99_ = v___x_1143_;
goto v___jp_98_;
}
}
}
case 6:
{
lean_object* v_fvarId_1146_; lean_object* v_cidx_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1155_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1146_ = lean_ctor_get(v___x_625_, 0);
v_cidx_1147_ = lean_ctor_get(v___x_625_, 1);
v_isSharedCheck_1155_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1149_ = v___x_625_;
v_isShared_1150_ = v_isSharedCheck_1155_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_cidx_1147_);
lean_inc(v_fvarId_1146_);
lean_dec(v___x_625_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1155_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1152_; 
if (v_isShared_1150_ == 0)
{
v___x_1152_ = v___x_1149_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_fvarId_1146_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v_cidx_1147_);
v___x_1152_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
lean_object* v___x_1153_; 
v___x_1153_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1152_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1152_);
v___y_99_ = v___x_1153_;
goto v___jp_98_;
}
}
}
case 7:
{
lean_object* v_fvarId_1156_; lean_object* v_n_1157_; uint8_t v_check_1158_; uint8_t v_persistent_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1167_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1156_ = lean_ctor_get(v___x_625_, 0);
v_n_1157_ = lean_ctor_get(v___x_625_, 1);
v_check_1158_ = lean_ctor_get_uint8(v___x_625_, sizeof(void*)*2);
v_persistent_1159_ = lean_ctor_get_uint8(v___x_625_, sizeof(void*)*2 + 1);
v_isSharedCheck_1167_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1167_ == 0)
{
v___x_1161_ = v___x_625_;
v_isShared_1162_ = v_isSharedCheck_1167_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_n_1157_);
lean_inc(v_fvarId_1156_);
lean_dec(v___x_625_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1167_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1164_; 
if (v_isShared_1162_ == 0)
{
v___x_1164_ = v___x_1161_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(7, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v_fvarId_1156_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_n_1157_);
lean_ctor_set_uint8(v_reuseFailAlloc_1166_, sizeof(void*)*2, v_check_1158_);
lean_ctor_set_uint8(v_reuseFailAlloc_1166_, sizeof(void*)*2 + 1, v_persistent_1159_);
v___x_1164_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1165_; 
v___x_1165_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1164_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1164_);
v___y_99_ = v___x_1165_;
goto v___jp_98_;
}
}
}
case 8:
{
lean_object* v_fvarId_1168_; lean_object* v_n_1169_; uint8_t v_check_1170_; uint8_t v_persistent_1171_; lean_object* v_objs_x3f_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1180_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1168_ = lean_ctor_get(v___x_625_, 0);
v_n_1169_ = lean_ctor_get(v___x_625_, 1);
v_check_1170_ = lean_ctor_get_uint8(v___x_625_, sizeof(void*)*3);
v_persistent_1171_ = lean_ctor_get_uint8(v___x_625_, sizeof(void*)*3 + 1);
v_objs_x3f_1172_ = lean_ctor_get(v___x_625_, 2);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1174_ = v___x_625_;
v_isShared_1175_ = v_isSharedCheck_1180_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_objs_x3f_1172_);
lean_inc(v_n_1169_);
lean_inc(v_fvarId_1168_);
lean_dec(v___x_625_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1180_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1177_; 
if (v_isShared_1175_ == 0)
{
v___x_1177_ = v___x_1174_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(8, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_fvarId_1168_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_n_1169_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v_objs_x3f_1172_);
lean_ctor_set_uint8(v_reuseFailAlloc_1179_, sizeof(void*)*3, v_check_1170_);
lean_ctor_set_uint8(v_reuseFailAlloc_1179_, sizeof(void*)*3 + 1, v_persistent_1171_);
v___x_1177_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1178_; 
v___x_1178_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1177_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1177_);
v___y_99_ = v___x_1178_;
goto v___jp_98_;
}
}
}
default: 
{
lean_object* v_fvarId_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1189_; 
lean_dec_ref_known(v___x_146_, 2);
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1181_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_1189_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1183_ = v___x_625_;
v_isShared_1184_ = v_isSharedCheck_1189_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_fvarId_1181_);
lean_dec(v___x_625_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1189_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___x_1186_; 
if (v_isShared_1184_ == 0)
{
v___x_1186_ = v___x_1183_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_fvarId_1181_);
v___x_1186_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
lean_object* v___x_1187_; 
v___x_1187_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1186_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1186_);
v___y_99_ = v___x_1187_;
goto v___jp_98_;
}
}
}
}
}
}
case 8:
{
lean_object* v_fvarId_1190_; lean_object* v_n_1191_; uint8_t v_check_1192_; uint8_t v_persistent_1193_; lean_object* v_objs_x3f_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1202_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1190_ = lean_ctor_get(v___x_146_, 0);
v_n_1191_ = lean_ctor_get(v___x_146_, 1);
v_check_1192_ = lean_ctor_get_uint8(v___x_146_, sizeof(void*)*3);
v_persistent_1193_ = lean_ctor_get_uint8(v___x_146_, sizeof(void*)*3 + 1);
v_objs_x3f_1194_ = lean_ctor_get(v___x_146_, 2);
v_isSharedCheck_1202_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1196_ = v___x_146_;
v_isShared_1197_ = v_isSharedCheck_1202_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_objs_x3f_1194_);
lean_inc(v_n_1191_);
lean_inc(v_fvarId_1190_);
lean_dec(v___x_146_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1202_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1199_; 
if (v_isShared_1197_ == 0)
{
v___x_1199_ = v___x_1196_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(8, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v_fvarId_1190_);
lean_ctor_set(v_reuseFailAlloc_1201_, 1, v_n_1191_);
lean_ctor_set(v_reuseFailAlloc_1201_, 2, v_objs_x3f_1194_);
lean_ctor_set_uint8(v_reuseFailAlloc_1201_, sizeof(void*)*3, v_check_1192_);
lean_ctor_set_uint8(v_reuseFailAlloc_1201_, sizeof(void*)*3 + 1, v_persistent_1193_);
v___x_1199_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1200_; 
v___x_1200_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1199_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1199_);
v___y_99_ = v___x_1200_;
goto v___jp_98_;
}
}
}
default: 
{
lean_object* v_fvarId_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1211_; 
lean_del_object(v___x_127_);
lean_del_object(v___x_122_);
v_fvarId_1203_ = lean_ctor_get(v___x_146_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1205_ = v___x_146_;
v_isShared_1206_ = v_isSharedCheck_1211_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_fvarId_1203_);
lean_dec(v___x_146_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1211_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1208_; 
if (v_isShared_1206_ == 0)
{
v___x_1208_ = v___x_1205_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_fvarId_1203_);
v___x_1208_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
lean_object* v___x_1209_; 
v___x_1209_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___lam__0(v_fst_124_, v_snd_125_, v_fst_120_, v___x_1208_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec_ref(v___x_1208_);
v___y_99_ = v___x_1209_;
goto v___jp_98_;
}
}
}
}
}
v___jp_129_:
{
lean_object* v___x_131_; 
if (v_isShared_128_ == 0)
{
v___x_131_ = v___x_127_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_fst_124_);
lean_ctor_set(v_reuseFailAlloc_136_, 1, v_snd_125_);
v___x_131_ = v_reuseFailAlloc_136_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_133_; 
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_131_);
v___x_133_ = v___x_122_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v_fst_120_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v___x_131_);
v___x_133_ = v_reuseFailAlloc_135_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
lean_object* v___x_134_; 
v___x_134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
return v___x_134_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___boxed(lean_object* v_targetId_1214_, lean_object* v_a_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_1214_, v_a_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v_targetId_1214_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(lean_object* v_nFields_1224_, lean_object* v_targetId_1225_, lean_object* v_ds_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_){
_start:
{
lean_object* v_keep_1232_; lean_object* v___x_1233_; lean_object* v_mask_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v_keep_1232_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_1233_ = lean_box(0);
v_mask_1234_ = lean_mk_array(v_nFields_1224_, v___x_1233_);
v___x_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1235_, 0, v_keep_1232_);
lean_ctor_set(v___x_1235_, 1, v_mask_1234_);
v___x_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1236_, 0, v_ds_1226_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
v___x_1237_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_1225_, v___x_1236_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_);
if (lean_obj_tag(v___x_1237_) == 0)
{
lean_object* v_a_1238_; lean_object* v___x_1240_; uint8_t v_isShared_1241_; uint8_t v_isSharedCheck_1258_; 
v_a_1238_ = lean_ctor_get(v___x_1237_, 0);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1237_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1240_ = v___x_1237_;
v_isShared_1241_ = v_isSharedCheck_1258_;
goto v_resetjp_1239_;
}
else
{
lean_inc(v_a_1238_);
lean_dec(v___x_1237_);
v___x_1240_ = lean_box(0);
v_isShared_1241_ = v_isSharedCheck_1258_;
goto v_resetjp_1239_;
}
v_resetjp_1239_:
{
lean_object* v_snd_1242_; lean_object* v_fst_1243_; lean_object* v_fst_1244_; lean_object* v_snd_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1257_; 
v_snd_1242_ = lean_ctor_get(v_a_1238_, 1);
lean_inc(v_snd_1242_);
v_fst_1243_ = lean_ctor_get(v_a_1238_, 0);
lean_inc(v_fst_1243_);
lean_dec(v_a_1238_);
v_fst_1244_ = lean_ctor_get(v_snd_1242_, 0);
v_snd_1245_ = lean_ctor_get(v_snd_1242_, 1);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_snd_1242_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1247_ = v_snd_1242_;
v_isShared_1248_ = v_isSharedCheck_1257_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_snd_1245_);
lean_inc(v_fst_1244_);
lean_dec(v_snd_1242_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1257_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1252_; 
v___x_1249_ = l_Array_reverse___redArg(v_fst_1244_);
v___x_1250_ = l_Array_append___redArg(v_fst_1243_, v___x_1249_);
lean_dec_ref(v___x_1249_);
if (v_isShared_1248_ == 0)
{
lean_ctor_set(v___x_1247_, 0, v___x_1250_);
v___x_1252_ = v___x_1247_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v___x_1250_);
lean_ctor_set(v_reuseFailAlloc_1256_, 1, v_snd_1245_);
v___x_1252_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
lean_object* v___x_1254_; 
if (v_isShared_1241_ == 0)
{
lean_ctor_set(v___x_1240_, 0, v___x_1252_);
v___x_1254_ = v___x_1240_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v___x_1252_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
}
}
}
else
{
lean_object* v_a_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1266_; 
v_a_1259_ = lean_ctor_get(v___x_1237_, 0);
v_isSharedCheck_1266_ = !lean_is_exclusive(v___x_1237_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1261_ = v___x_1237_;
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_a_1259_);
lean_dec(v___x_1237_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1264_; 
if (v_isShared_1262_ == 0)
{
v___x_1264_ = v___x_1261_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_a_1259_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___boxed(lean_object* v_nFields_1267_, lean_object* v_targetId_1268_, lean_object* v_ds_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(v_nFields_1267_, v_targetId_1268_, v_ds_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_);
lean_dec(v_a_1273_);
lean_dec_ref(v_a_1272_);
lean_dec(v_a_1271_);
lean_dec_ref(v_a_1270_);
lean_dec(v_targetId_1268_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(lean_object* v_targetId_1276_, lean_object* v_inst_1277_, lean_object* v_a_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg(v_targetId_1276_, v_a_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___boxed(lean_object* v_targetId_1285_, lean_object* v_inst_1286_, lean_object* v_a_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1(v_targetId_1285_, v_inst_1286_, v_a_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v_targetId_1285_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(lean_object* v_discr_1310_, lean_object* v_discrType_1311_, lean_object* v_resultType_1312_, lean_object* v_t_1313_, lean_object* v_e_1314_){
_start:
{
lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1316_ = l_Lean_Expr_getAppFn(v_discrType_1311_);
v___x_1317_ = l_Lean_Expr_constName_x21(v___x_1316_);
lean_dec_ref(v___x_1316_);
v___x_1318_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__3));
v___x_1319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1318_);
lean_ctor_set(v___x_1319_, 1, v_e_1314_);
v___x_1320_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___closed__6));
v___x_1321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
lean_ctor_set(v___x_1321_, 1, v_t_1313_);
v___x_1322_ = lean_unsigned_to_nat(2u);
v___x_1323_ = lean_mk_empty_array_with_capacity(v___x_1322_);
v___x_1324_ = lean_array_push(v___x_1323_, v___x_1319_);
v___x_1325_ = lean_array_push(v___x_1324_, v___x_1321_);
v___x_1326_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1317_);
lean_ctor_set(v___x_1326_, 1, v_resultType_1312_);
lean_ctor_set(v___x_1326_, 2, v_discr_1310_);
lean_ctor_set(v___x_1326_, 3, v___x_1325_);
v___x_1327_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1326_);
v___x_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1327_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg___boxed(lean_object* v_discr_1329_, lean_object* v_discrType_1330_, lean_object* v_resultType_1331_, lean_object* v_t_1332_, lean_object* v_e_1333_, lean_object* v_a_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_discr_1329_, v_discrType_1330_, v_resultType_1331_, v_t_1332_, v_e_1333_);
lean_dec_ref(v_discrType_1330_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(lean_object* v_discr_1336_, lean_object* v_discrType_1337_, lean_object* v_resultType_1338_, lean_object* v_t_1339_, lean_object* v_e_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_discr_1336_, v_discrType_1337_, v_resultType_1338_, v_t_1339_, v_e_1340_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___boxed(lean_object* v_discr_1347_, lean_object* v_discrType_1348_, lean_object* v_resultType_1349_, lean_object* v_t_1350_, lean_object* v_e_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf(v_discr_1347_, v_discrType_1348_, v_resultType_1349_, v_t_1350_, v_e_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_);
lean_dec(v_a_1355_);
lean_dec_ref(v_a_1354_);
lean_dec(v_a_1353_);
lean_dec_ref(v_a_1352_);
lean_dec_ref(v_discrType_1348_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__0(lean_object* v_msg_1358_){
_start:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__0);
v___x_1360_ = lean_panic_fn_borrowed(v___x_1359_, v_msg_1358_);
return v___x_1360_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2(void){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1363_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1));
v___x_1364_ = lean_unsigned_to_nat(11u);
v___x_1365_ = lean_unsigned_to_nat(138u);
v___x_1366_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__0));
v___x_1367_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_1368_ = l_mkPanicMessageWithDecl(v___x_1367_, v___x_1366_, v___x_1365_, v___x_1364_, v___x_1363_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(lean_object* v_targetId_1369_, size_t v_sz_1370_, size_t v_i_1371_, lean_object* v_bs_1372_){
_start:
{
uint8_t v___x_1373_; 
v___x_1373_ = lean_usize_dec_lt(v_i_1371_, v_sz_1370_);
if (v___x_1373_ == 0)
{
lean_dec(v_targetId_1369_);
return v_bs_1372_;
}
else
{
lean_object* v_v_1374_; lean_object* v___x_1375_; lean_object* v_bs_x27_1376_; lean_object* v___y_1378_; 
v_v_1374_ = lean_array_uget(v_bs_1372_, v_i_1371_);
v___x_1375_ = lean_unsigned_to_nat(0u);
v_bs_x27_1376_ = lean_array_uset(v_bs_1372_, v_i_1371_, v___x_1375_);
switch(lean_obj_tag(v_v_1374_))
{
case 3:
{
lean_object* v_i_1383_; lean_object* v_y_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1391_; 
v_i_1383_ = lean_ctor_get(v_v_1374_, 1);
v_y_1384_ = lean_ctor_get(v_v_1374_, 2);
v_isSharedCheck_1391_ = !lean_is_exclusive(v_v_1374_);
if (v_isSharedCheck_1391_ == 0)
{
lean_object* v_unused_1392_; 
v_unused_1392_ = lean_ctor_get(v_v_1374_, 0);
lean_dec(v_unused_1392_);
v___x_1386_ = v_v_1374_;
v_isShared_1387_ = v_isSharedCheck_1391_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_y_1384_);
lean_inc(v_i_1383_);
lean_dec(v_v_1374_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1391_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v___x_1389_; 
lean_inc(v_targetId_1369_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 0, v_targetId_1369_);
v___x_1389_ = v___x_1386_;
goto v_reusejp_1388_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v_targetId_1369_);
lean_ctor_set(v_reuseFailAlloc_1390_, 1, v_i_1383_);
lean_ctor_set(v_reuseFailAlloc_1390_, 2, v_y_1384_);
v___x_1389_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1388_;
}
v_reusejp_1388_:
{
v___y_1378_ = v___x_1389_;
goto v___jp_1377_;
}
}
}
case 4:
{
lean_object* v_i_1393_; lean_object* v_y_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1401_; 
v_i_1393_ = lean_ctor_get(v_v_1374_, 1);
v_y_1394_ = lean_ctor_get(v_v_1374_, 2);
v_isSharedCheck_1401_ = !lean_is_exclusive(v_v_1374_);
if (v_isSharedCheck_1401_ == 0)
{
lean_object* v_unused_1402_; 
v_unused_1402_ = lean_ctor_get(v_v_1374_, 0);
lean_dec(v_unused_1402_);
v___x_1396_ = v_v_1374_;
v_isShared_1397_ = v_isSharedCheck_1401_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_y_1394_);
lean_inc(v_i_1393_);
lean_dec(v_v_1374_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1401_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1399_; 
lean_inc(v_targetId_1369_);
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 0, v_targetId_1369_);
v___x_1399_ = v___x_1396_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v_targetId_1369_);
lean_ctor_set(v_reuseFailAlloc_1400_, 1, v_i_1393_);
lean_ctor_set(v_reuseFailAlloc_1400_, 2, v_y_1394_);
v___x_1399_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
v___y_1378_ = v___x_1399_;
goto v___jp_1377_;
}
}
}
case 5:
{
lean_object* v_i_1403_; lean_object* v_offset_1404_; lean_object* v_y_1405_; lean_object* v_ty_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1413_; 
v_i_1403_ = lean_ctor_get(v_v_1374_, 1);
v_offset_1404_ = lean_ctor_get(v_v_1374_, 2);
v_y_1405_ = lean_ctor_get(v_v_1374_, 3);
v_ty_1406_ = lean_ctor_get(v_v_1374_, 4);
v_isSharedCheck_1413_ = !lean_is_exclusive(v_v_1374_);
if (v_isSharedCheck_1413_ == 0)
{
lean_object* v_unused_1414_; 
v_unused_1414_ = lean_ctor_get(v_v_1374_, 0);
lean_dec(v_unused_1414_);
v___x_1408_ = v_v_1374_;
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_ty_1406_);
lean_inc(v_y_1405_);
lean_inc(v_offset_1404_);
lean_inc(v_i_1403_);
lean_dec(v_v_1374_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1411_; 
lean_inc(v_targetId_1369_);
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 0, v_targetId_1369_);
v___x_1411_ = v___x_1408_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(5, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_targetId_1369_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_i_1403_);
lean_ctor_set(v_reuseFailAlloc_1412_, 2, v_offset_1404_);
lean_ctor_set(v_reuseFailAlloc_1412_, 3, v_y_1405_);
lean_ctor_set(v_reuseFailAlloc_1412_, 4, v_ty_1406_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
v___y_1378_ = v___x_1411_;
goto v___jp_1377_;
}
}
}
default: 
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
lean_dec(v_v_1374_);
v___x_1415_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__2);
v___x_1416_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__0(v___x_1415_);
v___y_1378_ = v___x_1416_;
goto v___jp_1377_;
}
}
v___jp_1377_:
{
size_t v___x_1379_; size_t v___x_1380_; lean_object* v___x_1381_; 
v___x_1379_ = ((size_t)1ULL);
v___x_1380_ = lean_usize_add(v_i_1371_, v___x_1379_);
v___x_1381_ = lean_array_uset(v_bs_x27_1376_, v_i_1371_, v___y_1378_);
v_i_1371_ = v___x_1380_;
v_bs_1372_ = v___x_1381_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___boxed(lean_object* v_targetId_1417_, lean_object* v_sz_1418_, lean_object* v_i_1419_, lean_object* v_bs_1420_){
_start:
{
size_t v_sz_boxed_1421_; size_t v_i_boxed_1422_; lean_object* v_res_1423_; 
v_sz_boxed_1421_ = lean_unbox_usize(v_sz_1418_);
lean_dec(v_sz_1418_);
v_i_boxed_1422_ = lean_unbox_usize(v_i_1419_);
lean_dec(v_i_1419_);
v_res_1423_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(v_targetId_1417_, v_sz_boxed_1421_, v_i_boxed_1422_, v_bs_1420_);
return v_res_1423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(lean_object* v_targetId_1424_, lean_object* v_sets_1425_){
_start:
{
size_t v_sz_1427_; size_t v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v_sz_1427_ = lean_array_size(v_sets_1425_);
v___x_1428_ = ((size_t)0ULL);
v___x_1429_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1(v_targetId_1424_, v_sz_1427_, v___x_1428_, v_sets_1425_);
v___x_1430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg___boxed(lean_object* v_targetId_1431_, lean_object* v_sets_1432_, lean_object* v_a_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_targetId_1431_, v_sets_1432_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(lean_object* v_targetId_1435_, lean_object* v_sets_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v___x_1442_; 
v___x_1442_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_targetId_1435_, v_sets_1436_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___boxed(lean_object* v_targetId_1443_, lean_object* v_sets_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets(v_targetId_1443_, v_sets_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_);
lean_dec(v_a_1448_);
lean_dec_ref(v_a_1447_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(lean_object* v_fvarId_1451_, lean_object* v_i_1452_, lean_object* v_y_1453_, lean_object* v_a_1454_){
_start:
{
if (lean_obj_tag(v_y_1453_) == 0)
{
uint8_t v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1456_ = 0;
v___x_1457_ = lean_box(v___x_1456_);
v___x_1458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
return v___x_1458_;
}
else
{
lean_object* v_fvarId_1459_; uint8_t v___x_1460_; lean_object* v___x_1461_; 
v_fvarId_1459_ = lean_ctor_get(v_y_1453_, 0);
v___x_1460_ = 1;
v___x_1461_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_1460_, v_fvarId_1459_, v_a_1454_);
if (lean_obj_tag(v___x_1461_) == 0)
{
lean_object* v_a_1462_; lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1489_; 
v_a_1462_ = lean_ctor_get(v___x_1461_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1461_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1464_ = v___x_1461_;
v_isShared_1465_ = v_isSharedCheck_1489_;
goto v_resetjp_1463_;
}
else
{
lean_inc(v_a_1462_);
lean_dec(v___x_1461_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1489_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
if (lean_obj_tag(v_a_1462_) == 0)
{
uint8_t v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1469_; 
v___x_1466_ = 0;
v___x_1467_ = lean_box(v___x_1466_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 0, v___x_1467_);
v___x_1469_ = v___x_1464_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
else
{
lean_object* v_val_1471_; 
v_val_1471_ = lean_ctor_get(v_a_1462_, 0);
lean_inc(v_val_1471_);
lean_dec_ref_known(v_a_1462_, 1);
if (lean_obj_tag(v_val_1471_) == 6)
{
lean_object* v_i_1472_; lean_object* v_var_1473_; uint8_t v___x_1474_; 
v_i_1472_ = lean_ctor_get(v_val_1471_, 0);
lean_inc(v_i_1472_);
v_var_1473_ = lean_ctor_get(v_val_1471_, 1);
lean_inc(v_var_1473_);
lean_dec_ref_known(v_val_1471_, 2);
v___x_1474_ = lean_nat_dec_eq(v_i_1452_, v_i_1472_);
lean_dec(v_i_1472_);
if (v___x_1474_ == 0)
{
lean_object* v___x_1475_; lean_object* v___x_1477_; 
lean_dec(v_var_1473_);
v___x_1475_ = lean_box(v___x_1474_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 0, v___x_1475_);
v___x_1477_ = v___x_1464_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v___x_1475_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
else
{
uint8_t v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1482_; 
v___x_1479_ = l_Lean_instBEqFVarId_beq(v_fvarId_1451_, v_var_1473_);
lean_dec(v_var_1473_);
v___x_1480_ = lean_box(v___x_1479_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 0, v___x_1480_);
v___x_1482_ = v___x_1464_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v___x_1480_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
}
else
{
uint8_t v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
lean_dec(v_val_1471_);
v___x_1484_ = 0;
v___x_1485_ = lean_box(v___x_1484_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 0, v___x_1485_);
v___x_1487_ = v___x_1464_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
}
else
{
lean_object* v_a_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1497_; 
v_a_1490_ = lean_ctor_get(v___x_1461_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1461_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1492_ = v___x_1461_;
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_a_1490_);
lean_dec(v___x_1461_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
if (v_isShared_1493_ == 0)
{
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_a_1490_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg___boxed(lean_object* v_fvarId_1498_, lean_object* v_i_1499_, lean_object* v_y_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_fvarId_1498_, v_i_1499_, v_y_1500_, v_a_1501_);
lean_dec(v_a_1501_);
lean_dec(v_y_1500_);
lean_dec(v_i_1499_);
lean_dec(v_fvarId_1498_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(lean_object* v_fvarId_1504_, lean_object* v_i_1505_, lean_object* v_y_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v___x_1512_; 
v___x_1512_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_fvarId_1504_, v_i_1505_, v_y_1506_, v_a_1508_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___boxed(lean_object* v_fvarId_1513_, lean_object* v_i_1514_, lean_object* v_y_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_){
_start:
{
lean_object* v_res_1521_; 
v_res_1521_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset(v_fvarId_1513_, v_i_1514_, v_y_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_);
lean_dec(v_a_1519_);
lean_dec_ref(v_a_1518_);
lean_dec(v_a_1517_);
lean_dec_ref(v_a_1516_);
lean_dec(v_y_1515_);
lean_dec(v_i_1514_);
lean_dec(v_fvarId_1513_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(lean_object* v_fvarId_1522_, lean_object* v_i_1523_, lean_object* v_y_1524_, lean_object* v_a_1525_){
_start:
{
uint8_t v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = 1;
v___x_1528_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_1527_, v_y_1524_, v_a_1525_);
if (lean_obj_tag(v___x_1528_) == 0)
{
lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1556_; 
v_a_1529_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1556_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1556_ == 0)
{
v___x_1531_ = v___x_1528_;
v_isShared_1532_ = v_isSharedCheck_1556_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_dec(v___x_1528_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1556_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
if (lean_obj_tag(v_a_1529_) == 0)
{
uint8_t v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1536_; 
v___x_1533_ = 0;
v___x_1534_ = lean_box(v___x_1533_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1534_);
v___x_1536_ = v___x_1531_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1534_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
}
}
else
{
lean_object* v_val_1538_; 
v_val_1538_ = lean_ctor_get(v_a_1529_, 0);
lean_inc(v_val_1538_);
lean_dec_ref_known(v_a_1529_, 1);
if (lean_obj_tag(v_val_1538_) == 7)
{
lean_object* v_i_1539_; lean_object* v_var_1540_; uint8_t v___x_1541_; 
v_i_1539_ = lean_ctor_get(v_val_1538_, 0);
lean_inc(v_i_1539_);
v_var_1540_ = lean_ctor_get(v_val_1538_, 1);
lean_inc(v_var_1540_);
lean_dec_ref_known(v_val_1538_, 2);
v___x_1541_ = lean_nat_dec_eq(v_i_1523_, v_i_1539_);
lean_dec(v_i_1539_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1542_; lean_object* v___x_1544_; 
lean_dec(v_var_1540_);
v___x_1542_ = lean_box(v___x_1541_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1542_);
v___x_1544_ = v___x_1531_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v___x_1542_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
else
{
uint8_t v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1549_; 
v___x_1546_ = l_Lean_instBEqFVarId_beq(v_fvarId_1522_, v_var_1540_);
lean_dec(v_var_1540_);
v___x_1547_ = lean_box(v___x_1546_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1547_);
v___x_1549_ = v___x_1531_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1547_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
else
{
uint8_t v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1554_; 
lean_dec(v_val_1538_);
v___x_1551_ = 0;
v___x_1552_ = lean_box(v___x_1551_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1552_);
v___x_1554_ = v___x_1531_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1552_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
}
}
else
{
lean_object* v_a_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1564_; 
v_a_1557_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1559_ = v___x_1528_;
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_a_1557_);
lean_dec(v___x_1528_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1564_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1562_; 
if (v_isShared_1560_ == 0)
{
v___x_1562_ = v___x_1559_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_a_1557_);
v___x_1562_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
return v___x_1562_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg___boxed(lean_object* v_fvarId_1565_, lean_object* v_i_1566_, lean_object* v_y_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_fvarId_1565_, v_i_1566_, v_y_1567_, v_a_1568_);
lean_dec(v_a_1568_);
lean_dec(v_y_1567_);
lean_dec(v_i_1566_);
lean_dec(v_fvarId_1565_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(lean_object* v_fvarId_1571_, lean_object* v_i_1572_, lean_object* v_y_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_){
_start:
{
lean_object* v___x_1579_; 
v___x_1579_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_fvarId_1571_, v_i_1572_, v_y_1573_, v_a_1575_);
return v___x_1579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___boxed(lean_object* v_fvarId_1580_, lean_object* v_i_1581_, lean_object* v_y_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset(v_fvarId_1580_, v_i_1581_, v_y_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
lean_dec(v_a_1586_);
lean_dec_ref(v_a_1585_);
lean_dec(v_a_1584_);
lean_dec_ref(v_a_1583_);
lean_dec(v_y_1582_);
lean_dec(v_i_1581_);
lean_dec(v_fvarId_1580_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(lean_object* v_fvarId_1589_, lean_object* v_i_1590_, lean_object* v_offset_1591_, lean_object* v_y_1592_, lean_object* v_a_1593_){
_start:
{
uint8_t v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = 1;
v___x_1596_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_1595_, v_y_1592_, v_a_1593_);
if (lean_obj_tag(v___x_1596_) == 0)
{
lean_object* v_a_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1630_; 
v_a_1597_ = lean_ctor_get(v___x_1596_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1596_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1599_ = v___x_1596_;
v_isShared_1600_ = v_isSharedCheck_1630_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_a_1597_);
lean_dec(v___x_1596_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1630_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
if (lean_obj_tag(v_a_1597_) == 0)
{
uint8_t v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1604_; 
v___x_1601_ = 0;
v___x_1602_ = lean_box(v___x_1601_);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v___x_1602_);
v___x_1604_ = v___x_1599_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
return v___x_1604_;
}
}
else
{
lean_object* v_val_1606_; 
v_val_1606_ = lean_ctor_get(v_a_1597_, 0);
lean_inc(v_val_1606_);
lean_dec_ref_known(v_a_1597_, 1);
if (lean_obj_tag(v_val_1606_) == 8)
{
lean_object* v_n_1607_; lean_object* v_offset_1608_; lean_object* v_var_1609_; uint8_t v___x_1610_; 
v_n_1607_ = lean_ctor_get(v_val_1606_, 0);
lean_inc(v_n_1607_);
v_offset_1608_ = lean_ctor_get(v_val_1606_, 1);
lean_inc(v_offset_1608_);
v_var_1609_ = lean_ctor_get(v_val_1606_, 2);
lean_inc(v_var_1609_);
lean_dec_ref_known(v_val_1606_, 3);
v___x_1610_ = lean_nat_dec_eq(v_i_1590_, v_n_1607_);
lean_dec(v_n_1607_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1611_; lean_object* v___x_1613_; 
lean_dec(v_var_1609_);
lean_dec(v_offset_1608_);
v___x_1611_ = lean_box(v___x_1610_);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v___x_1611_);
v___x_1613_ = v___x_1599_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
else
{
uint8_t v___x_1615_; 
v___x_1615_ = lean_nat_dec_eq(v_offset_1591_, v_offset_1608_);
lean_dec(v_offset_1608_);
if (v___x_1615_ == 0)
{
lean_object* v___x_1616_; lean_object* v___x_1618_; 
lean_dec(v_var_1609_);
v___x_1616_ = lean_box(v___x_1615_);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v___x_1616_);
v___x_1618_ = v___x_1599_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___x_1616_);
v___x_1618_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
return v___x_1618_;
}
}
else
{
uint8_t v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1623_; 
v___x_1620_ = l_Lean_instBEqFVarId_beq(v_fvarId_1589_, v_var_1609_);
lean_dec(v_var_1609_);
v___x_1621_ = lean_box(v___x_1620_);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v___x_1621_);
v___x_1623_ = v___x_1599_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v___x_1621_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
}
else
{
uint8_t v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1628_; 
lean_dec(v_val_1606_);
v___x_1625_ = 0;
v___x_1626_ = lean_box(v___x_1625_);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v___x_1626_);
v___x_1628_ = v___x_1599_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
}
}
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
v_a_1631_ = lean_ctor_get(v___x_1596_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1596_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1596_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1596_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1631_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg___boxed(lean_object* v_fvarId_1639_, lean_object* v_i_1640_, lean_object* v_offset_1641_, lean_object* v_y_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_fvarId_1639_, v_i_1640_, v_offset_1641_, v_y_1642_, v_a_1643_);
lean_dec(v_a_1643_);
lean_dec(v_y_1642_);
lean_dec(v_offset_1641_);
lean_dec(v_i_1640_);
lean_dec(v_fvarId_1639_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(lean_object* v_fvarId_1646_, lean_object* v_i_1647_, lean_object* v_offset_1648_, lean_object* v_y_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_){
_start:
{
lean_object* v___x_1655_; 
v___x_1655_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_fvarId_1646_, v_i_1647_, v_offset_1648_, v_y_1649_, v_a_1651_);
return v___x_1655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___boxed(lean_object* v_fvarId_1656_, lean_object* v_i_1657_, lean_object* v_offset_1658_, lean_object* v_y_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset(v_fvarId_1656_, v_i_1657_, v_offset_1658_, v_y_1659_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_);
lean_dec(v_a_1663_);
lean_dec_ref(v_a_1662_);
lean_dec(v_a_1661_);
lean_dec_ref(v_a_1660_);
lean_dec(v_y_1659_);
lean_dec(v_offset_1658_);
lean_dec(v_i_1657_);
lean_dec(v_fvarId_1656_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(lean_object* v_msg_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v_toApplicative_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1708_; 
v___x_1672_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0);
v___x_1673_ = l_StateRefT_x27_instMonad___redArg(v___x_1672_);
v_toApplicative_1674_ = lean_ctor_get(v___x_1673_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1673_);
if (v_isSharedCheck_1708_ == 0)
{
lean_object* v_unused_1709_; 
v_unused_1709_ = lean_ctor_get(v___x_1673_, 1);
lean_dec(v_unused_1709_);
v___x_1676_ = v___x_1673_;
v_isShared_1677_ = v_isSharedCheck_1708_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_toApplicative_1674_);
lean_dec(v___x_1673_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1708_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v_toFunctor_1678_; lean_object* v_toSeq_1679_; lean_object* v_toSeqLeft_1680_; lean_object* v_toSeqRight_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1706_; 
v_toFunctor_1678_ = lean_ctor_get(v_toApplicative_1674_, 0);
v_toSeq_1679_ = lean_ctor_get(v_toApplicative_1674_, 2);
v_toSeqLeft_1680_ = lean_ctor_get(v_toApplicative_1674_, 3);
v_toSeqRight_1681_ = lean_ctor_get(v_toApplicative_1674_, 4);
v_isSharedCheck_1706_ = !lean_is_exclusive(v_toApplicative_1674_);
if (v_isSharedCheck_1706_ == 0)
{
lean_object* v_unused_1707_; 
v_unused_1707_ = lean_ctor_get(v_toApplicative_1674_, 1);
lean_dec(v_unused_1707_);
v___x_1683_ = v_toApplicative_1674_;
v_isShared_1684_ = v_isSharedCheck_1706_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_toSeqRight_1681_);
lean_inc(v_toSeqLeft_1680_);
lean_inc(v_toSeq_1679_);
lean_inc(v_toFunctor_1678_);
lean_dec(v_toApplicative_1674_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1706_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___f_1685_; lean_object* v___f_1686_; lean_object* v___f_1687_; lean_object* v___f_1688_; lean_object* v___x_1689_; lean_object* v___f_1690_; lean_object* v___f_1691_; lean_object* v___f_1692_; lean_object* v___x_1694_; 
v___f_1685_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1));
v___f_1686_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1678_);
v___f_1687_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1687_, 0, v_toFunctor_1678_);
v___f_1688_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1688_, 0, v_toFunctor_1678_);
v___x_1689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1689_, 0, v___f_1687_);
lean_ctor_set(v___x_1689_, 1, v___f_1688_);
v___f_1690_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1690_, 0, v_toSeqRight_1681_);
v___f_1691_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1691_, 0, v_toSeqLeft_1680_);
v___f_1692_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1692_, 0, v_toSeq_1679_);
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 4, v___f_1690_);
lean_ctor_set(v___x_1683_, 3, v___f_1691_);
lean_ctor_set(v___x_1683_, 2, v___f_1692_);
lean_ctor_set(v___x_1683_, 1, v___f_1685_);
lean_ctor_set(v___x_1683_, 0, v___x_1689_);
v___x_1694_ = v___x_1683_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v___x_1689_);
lean_ctor_set(v_reuseFailAlloc_1705_, 1, v___f_1685_);
lean_ctor_set(v_reuseFailAlloc_1705_, 2, v___f_1692_);
lean_ctor_set(v_reuseFailAlloc_1705_, 3, v___f_1691_);
lean_ctor_set(v_reuseFailAlloc_1705_, 4, v___f_1690_);
v___x_1694_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
lean_object* v___x_1696_; 
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 1, v___f_1686_);
lean_ctor_set(v___x_1676_, 0, v___x_1694_);
v___x_1696_ = v___x_1676_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v___x_1694_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v___f_1686_);
v___x_1696_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
lean_object* v___x_1697_; uint8_t v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___f_1701_; lean_object* v___x_1058__overap_1702_; lean_object* v___x_1703_; 
v___x_1697_ = l_StateRefT_x27_instMonad___redArg(v___x_1696_);
v___x_1698_ = 0;
v___x_1699_ = lean_box(v___x_1698_);
v___x_1700_ = l_instInhabitedOfMonad___redArg(v___x_1697_, v___x_1699_);
v___f_1701_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1701_, 0, v___x_1700_);
v___x_1058__overap_1702_ = lean_panic_fn_borrowed(v___f_1701_, v_msg_1666_);
lean_dec_ref(v___f_1701_);
lean_inc(v___y_1670_);
lean_inc_ref(v___y_1669_);
lean_inc(v___y_1668_);
lean_inc_ref(v___y_1667_);
v___x_1703_ = lean_apply_5(v___x_1058__overap_1702_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, lean_box(0));
return v___x_1703_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0___boxed(lean_object* v_msg_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_){
_start:
{
lean_object* v_res_1716_; 
v_res_1716_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(v_msg_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
return v_res_1716_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1718_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets_spec__1___closed__1));
v___x_1719_ = lean_unsigned_to_nat(13u);
v___x_1720_ = lean_unsigned_to_nat(174u);
v___x_1721_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__0));
v___x_1722_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_1723_ = l_mkPanicMessageWithDecl(v___x_1722_, v___x_1721_, v___x_1720_, v___x_1719_, v___x_1718_);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(lean_object* v_x_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1730_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___closed__1);
v___x_1731_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__0(v___x_1730_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_);
return v___x_1731_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0___boxed(lean_object* v_x_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v_res_1738_; 
v_res_1738_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v_x_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec_ref(v_x_1732_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(lean_object* v_selfId_1739_, lean_object* v_as_1740_, size_t v_sz_1741_, size_t v_i_1742_, lean_object* v_b_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_){
_start:
{
lean_object* v_a_1750_; uint8_t v___x_1754_; 
v___x_1754_ = lean_usize_dec_lt(v_i_1742_, v_sz_1741_);
if (v___x_1754_ == 0)
{
lean_object* v___x_1755_; 
v___x_1755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1755_, 0, v_b_1743_);
return v___x_1755_;
}
else
{
lean_object* v_fst_1756_; lean_object* v_snd_1757_; lean_object* v___x_1759_; uint8_t v_isShared_1760_; uint8_t v_isSharedCheck_1821_; 
v_fst_1756_ = lean_ctor_get(v_b_1743_, 0);
v_snd_1757_ = lean_ctor_get(v_b_1743_, 1);
v_isSharedCheck_1821_ = !lean_is_exclusive(v_b_1743_);
if (v_isSharedCheck_1821_ == 0)
{
v___x_1759_ = v_b_1743_;
v_isShared_1760_ = v_isSharedCheck_1821_;
goto v_resetjp_1758_;
}
else
{
lean_inc(v_snd_1757_);
lean_inc(v_fst_1756_);
lean_dec(v_b_1743_);
v___x_1759_ = lean_box(0);
v_isShared_1760_ = v_isSharedCheck_1821_;
goto v_resetjp_1758_;
}
v_resetjp_1758_:
{
lean_object* v_a_1761_; lean_object* v___y_1763_; 
v_a_1761_ = lean_array_uget_borrowed(v_as_1740_, v_i_1742_);
switch(lean_obj_tag(v_a_1761_))
{
case 0:
{
lean_object* v_decl_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v_decl_1782_ = lean_ctor_get(v_a_1761_, 0);
lean_inc_ref(v_decl_1782_);
v___x_1783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1783_, 0, v_decl_1782_);
v___x_1784_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v___x_1783_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec_ref_known(v___x_1783_, 1);
v___y_1763_ = v___x_1784_;
goto v___jp_1762_;
}
case 1:
{
lean_object* v_decl_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v_decl_1785_ = lean_ctor_get(v_a_1761_, 0);
lean_inc_ref(v_decl_1785_);
v___x_1786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1786_, 0, v_decl_1785_);
v___x_1787_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v___x_1786_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec_ref_known(v___x_1786_, 1);
v___y_1763_ = v___x_1787_;
goto v___jp_1762_;
}
case 2:
{
lean_object* v_decl_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; 
v_decl_1788_ = lean_ctor_get(v_a_1761_, 0);
lean_inc_ref(v_decl_1788_);
v___x_1789_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1789_, 0, v_decl_1788_);
v___x_1790_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v___x_1789_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec_ref_known(v___x_1789_, 1);
v___y_1763_ = v___x_1790_;
goto v___jp_1762_;
}
case 3:
{
lean_object* v_i_1791_; lean_object* v_y_1792_; lean_object* v___x_1793_; 
v_i_1791_ = lean_ctor_get(v_a_1761_, 1);
v_y_1792_ = lean_ctor_get(v_a_1761_, 2);
v___x_1793_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_selfId_1739_, v_i_1791_, v_y_1792_, v___y_1745_);
v___y_1763_ = v___x_1793_;
goto v___jp_1762_;
}
case 4:
{
lean_object* v_i_1794_; lean_object* v_y_1795_; lean_object* v___x_1796_; 
v_i_1794_ = lean_ctor_get(v_a_1761_, 1);
v_y_1795_ = lean_ctor_get(v_a_1761_, 2);
v___x_1796_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfUset___redArg(v_selfId_1739_, v_i_1794_, v_y_1795_, v___y_1745_);
v___y_1763_ = v___x_1796_;
goto v___jp_1762_;
}
case 5:
{
lean_object* v_i_1797_; lean_object* v_offset_1798_; lean_object* v_y_1799_; lean_object* v___x_1800_; 
v_i_1797_ = lean_ctor_get(v_a_1761_, 1);
v_offset_1798_ = lean_ctor_get(v_a_1761_, 2);
v_y_1799_ = lean_ctor_get(v_a_1761_, 3);
v___x_1800_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfSset___redArg(v_selfId_1739_, v_i_1797_, v_offset_1798_, v_y_1799_, v___y_1745_);
v___y_1763_ = v___x_1800_;
goto v___jp_1762_;
}
case 6:
{
lean_object* v_fvarId_1801_; lean_object* v_cidx_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v_fvarId_1801_ = lean_ctor_get(v_a_1761_, 0);
v_cidx_1802_ = lean_ctor_get(v_a_1761_, 1);
lean_inc(v_cidx_1802_);
lean_inc(v_fvarId_1801_);
v___x_1803_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1803_, 0, v_fvarId_1801_);
lean_ctor_set(v___x_1803_, 1, v_cidx_1802_);
v___x_1804_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v___x_1803_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec_ref_known(v___x_1803_, 2);
v___y_1763_ = v___x_1804_;
goto v___jp_1762_;
}
case 7:
{
lean_object* v_fvarId_1805_; lean_object* v_n_1806_; uint8_t v_check_1807_; uint8_t v_persistent_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_fvarId_1805_ = lean_ctor_get(v_a_1761_, 0);
v_n_1806_ = lean_ctor_get(v_a_1761_, 1);
v_check_1807_ = lean_ctor_get_uint8(v_a_1761_, sizeof(void*)*2);
v_persistent_1808_ = lean_ctor_get_uint8(v_a_1761_, sizeof(void*)*2 + 1);
lean_inc(v_n_1806_);
lean_inc(v_fvarId_1805_);
v___x_1809_ = lean_alloc_ctor(7, 2, 2);
lean_ctor_set(v___x_1809_, 0, v_fvarId_1805_);
lean_ctor_set(v___x_1809_, 1, v_n_1806_);
lean_ctor_set_uint8(v___x_1809_, sizeof(void*)*2, v_check_1807_);
lean_ctor_set_uint8(v___x_1809_, sizeof(void*)*2 + 1, v_persistent_1808_);
v___x_1810_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v___x_1809_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec_ref_known(v___x_1809_, 2);
v___y_1763_ = v___x_1810_;
goto v___jp_1762_;
}
case 8:
{
lean_object* v_fvarId_1811_; lean_object* v_n_1812_; uint8_t v_check_1813_; uint8_t v_persistent_1814_; lean_object* v_objs_x3f_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; 
v_fvarId_1811_ = lean_ctor_get(v_a_1761_, 0);
v_n_1812_ = lean_ctor_get(v_a_1761_, 1);
v_check_1813_ = lean_ctor_get_uint8(v_a_1761_, sizeof(void*)*3);
v_persistent_1814_ = lean_ctor_get_uint8(v_a_1761_, sizeof(void*)*3 + 1);
v_objs_x3f_1815_ = lean_ctor_get(v_a_1761_, 2);
lean_inc(v_objs_x3f_1815_);
lean_inc(v_n_1812_);
lean_inc(v_fvarId_1811_);
v___x_1816_ = lean_alloc_ctor(8, 3, 2);
lean_ctor_set(v___x_1816_, 0, v_fvarId_1811_);
lean_ctor_set(v___x_1816_, 1, v_n_1812_);
lean_ctor_set(v___x_1816_, 2, v_objs_x3f_1815_);
lean_ctor_set_uint8(v___x_1816_, sizeof(void*)*3, v_check_1813_);
lean_ctor_set_uint8(v___x_1816_, sizeof(void*)*3 + 1, v_persistent_1814_);
v___x_1817_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v___x_1816_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec_ref_known(v___x_1816_, 3);
v___y_1763_ = v___x_1817_;
goto v___jp_1762_;
}
default: 
{
lean_object* v_fvarId_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v_fvarId_1818_ = lean_ctor_get(v_a_1761_, 0);
lean_inc(v_fvarId_1818_);
v___x_1819_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_1819_, 0, v_fvarId_1818_);
v___x_1820_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___lam__0(v___x_1819_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
lean_dec_ref_known(v___x_1819_, 1);
v___y_1763_ = v___x_1820_;
goto v___jp_1762_;
}
}
v___jp_1762_:
{
if (lean_obj_tag(v___y_1763_) == 0)
{
lean_object* v_a_1764_; uint8_t v___x_1765_; 
v_a_1764_ = lean_ctor_get(v___y_1763_, 0);
lean_inc(v_a_1764_);
lean_dec_ref_known(v___y_1763_, 1);
v___x_1765_ = lean_unbox(v_a_1764_);
lean_dec(v_a_1764_);
if (v___x_1765_ == 0)
{
lean_object* v___x_1766_; lean_object* v___x_1768_; 
lean_inc(v_a_1761_);
v___x_1766_ = lean_array_push(v_fst_1756_, v_a_1761_);
if (v_isShared_1760_ == 0)
{
lean_ctor_set(v___x_1759_, 0, v___x_1766_);
v___x_1768_ = v___x_1759_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v___x_1766_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_snd_1757_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
v_a_1750_ = v___x_1768_;
goto v___jp_1749_;
}
}
else
{
lean_object* v___x_1770_; lean_object* v___x_1772_; 
lean_inc(v_a_1761_);
v___x_1770_ = lean_array_push(v_snd_1757_, v_a_1761_);
if (v_isShared_1760_ == 0)
{
lean_ctor_set(v___x_1759_, 1, v___x_1770_);
v___x_1772_ = v___x_1759_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_fst_1756_);
lean_ctor_set(v_reuseFailAlloc_1773_, 1, v___x_1770_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
v_a_1750_ = v___x_1772_;
goto v___jp_1749_;
}
}
}
else
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1781_; 
lean_del_object(v___x_1759_);
lean_dec(v_snd_1757_);
lean_dec(v_fst_1756_);
v_a_1774_ = lean_ctor_get(v___y_1763_, 0);
v_isSharedCheck_1781_ = !lean_is_exclusive(v___y_1763_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1776_ = v___y_1763_;
v_isShared_1777_ = v_isSharedCheck_1781_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___y_1763_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1781_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1779_; 
if (v_isShared_1777_ == 0)
{
v___x_1779_ = v___x_1776_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_a_1774_);
v___x_1779_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
return v___x_1779_;
}
}
}
}
}
}
v___jp_1749_:
{
size_t v___x_1751_; size_t v___x_1752_; 
v___x_1751_ = ((size_t)1ULL);
v___x_1752_ = lean_usize_add(v_i_1742_, v___x_1751_);
v_i_1742_ = v___x_1752_;
v_b_1743_ = v_a_1750_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1___boxed(lean_object* v_selfId_1822_, lean_object* v_as_1823_, lean_object* v_sz_1824_, lean_object* v_i_1825_, lean_object* v_b_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
size_t v_sz_boxed_1832_; size_t v_i_boxed_1833_; lean_object* v_res_1834_; 
v_sz_boxed_1832_ = lean_unbox_usize(v_sz_1824_);
lean_dec(v_sz_1824_);
v_i_boxed_1833_ = lean_unbox_usize(v_i_1825_);
lean_dec(v_i_1825_);
v_res_1834_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(v_selfId_1822_, v_as_1823_, v_sz_boxed_1832_, v_i_boxed_1833_, v_b_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_);
lean_dec(v___y_1830_);
lean_dec_ref(v___y_1829_);
lean_dec(v___y_1828_);
lean_dec_ref(v___y_1827_);
lean_dec_ref(v_as_1823_);
lean_dec(v_selfId_1822_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(lean_object* v_selfId_1837_, lean_object* v_sets_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_){
_start:
{
lean_object* v___x_1844_; size_t v_sz_1845_; size_t v___x_1846_; lean_object* v___x_1847_; 
v___x_1844_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___closed__0));
v_sz_1845_ = lean_array_size(v_sets_1838_);
v___x_1846_ = ((size_t)0ULL);
v___x_1847_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets_spec__1(v_selfId_1837_, v_sets_1838_, v_sz_1845_, v___x_1846_, v___x_1844_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_);
if (lean_obj_tag(v___x_1847_) == 0)
{
lean_object* v_a_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1864_; 
v_a_1848_ = lean_ctor_get(v___x_1847_, 0);
v_isSharedCheck_1864_ = !lean_is_exclusive(v___x_1847_);
if (v_isSharedCheck_1864_ == 0)
{
v___x_1850_ = v___x_1847_;
v_isShared_1851_ = v_isSharedCheck_1864_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_a_1848_);
lean_dec(v___x_1847_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1864_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v_fst_1852_; lean_object* v_snd_1853_; lean_object* v___x_1855_; uint8_t v_isShared_1856_; uint8_t v_isSharedCheck_1863_; 
v_fst_1852_ = lean_ctor_get(v_a_1848_, 0);
v_snd_1853_ = lean_ctor_get(v_a_1848_, 1);
v_isSharedCheck_1863_ = !lean_is_exclusive(v_a_1848_);
if (v_isSharedCheck_1863_ == 0)
{
v___x_1855_ = v_a_1848_;
v_isShared_1856_ = v_isSharedCheck_1863_;
goto v_resetjp_1854_;
}
else
{
lean_inc(v_snd_1853_);
lean_inc(v_fst_1852_);
lean_dec(v_a_1848_);
v___x_1855_ = lean_box(0);
v_isShared_1856_ = v_isSharedCheck_1863_;
goto v_resetjp_1854_;
}
v_resetjp_1854_:
{
lean_object* v___x_1858_; 
if (v_isShared_1856_ == 0)
{
lean_ctor_set(v___x_1855_, 1, v_fst_1852_);
lean_ctor_set(v___x_1855_, 0, v_snd_1853_);
v___x_1858_ = v___x_1855_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v_snd_1853_);
lean_ctor_set(v_reuseFailAlloc_1862_, 1, v_fst_1852_);
v___x_1858_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
lean_object* v___x_1860_; 
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 0, v___x_1858_);
v___x_1860_ = v___x_1850_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1858_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
}
}
}
else
{
return v___x_1847_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets___boxed(lean_object* v_selfId_1865_, lean_object* v_sets_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_){
_start:
{
lean_object* v_res_1872_; 
v_res_1872_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(v_selfId_1865_, v_sets_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
lean_dec(v_a_1870_);
lean_dec_ref(v_a_1869_);
lean_dec(v_a_1868_);
lean_dec_ref(v_a_1867_);
lean_dec_ref(v_sets_1866_);
lean_dec(v_selfId_1865_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(lean_object* v_fst_1873_, lean_object* v_snd_1874_, lean_object* v_x_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; 
v___x_1881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1881_, 0, v_fst_1873_);
lean_ctor_set(v___x_1881_, 1, v_snd_1874_);
v___x_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1881_);
v___x_1883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1882_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0___boxed(lean_object* v_fst_1884_, lean_object* v_snd_1885_, lean_object* v_x_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
lean_object* v_res_1892_; 
v_res_1892_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1884_, v_snd_1885_, v_x_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec_ref(v_x_1886_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(lean_object* v_target_1893_, lean_object* v_a_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_){
_start:
{
lean_object* v___y_1901_; lean_object* v_snd_1921_; 
v_snd_1921_ = lean_ctor_get(v_a_1894_, 1);
lean_inc(v_snd_1921_);
switch(lean_obj_tag(v_snd_1921_))
{
case 0:
{
lean_object* v_fst_1922_; lean_object* v_decl_1923_; lean_object* v_k_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; 
v_fst_1922_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1922_);
lean_dec_ref(v_a_1894_);
v_decl_1923_ = lean_ctor_get(v_snd_1921_, 0);
v_k_1924_ = lean_ctor_get(v_snd_1921_, 1);
lean_inc_ref(v_k_1924_);
lean_inc_ref(v_decl_1923_);
v___x_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1925_, 0, v_decl_1923_);
lean_ctor_set(v___x_1925_, 1, v_k_1924_);
v___x_1926_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1922_, v_snd_1921_, v___x_1925_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1925_, 2);
v___y_1901_ = v___x_1926_;
goto v___jp_1900_;
}
case 1:
{
lean_object* v_fst_1927_; lean_object* v_decl_1928_; lean_object* v_k_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v_fst_1927_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1927_);
lean_dec_ref(v_a_1894_);
v_decl_1928_ = lean_ctor_get(v_snd_1921_, 0);
v_k_1929_ = lean_ctor_get(v_snd_1921_, 1);
lean_inc_ref(v_k_1929_);
lean_inc_ref(v_decl_1928_);
v___x_1930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1930_, 0, v_decl_1928_);
lean_ctor_set(v___x_1930_, 1, v_k_1929_);
v___x_1931_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1927_, v_snd_1921_, v___x_1930_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1930_, 2);
v___y_1901_ = v___x_1931_;
goto v___jp_1900_;
}
case 2:
{
lean_object* v_fst_1932_; lean_object* v_decl_1933_; lean_object* v_k_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v_fst_1932_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1932_);
lean_dec_ref(v_a_1894_);
v_decl_1933_ = lean_ctor_get(v_snd_1921_, 0);
v_k_1934_ = lean_ctor_get(v_snd_1921_, 1);
lean_inc_ref(v_k_1934_);
lean_inc_ref(v_decl_1933_);
v___x_1935_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1935_, 0, v_decl_1933_);
lean_ctor_set(v___x_1935_, 1, v_k_1934_);
v___x_1936_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1932_, v_snd_1921_, v___x_1935_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1935_, 2);
v___y_1901_ = v___x_1936_;
goto v___jp_1900_;
}
case 3:
{
lean_object* v_fst_1937_; lean_object* v_fvarId_1938_; lean_object* v_args_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
v_fst_1937_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1937_);
lean_dec_ref(v_a_1894_);
v_fvarId_1938_ = lean_ctor_get(v_snd_1921_, 0);
v_args_1939_ = lean_ctor_get(v_snd_1921_, 1);
lean_inc_ref(v_args_1939_);
lean_inc(v_fvarId_1938_);
v___x_1940_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1940_, 0, v_fvarId_1938_);
lean_ctor_set(v___x_1940_, 1, v_args_1939_);
v___x_1941_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1937_, v_snd_1921_, v___x_1940_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1940_, 2);
v___y_1901_ = v___x_1941_;
goto v___jp_1900_;
}
case 4:
{
lean_object* v_fst_1942_; lean_object* v_cases_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v_fst_1942_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1942_);
lean_dec_ref(v_a_1894_);
v_cases_1943_ = lean_ctor_get(v_snd_1921_, 0);
lean_inc_ref(v_cases_1943_);
v___x_1944_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1944_, 0, v_cases_1943_);
v___x_1945_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1942_, v_snd_1921_, v___x_1944_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1944_, 1);
v___y_1901_ = v___x_1945_;
goto v___jp_1900_;
}
case 5:
{
lean_object* v_fst_1946_; lean_object* v_fvarId_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v_fst_1946_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1946_);
lean_dec_ref(v_a_1894_);
v_fvarId_1947_ = lean_ctor_get(v_snd_1921_, 0);
lean_inc(v_fvarId_1947_);
v___x_1948_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1948_, 0, v_fvarId_1947_);
v___x_1949_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1946_, v_snd_1921_, v___x_1948_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1948_, 1);
v___y_1901_ = v___x_1949_;
goto v___jp_1900_;
}
case 6:
{
lean_object* v_fst_1950_; lean_object* v_type_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; 
v_fst_1950_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1950_);
lean_dec_ref(v_a_1894_);
v_type_1951_ = lean_ctor_get(v_snd_1921_, 0);
lean_inc_ref(v_type_1951_);
v___x_1952_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1952_, 0, v_type_1951_);
v___x_1953_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1950_, v_snd_1921_, v___x_1952_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1952_, 1);
v___y_1901_ = v___x_1953_;
goto v___jp_1900_;
}
case 9:
{
lean_object* v_fst_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1972_; 
v_fst_1954_ = lean_ctor_get(v_a_1894_, 0);
v_isSharedCheck_1972_ = !lean_is_exclusive(v_a_1894_);
if (v_isSharedCheck_1972_ == 0)
{
lean_object* v_unused_1973_; 
v_unused_1973_ = lean_ctor_get(v_a_1894_, 1);
lean_dec(v_unused_1973_);
v___x_1956_ = v_a_1894_;
v_isShared_1957_ = v_isSharedCheck_1972_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_fst_1954_);
lean_dec(v_a_1894_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1972_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v_fvarId_1958_; lean_object* v_k_1959_; uint8_t v___x_1960_; 
v_fvarId_1958_ = lean_ctor_get(v_snd_1921_, 0);
v_k_1959_ = lean_ctor_get(v_snd_1921_, 5);
v___x_1960_ = l_Lean_instBEqFVarId_beq(v_target_1893_, v_fvarId_1958_);
if (v___x_1960_ == 0)
{
lean_object* v___x_1962_; 
if (v_isShared_1957_ == 0)
{
v___x_1962_ = v___x_1956_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v_fst_1954_);
lean_ctor_set(v_reuseFailAlloc_1964_, 1, v_snd_1921_);
v___x_1962_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
lean_object* v___x_1963_; 
v___x_1963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1962_);
return v___x_1963_;
}
}
else
{
uint8_t v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1969_; 
lean_inc_ref(v_k_1959_);
v___x_1965_ = 1;
v___x_1966_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1965_, v_snd_1921_);
lean_dec_ref_known(v_snd_1921_, 6);
v___x_1967_ = lean_array_push(v_fst_1954_, v___x_1966_);
if (v_isShared_1957_ == 0)
{
lean_ctor_set(v___x_1956_, 1, v_k_1959_);
lean_ctor_set(v___x_1956_, 0, v___x_1967_);
v___x_1969_ = v___x_1956_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v___x_1967_);
lean_ctor_set(v_reuseFailAlloc_1971_, 1, v_k_1959_);
v___x_1969_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
v_a_1894_ = v___x_1969_;
goto _start;
}
}
}
}
case 10:
{
lean_object* v_fst_1974_; lean_object* v_fvarId_1975_; lean_object* v_cidx_1976_; lean_object* v_k_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; 
v_fst_1974_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1974_);
lean_dec_ref(v_a_1894_);
v_fvarId_1975_ = lean_ctor_get(v_snd_1921_, 0);
v_cidx_1976_ = lean_ctor_get(v_snd_1921_, 1);
v_k_1977_ = lean_ctor_get(v_snd_1921_, 2);
lean_inc_ref(v_k_1977_);
lean_inc(v_cidx_1976_);
lean_inc(v_fvarId_1975_);
v___x_1978_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1978_, 0, v_fvarId_1975_);
lean_ctor_set(v___x_1978_, 1, v_cidx_1976_);
lean_ctor_set(v___x_1978_, 2, v_k_1977_);
v___x_1979_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1974_, v_snd_1921_, v___x_1978_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1978_, 3);
v___y_1901_ = v___x_1979_;
goto v___jp_1900_;
}
case 11:
{
lean_object* v_fst_1980_; lean_object* v_fvarId_1981_; lean_object* v_n_1982_; uint8_t v_check_1983_; uint8_t v_persistent_1984_; lean_object* v_k_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; 
v_fst_1980_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1980_);
lean_dec_ref(v_a_1894_);
v_fvarId_1981_ = lean_ctor_get(v_snd_1921_, 0);
v_n_1982_ = lean_ctor_get(v_snd_1921_, 1);
v_check_1983_ = lean_ctor_get_uint8(v_snd_1921_, sizeof(void*)*3);
v_persistent_1984_ = lean_ctor_get_uint8(v_snd_1921_, sizeof(void*)*3 + 1);
v_k_1985_ = lean_ctor_get(v_snd_1921_, 2);
lean_inc_ref(v_k_1985_);
lean_inc(v_n_1982_);
lean_inc(v_fvarId_1981_);
v___x_1986_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_1986_, 0, v_fvarId_1981_);
lean_ctor_set(v___x_1986_, 1, v_n_1982_);
lean_ctor_set(v___x_1986_, 2, v_k_1985_);
lean_ctor_set_uint8(v___x_1986_, sizeof(void*)*3, v_check_1983_);
lean_ctor_set_uint8(v___x_1986_, sizeof(void*)*3 + 1, v_persistent_1984_);
v___x_1987_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1980_, v_snd_1921_, v___x_1986_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1986_, 3);
v___y_1901_ = v___x_1987_;
goto v___jp_1900_;
}
case 12:
{
lean_object* v_fst_1988_; lean_object* v_fvarId_1989_; lean_object* v_n_1990_; uint8_t v_check_1991_; uint8_t v_persistent_1992_; lean_object* v_objs_x3f_1993_; lean_object* v_k_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v_fst_1988_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1988_);
lean_dec_ref(v_a_1894_);
v_fvarId_1989_ = lean_ctor_get(v_snd_1921_, 0);
v_n_1990_ = lean_ctor_get(v_snd_1921_, 1);
v_check_1991_ = lean_ctor_get_uint8(v_snd_1921_, sizeof(void*)*4);
v_persistent_1992_ = lean_ctor_get_uint8(v_snd_1921_, sizeof(void*)*4 + 1);
v_objs_x3f_1993_ = lean_ctor_get(v_snd_1921_, 2);
v_k_1994_ = lean_ctor_get(v_snd_1921_, 3);
lean_inc_ref(v_k_1994_);
lean_inc(v_objs_x3f_1993_);
lean_inc(v_n_1990_);
lean_inc(v_fvarId_1989_);
v___x_1995_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_1995_, 0, v_fvarId_1989_);
lean_ctor_set(v___x_1995_, 1, v_n_1990_);
lean_ctor_set(v___x_1995_, 2, v_objs_x3f_1993_);
lean_ctor_set(v___x_1995_, 3, v_k_1994_);
lean_ctor_set_uint8(v___x_1995_, sizeof(void*)*4, v_check_1991_);
lean_ctor_set_uint8(v___x_1995_, sizeof(void*)*4 + 1, v_persistent_1992_);
v___x_1996_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1988_, v_snd_1921_, v___x_1995_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_1995_, 4);
v___y_1901_ = v___x_1996_;
goto v___jp_1900_;
}
case 13:
{
lean_object* v_fst_1997_; lean_object* v_fvarId_1998_; lean_object* v_k_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v_fst_1997_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_fst_1997_);
lean_dec_ref(v_a_1894_);
v_fvarId_1998_ = lean_ctor_get(v_snd_1921_, 0);
v_k_1999_ = lean_ctor_get(v_snd_1921_, 1);
lean_inc_ref(v_k_1999_);
lean_inc(v_fvarId_1998_);
v___x_2000_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_2000_, 0, v_fvarId_1998_);
lean_ctor_set(v___x_2000_, 1, v_k_1999_);
v___x_2001_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___lam__0(v_fst_1997_, v_snd_1921_, v___x_2000_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
lean_dec_ref_known(v___x_2000_, 2);
v___y_1901_ = v___x_2001_;
goto v___jp_1900_;
}
default: 
{
lean_object* v_fst_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2020_; 
v_fst_2002_ = lean_ctor_get(v_a_1894_, 0);
v_isSharedCheck_2020_ = !lean_is_exclusive(v_a_1894_);
if (v_isSharedCheck_2020_ == 0)
{
lean_object* v_unused_2021_; 
v_unused_2021_ = lean_ctor_get(v_a_1894_, 1);
lean_dec(v_unused_2021_);
v___x_2004_ = v_a_1894_;
v_isShared_2005_ = v_isSharedCheck_2020_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_fst_2002_);
lean_dec(v_a_1894_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2020_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v_fvarId_2006_; lean_object* v_k_2007_; uint8_t v___x_2008_; 
v_fvarId_2006_ = lean_ctor_get(v_snd_1921_, 0);
v_k_2007_ = lean_ctor_get(v_snd_1921_, 3);
v___x_2008_ = l_Lean_instBEqFVarId_beq(v_target_1893_, v_fvarId_2006_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2010_; 
if (v_isShared_2005_ == 0)
{
v___x_2010_ = v___x_2004_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_fst_2002_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v_snd_1921_);
v___x_2010_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
lean_object* v___x_2011_; 
v___x_2011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
return v___x_2011_;
}
}
else
{
uint8_t v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2017_; 
lean_inc_ref(v_k_2007_);
v___x_2013_ = 1;
v___x_2014_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_2013_, v_snd_1921_);
lean_dec(v_snd_1921_);
v___x_2015_ = lean_array_push(v_fst_2002_, v___x_2014_);
if (v_isShared_2005_ == 0)
{
lean_ctor_set(v___x_2004_, 1, v_k_2007_);
lean_ctor_set(v___x_2004_, 0, v___x_2015_);
v___x_2017_ = v___x_2004_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2019_, 1, v_k_2007_);
v___x_2017_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
v_a_1894_ = v___x_2017_;
goto _start;
}
}
}
}
}
v___jp_1900_:
{
if (lean_obj_tag(v___y_1901_) == 0)
{
lean_object* v_a_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1912_; 
v_a_1902_ = lean_ctor_get(v___y_1901_, 0);
v_isSharedCheck_1912_ = !lean_is_exclusive(v___y_1901_);
if (v_isSharedCheck_1912_ == 0)
{
v___x_1904_ = v___y_1901_;
v_isShared_1905_ = v_isSharedCheck_1912_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_a_1902_);
lean_dec(v___y_1901_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1912_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
if (lean_obj_tag(v_a_1902_) == 0)
{
lean_object* v_a_1906_; lean_object* v___x_1908_; 
v_a_1906_ = lean_ctor_get(v_a_1902_, 0);
lean_inc(v_a_1906_);
lean_dec_ref_known(v_a_1902_, 1);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 0, v_a_1906_);
v___x_1908_ = v___x_1904_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v_a_1906_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
else
{
lean_object* v_a_1910_; 
lean_del_object(v___x_1904_);
v_a_1910_ = lean_ctor_get(v_a_1902_, 0);
lean_inc(v_a_1910_);
lean_dec_ref_known(v_a_1902_, 1);
v_a_1894_ = v_a_1910_;
goto _start;
}
}
}
else
{
lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1920_; 
v_a_1913_ = lean_ctor_get(v___y_1901_, 0);
v_isSharedCheck_1920_ = !lean_is_exclusive(v___y_1901_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1915_ = v___y_1901_;
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_dec(v___y_1901_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1918_; 
if (v_isShared_1916_ == 0)
{
v___x_1918_ = v___x_1915_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_a_1913_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg___boxed(lean_object* v_target_2022_, lean_object* v_a_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_2022_, v_a_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_);
lean_dec(v___y_2027_);
lean_dec_ref(v___y_2026_);
lean_dec(v___y_2025_);
lean_dec_ref(v___y_2024_);
lean_dec(v_target_2022_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(lean_object* v_target_2030_, lean_object* v_k_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v_sets_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
v_sets_2037_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_2038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2038_, 0, v_sets_2037_);
lean_ctor_set(v___x_2038_, 1, v_k_2031_);
v___x_2039_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_2030_, v___x_2038_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
if (lean_obj_tag(v___x_2039_) == 0)
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2056_; 
v_a_2040_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2056_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2056_ == 0)
{
v___x_2042_ = v___x_2039_;
v_isShared_2043_ = v_isSharedCheck_2056_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_2039_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2056_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v_fst_2044_; lean_object* v_snd_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2055_; 
v_fst_2044_ = lean_ctor_get(v_a_2040_, 0);
v_snd_2045_ = lean_ctor_get(v_a_2040_, 1);
v_isSharedCheck_2055_ = !lean_is_exclusive(v_a_2040_);
if (v_isSharedCheck_2055_ == 0)
{
v___x_2047_ = v_a_2040_;
v_isShared_2048_ = v_isSharedCheck_2055_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_snd_2045_);
lean_inc(v_fst_2044_);
lean_dec(v_a_2040_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2055_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___x_2050_; 
if (v_isShared_2048_ == 0)
{
v___x_2050_ = v___x_2047_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v_fst_2044_);
lean_ctor_set(v_reuseFailAlloc_2054_, 1, v_snd_2045_);
v___x_2050_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
lean_object* v___x_2052_; 
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 0, v___x_2050_);
v___x_2052_ = v___x_2042_;
goto v_reusejp_2051_;
}
else
{
lean_object* v_reuseFailAlloc_2053_; 
v_reuseFailAlloc_2053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2053_, 0, v___x_2050_);
v___x_2052_ = v_reuseFailAlloc_2053_;
goto v_reusejp_2051_;
}
v_reusejp_2051_:
{
return v___x_2052_;
}
}
}
}
}
else
{
return v___x_2039_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets___boxed(lean_object* v_target_2057_, lean_object* v_k_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_){
_start:
{
lean_object* v_res_2064_; 
v_res_2064_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(v_target_2057_, v_k_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_);
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_target_2057_);
return v_res_2064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(lean_object* v_target_2065_, lean_object* v_inst_2066_, lean_object* v_a_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_){
_start:
{
lean_object* v___x_2073_; 
v___x_2073_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___redArg(v_target_2065_, v_a_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
return v___x_2073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0___boxed(lean_object* v_target_2074_, lean_object* v_inst_2075_, lean_object* v_a_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets_spec__0(v_target_2074_, v_inst_2075_, v_a_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec(v_target_2074_);
return v_res_2082_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2089_ = lean_box(0);
v___x_2090_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__3));
v___x_2091_ = l_Lean_Expr_const___override(v___x_2090_, v___x_2089_);
return v___x_2091_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(lean_object* v_upperBound_2092_, lean_object* v_mask_2093_, lean_object* v_origAllocId_2094_, lean_object* v_a_2095_, lean_object* v_b_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_){
_start:
{
lean_object* v_a_2103_; uint8_t v___x_2107_; 
v___x_2107_ = lean_nat_dec_lt(v_a_2095_, v_upperBound_2092_);
if (v___x_2107_ == 0)
{
lean_object* v___x_2108_; 
lean_dec(v_a_2095_);
lean_dec(v_origAllocId_2094_);
v___x_2108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2108_, 0, v_b_2096_);
return v___x_2108_;
}
else
{
lean_object* v___x_2109_; 
v___x_2109_ = lean_array_fget_borrowed(v_mask_2093_, v_a_2095_);
if (lean_obj_tag(v___x_2109_) == 0)
{
uint8_t v___x_2110_; uint8_t v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2110_ = 1;
v___x_2111_ = 0;
v___x_2112_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__1));
v___x_2113_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_2112_, v___y_2098_);
if (lean_obj_tag(v___x_2113_) == 0)
{
lean_object* v_a_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; 
v_a_2114_ = lean_ctor_get(v___x_2113_, 0);
lean_inc(v_a_2114_);
lean_dec_ref_known(v___x_2113_, 1);
v___x_2115_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4);
lean_inc(v_origAllocId_2094_);
lean_inc(v_a_2095_);
v___x_2116_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2116_, 0, v_a_2095_);
lean_ctor_set(v___x_2116_, 1, v_origAllocId_2094_);
v___x_2117_ = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2110_, v_a_2114_, v___x_2115_, v___x_2116_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_);
if (lean_obj_tag(v___x_2117_) == 0)
{
lean_object* v_a_2118_; lean_object* v_fvarId_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; 
v_a_2118_ = lean_ctor_get(v___x_2117_, 0);
lean_inc(v_a_2118_);
lean_dec_ref_known(v___x_2117_, 1);
v_fvarId_2119_ = lean_ctor_get(v_a_2118_, 0);
v___x_2120_ = lean_unsigned_to_nat(1u);
v___x_2121_ = lean_box(0);
lean_inc(v_fvarId_2119_);
v___x_2122_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2122_, 0, v_fvarId_2119_);
lean_ctor_set(v___x_2122_, 1, v___x_2120_);
lean_ctor_set(v___x_2122_, 2, v___x_2121_);
lean_ctor_set(v___x_2122_, 3, v_b_2096_);
lean_ctor_set_uint8(v___x_2122_, sizeof(void*)*4, v___x_2107_);
lean_ctor_set_uint8(v___x_2122_, sizeof(void*)*4 + 1, v___x_2111_);
v___x_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2123_, 0, v_a_2118_);
lean_ctor_set(v___x_2123_, 1, v___x_2122_);
v_a_2103_ = v___x_2123_;
goto v___jp_2102_;
}
else
{
lean_object* v_a_2124_; lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2131_; 
lean_dec_ref(v_b_2096_);
lean_dec(v_a_2095_);
lean_dec(v_origAllocId_2094_);
v_a_2124_ = lean_ctor_get(v___x_2117_, 0);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___x_2117_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2126_ = v___x_2117_;
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
else
{
lean_inc(v_a_2124_);
lean_dec(v___x_2117_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v___x_2129_; 
if (v_isShared_2127_ == 0)
{
v___x_2129_ = v___x_2126_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_a_2124_);
v___x_2129_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
return v___x_2129_;
}
}
}
}
else
{
lean_object* v_a_2132_; lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2139_; 
lean_dec_ref(v_b_2096_);
lean_dec(v_a_2095_);
lean_dec(v_origAllocId_2094_);
v_a_2132_ = lean_ctor_get(v___x_2113_, 0);
v_isSharedCheck_2139_ = !lean_is_exclusive(v___x_2113_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2134_ = v___x_2113_;
v_isShared_2135_ = v_isSharedCheck_2139_;
goto v_resetjp_2133_;
}
else
{
lean_inc(v_a_2132_);
lean_dec(v___x_2113_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2139_;
goto v_resetjp_2133_;
}
v_resetjp_2133_:
{
lean_object* v___x_2137_; 
if (v_isShared_2135_ == 0)
{
v___x_2137_ = v___x_2134_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_a_2132_);
v___x_2137_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
return v___x_2137_;
}
}
}
}
else
{
v_a_2103_ = v_b_2096_;
goto v___jp_2102_;
}
}
v___jp_2102_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2104_ = lean_unsigned_to_nat(1u);
v___x_2105_ = lean_nat_add(v_a_2095_, v___x_2104_);
lean_dec(v_a_2095_);
v_a_2095_ = v___x_2105_;
v_b_2096_ = v_a_2103_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___boxed(lean_object* v_upperBound_2140_, lean_object* v_mask_2141_, lean_object* v_origAllocId_2142_, lean_object* v_a_2143_, lean_object* v_b_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_){
_start:
{
lean_object* v_res_2150_; 
v_res_2150_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v_upperBound_2140_, v_mask_2141_, v_origAllocId_2142_, v_a_2143_, v_b_2144_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_);
lean_dec(v___y_2148_);
lean_dec_ref(v___y_2147_);
lean_dec(v___y_2146_);
lean_dec_ref(v___y_2145_);
lean_dec_ref(v_mask_2141_);
lean_dec(v_upperBound_2140_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(lean_object* v_origAllocId_2151_, lean_object* v_mask_2152_, lean_object* v_resetJpId_2153_, lean_object* v_isSharedId_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v_code_2168_; lean_object* v___x_2169_; 
lean_inc(v_origAllocId_2151_);
v___x_2160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2160_, 0, v_origAllocId_2151_);
v___x_2161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2161_, 0, v_isSharedId_2154_);
v___x_2162_ = lean_unsigned_to_nat(0u);
v___x_2163_ = lean_array_get_size(v_mask_2152_);
v___x_2164_ = lean_unsigned_to_nat(2u);
v___x_2165_ = lean_mk_empty_array_with_capacity(v___x_2164_);
v___x_2166_ = lean_array_push(v___x_2165_, v___x_2160_);
v___x_2167_ = lean_array_push(v___x_2166_, v___x_2161_);
v_code_2168_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_2168_, 0, v_resetJpId_2153_);
lean_ctor_set(v_code_2168_, 1, v___x_2167_);
v___x_2169_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v___x_2163_, v_mask_2152_, v_origAllocId_2151_, v___x_2162_, v_code_2168_, v_a_2155_, v_a_2156_, v_a_2157_, v_a_2158_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath___boxed(lean_object* v_origAllocId_2170_, lean_object* v_mask_2171_, lean_object* v_resetJpId_2172_, lean_object* v_isSharedId_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v_res_2179_; 
v_res_2179_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(v_origAllocId_2170_, v_mask_2171_, v_resetJpId_2172_, v_isSharedId_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_);
lean_dec(v_a_2177_);
lean_dec_ref(v_a_2176_);
lean_dec(v_a_2175_);
lean_dec_ref(v_a_2174_);
lean_dec_ref(v_mask_2171_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(lean_object* v_upperBound_2180_, lean_object* v_mask_2181_, lean_object* v_origAllocId_2182_, lean_object* v_inst_2183_, lean_object* v_R_2184_, lean_object* v_a_2185_, lean_object* v_b_2186_, lean_object* v_c_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v___x_2193_; 
v___x_2193_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg(v_upperBound_2180_, v_mask_2181_, v_origAllocId_2182_, v_a_2185_, v_b_2186_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
return v___x_2193_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___boxed(lean_object* v_upperBound_2194_, lean_object* v_mask_2195_, lean_object* v_origAllocId_2196_, lean_object* v_inst_2197_, lean_object* v_R_2198_, lean_object* v_a_2199_, lean_object* v_b_2200_, lean_object* v_c_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0(v_upperBound_2194_, v_mask_2195_, v_origAllocId_2196_, v_inst_2197_, v_R_2198_, v_a_2199_, v_b_2200_, v_c_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2204_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec_ref(v_mask_2195_);
lean_dec(v_upperBound_2194_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(lean_object* v_as_2208_, size_t v_sz_2209_, size_t v_i_2210_, lean_object* v_b_2211_){
_start:
{
lean_object* v_a_2214_; uint8_t v___x_2218_; 
v___x_2218_ = lean_usize_dec_lt(v_i_2210_, v_sz_2209_);
if (v___x_2218_ == 0)
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2219_, 0, v_b_2211_);
return v___x_2219_;
}
else
{
lean_object* v_a_2220_; 
v_a_2220_ = lean_array_uget_borrowed(v_as_2208_, v_i_2210_);
if (lean_obj_tag(v_a_2220_) == 0)
{
v_a_2214_ = v_b_2211_;
goto v___jp_2213_;
}
else
{
lean_object* v_val_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; lean_object* v___x_2224_; 
v_val_2221_ = lean_ctor_get(v_a_2220_, 0);
v___x_2222_ = lean_unsigned_to_nat(1u);
v___x_2223_ = 0;
lean_inc(v_val_2221_);
v___x_2224_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2224_, 0, v_val_2221_);
lean_ctor_set(v___x_2224_, 1, v___x_2222_);
lean_ctor_set(v___x_2224_, 2, v_b_2211_);
lean_ctor_set_uint8(v___x_2224_, sizeof(void*)*3, v___x_2218_);
lean_ctor_set_uint8(v___x_2224_, sizeof(void*)*3 + 1, v___x_2223_);
v_a_2214_ = v___x_2224_;
goto v___jp_2213_;
}
}
v___jp_2213_:
{
size_t v___x_2215_; size_t v___x_2216_; 
v___x_2215_ = ((size_t)1ULL);
v___x_2216_ = lean_usize_add(v_i_2210_, v___x_2215_);
v_i_2210_ = v___x_2216_;
v_b_2211_ = v_a_2214_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg___boxed(lean_object* v_as_2225_, lean_object* v_sz_2226_, lean_object* v_i_2227_, lean_object* v_b_2228_, lean_object* v___y_2229_){
_start:
{
size_t v_sz_boxed_2230_; size_t v_i_boxed_2231_; lean_object* v_res_2232_; 
v_sz_boxed_2230_ = lean_unbox_usize(v_sz_2226_);
lean_dec(v_sz_2226_);
v_i_boxed_2231_ = lean_unbox_usize(v_i_2227_);
lean_dec(v_i_2227_);
v_res_2232_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_as_2225_, v_sz_boxed_2230_, v_i_boxed_2231_, v_b_2228_);
lean_dec_ref(v_as_2225_);
return v_res_2232_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0(void){
_start:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2233_ = lean_box(0);
v___x_2234_ = lean_unsigned_to_nat(2u);
v___x_2235_ = lean_mk_empty_array_with_capacity(v___x_2234_);
v___x_2236_ = lean_array_push(v___x_2235_, v___x_2233_);
return v___x_2236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(lean_object* v_origAllocId_2237_, lean_object* v_mask_2238_, lean_object* v_resetJpId_2239_, lean_object* v_isSharedId_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v_code_2249_; lean_object* v___x_2250_; uint8_t v___x_2251_; uint8_t v___x_2252_; lean_object* v___x_2253_; lean_object* v_code_2254_; size_t v_sz_2255_; size_t v___x_2256_; lean_object* v___x_2257_; 
v___x_2246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2246_, 0, v_isSharedId_2240_);
v___x_2247_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___closed__0);
v___x_2248_ = lean_array_push(v___x_2247_, v___x_2246_);
v_code_2249_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_2249_, 0, v_resetJpId_2239_);
lean_ctor_set(v_code_2249_, 1, v___x_2248_);
v___x_2250_ = lean_unsigned_to_nat(1u);
v___x_2251_ = 1;
v___x_2252_ = 0;
v___x_2253_ = lean_box(0);
v_code_2254_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_code_2254_, 0, v_origAllocId_2237_);
lean_ctor_set(v_code_2254_, 1, v___x_2250_);
lean_ctor_set(v_code_2254_, 2, v___x_2253_);
lean_ctor_set(v_code_2254_, 3, v_code_2249_);
lean_ctor_set_uint8(v_code_2254_, sizeof(void*)*4, v___x_2251_);
lean_ctor_set_uint8(v_code_2254_, sizeof(void*)*4 + 1, v___x_2252_);
v_sz_2255_ = lean_array_size(v_mask_2238_);
v___x_2256_ = ((size_t)0ULL);
v___x_2257_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_mask_2238_, v_sz_2255_, v___x_2256_, v_code_2254_);
return v___x_2257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath___boxed(lean_object* v_origAllocId_2258_, lean_object* v_mask_2259_, lean_object* v_resetJpId_2260_, lean_object* v_isSharedId_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_){
_start:
{
lean_object* v_res_2267_; 
v_res_2267_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(v_origAllocId_2258_, v_mask_2259_, v_resetJpId_2260_, v_isSharedId_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_);
lean_dec(v_a_2265_);
lean_dec_ref(v_a_2264_);
lean_dec(v_a_2263_);
lean_dec_ref(v_a_2262_);
lean_dec_ref(v_mask_2259_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(lean_object* v_as_2268_, size_t v_sz_2269_, size_t v_i_2270_, lean_object* v_b_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
lean_object* v___x_2277_; 
v___x_2277_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___redArg(v_as_2268_, v_sz_2269_, v_i_2270_, v_b_2271_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0___boxed(lean_object* v_as_2278_, lean_object* v_sz_2279_, lean_object* v_i_2280_, lean_object* v_b_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_){
_start:
{
size_t v_sz_boxed_2287_; size_t v_i_boxed_2288_; lean_object* v_res_2289_; 
v_sz_boxed_2287_ = lean_unbox_usize(v_sz_2279_);
lean_dec(v_sz_2279_);
v_i_boxed_2288_ = lean_unbox_usize(v_i_2280_);
lean_dec(v_i_2280_);
v_res_2289_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath_spec__0(v_as_2278_, v_sz_boxed_2287_, v_i_boxed_2288_, v_b_2281_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_);
lean_dec(v___y_2285_);
lean_dec_ref(v___y_2284_);
lean_dec(v___y_2283_);
lean_dec_ref(v___y_2282_);
lean_dec_ref(v_as_2278_);
return v_res_2289_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(lean_object* v_upperBound_2290_, lean_object* v_args_2291_, lean_object* v_origAllocId_2292_, lean_object* v_resetTokenId_2293_, lean_object* v_a_2294_, lean_object* v_b_2295_, lean_object* v___y_2296_){
_start:
{
lean_object* v_a_2299_; uint8_t v___x_2303_; 
v___x_2303_ = lean_nat_dec_lt(v_a_2294_, v_upperBound_2290_);
if (v___x_2303_ == 0)
{
lean_object* v___x_2304_; 
lean_dec(v_a_2294_);
lean_dec(v_resetTokenId_2293_);
v___x_2304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2304_, 0, v_b_2295_);
return v___x_2304_;
}
else
{
lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___x_2305_ = lean_array_fget_borrowed(v_args_2291_, v_a_2294_);
v___x_2306_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_isSelfOset___redArg(v_origAllocId_2292_, v_a_2294_, v___x_2305_, v___y_2296_);
if (lean_obj_tag(v___x_2306_) == 0)
{
lean_object* v_a_2307_; uint8_t v___x_2308_; 
v_a_2307_ = lean_ctor_get(v___x_2306_, 0);
lean_inc(v_a_2307_);
lean_dec_ref_known(v___x_2306_, 1);
v___x_2308_ = lean_unbox(v_a_2307_);
lean_dec(v_a_2307_);
if (v___x_2308_ == 0)
{
lean_object* v___x_2309_; 
lean_inc(v___x_2305_);
lean_inc(v_a_2294_);
lean_inc(v_resetTokenId_2293_);
v___x_2309_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v___x_2309_, 0, v_resetTokenId_2293_);
lean_ctor_set(v___x_2309_, 1, v_a_2294_);
lean_ctor_set(v___x_2309_, 2, v___x_2305_);
lean_ctor_set(v___x_2309_, 3, v_b_2295_);
v_a_2299_ = v___x_2309_;
goto v___jp_2298_;
}
else
{
v_a_2299_ = v_b_2295_;
goto v___jp_2298_;
}
}
else
{
lean_object* v_a_2310_; lean_object* v___x_2312_; uint8_t v_isShared_2313_; uint8_t v_isSharedCheck_2317_; 
lean_dec_ref(v_b_2295_);
lean_dec(v_a_2294_);
lean_dec(v_resetTokenId_2293_);
v_a_2310_ = lean_ctor_get(v___x_2306_, 0);
v_isSharedCheck_2317_ = !lean_is_exclusive(v___x_2306_);
if (v_isSharedCheck_2317_ == 0)
{
v___x_2312_ = v___x_2306_;
v_isShared_2313_ = v_isSharedCheck_2317_;
goto v_resetjp_2311_;
}
else
{
lean_inc(v_a_2310_);
lean_dec(v___x_2306_);
v___x_2312_ = lean_box(0);
v_isShared_2313_ = v_isSharedCheck_2317_;
goto v_resetjp_2311_;
}
v_resetjp_2311_:
{
lean_object* v___x_2315_; 
if (v_isShared_2313_ == 0)
{
v___x_2315_ = v___x_2312_;
goto v_reusejp_2314_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v_a_2310_);
v___x_2315_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2314_;
}
v_reusejp_2314_:
{
return v___x_2315_;
}
}
}
}
v___jp_2298_:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = lean_unsigned_to_nat(1u);
v___x_2301_ = lean_nat_add(v_a_2294_, v___x_2300_);
lean_dec(v_a_2294_);
v_a_2294_ = v___x_2301_;
v_b_2295_ = v_a_2299_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg___boxed(lean_object* v_upperBound_2318_, lean_object* v_args_2319_, lean_object* v_origAllocId_2320_, lean_object* v_resetTokenId_2321_, lean_object* v_a_2322_, lean_object* v_b_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
lean_object* v_res_2326_; 
v_res_2326_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v_upperBound_2318_, v_args_2319_, v_origAllocId_2320_, v_resetTokenId_2321_, v_a_2322_, v_b_2323_, v___y_2324_);
lean_dec(v___y_2324_);
lean_dec(v_origAllocId_2320_);
lean_dec_ref(v_args_2319_);
lean_dec(v_upperBound_2318_);
return v_res_2326_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(lean_object* v_resetTokenId_2327_, lean_object* v_info_2328_, uint8_t v_update_2329_, lean_object* v_args_2330_, lean_object* v_contJpId_2331_, lean_object* v_origAllocId_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_){
_start:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v_code_2344_; lean_object* v___x_2345_; 
lean_inc_n(v_resetTokenId_2327_, 2);
v___x_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2338_, 0, v_resetTokenId_2327_);
v___x_2339_ = lean_unsigned_to_nat(0u);
v___x_2340_ = lean_array_get_size(v_args_2330_);
v___x_2341_ = lean_unsigned_to_nat(1u);
v___x_2342_ = lean_mk_empty_array_with_capacity(v___x_2341_);
v___x_2343_ = lean_array_push(v___x_2342_, v___x_2338_);
v_code_2344_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_code_2344_, 0, v_contJpId_2331_);
lean_ctor_set(v_code_2344_, 1, v___x_2343_);
v___x_2345_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v___x_2340_, v_args_2330_, v_origAllocId_2332_, v_resetTokenId_2327_, v___x_2339_, v_code_2344_, v_a_2334_);
if (lean_obj_tag(v___x_2345_) == 0)
{
if (v_update_2329_ == 0)
{
lean_dec(v_resetTokenId_2327_);
return v___x_2345_;
}
else
{
lean_object* v_a_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2355_; 
v_a_2346_ = lean_ctor_get(v___x_2345_, 0);
v_isSharedCheck_2355_ = !lean_is_exclusive(v___x_2345_);
if (v_isSharedCheck_2355_ == 0)
{
v___x_2348_ = v___x_2345_;
v_isShared_2349_ = v_isSharedCheck_2355_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_a_2346_);
lean_dec(v___x_2345_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2355_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v_cidx_2350_; lean_object* v___x_2351_; lean_object* v___x_2353_; 
v_cidx_2350_ = lean_ctor_get(v_info_2328_, 1);
lean_inc(v_cidx_2350_);
v___x_2351_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2351_, 0, v_resetTokenId_2327_);
lean_ctor_set(v___x_2351_, 1, v_cidx_2350_);
lean_ctor_set(v___x_2351_, 2, v_a_2346_);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 0, v___x_2351_);
v___x_2353_ = v___x_2348_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2354_; 
v_reuseFailAlloc_2354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2354_, 0, v___x_2351_);
v___x_2353_ = v_reuseFailAlloc_2354_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
return v___x_2353_;
}
}
}
}
else
{
lean_dec(v_resetTokenId_2327_);
return v___x_2345_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath___boxed(lean_object* v_resetTokenId_2356_, lean_object* v_info_2357_, lean_object* v_update_2358_, lean_object* v_args_2359_, lean_object* v_contJpId_2360_, lean_object* v_origAllocId_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_){
_start:
{
uint8_t v_update_boxed_2367_; lean_object* v_res_2368_; 
v_update_boxed_2367_ = lean_unbox(v_update_2358_);
v_res_2368_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(v_resetTokenId_2356_, v_info_2357_, v_update_boxed_2367_, v_args_2359_, v_contJpId_2360_, v_origAllocId_2361_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_);
lean_dec(v_a_2365_);
lean_dec_ref(v_a_2364_);
lean_dec(v_a_2363_);
lean_dec_ref(v_a_2362_);
lean_dec(v_origAllocId_2361_);
lean_dec_ref(v_args_2359_);
lean_dec_ref(v_info_2357_);
return v_res_2368_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(lean_object* v_upperBound_2369_, lean_object* v_args_2370_, lean_object* v_origAllocId_2371_, lean_object* v_resetTokenId_2372_, lean_object* v_inst_2373_, lean_object* v_R_2374_, lean_object* v_a_2375_, lean_object* v_b_2376_, lean_object* v_c_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
lean_object* v___x_2383_; 
v___x_2383_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___redArg(v_upperBound_2369_, v_args_2370_, v_origAllocId_2371_, v_resetTokenId_2372_, v_a_2375_, v_b_2376_, v___y_2379_);
return v___x_2383_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0___boxed(lean_object* v_upperBound_2384_, lean_object* v_args_2385_, lean_object* v_origAllocId_2386_, lean_object* v_resetTokenId_2387_, lean_object* v_inst_2388_, lean_object* v_R_2389_, lean_object* v_a_2390_, lean_object* v_b_2391_, lean_object* v_c_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath_spec__0(v_upperBound_2384_, v_args_2385_, v_origAllocId_2386_, v_resetTokenId_2387_, v_inst_2388_, v_R_2389_, v_a_2390_, v_b_2391_, v_c_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
lean_dec(v___y_2396_);
lean_dec_ref(v___y_2395_);
lean_dec(v___y_2394_);
lean_dec_ref(v___y_2393_);
lean_dec(v_origAllocId_2386_);
lean_dec_ref(v_args_2385_);
lean_dec(v_upperBound_2384_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(lean_object* v_decl_2402_, lean_object* v_info_2403_, lean_object* v_args_2404_, lean_object* v_contJpId_2405_, lean_object* v_selfSets_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_){
_start:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; 
v___x_2412_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___closed__1));
v___x_2413_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_2412_, v_a_2408_);
if (lean_obj_tag(v___x_2413_) == 0)
{
lean_object* v_a_2414_; lean_object* v_type_2415_; uint8_t v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v_a_2414_ = lean_ctor_get(v___x_2413_, 0);
lean_inc(v_a_2414_);
lean_dec_ref_known(v___x_2413_, 1);
v_type_2415_ = lean_ctor_get(v_decl_2402_, 2);
lean_inc_ref(v_type_2415_);
lean_dec_ref(v_decl_2402_);
v___x_2416_ = 1;
v___x_2417_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2417_, 0, v_info_2403_);
lean_ctor_set(v___x_2417_, 1, v_args_2404_);
v___x_2418_ = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2416_, v_a_2414_, v_type_2415_, v___x_2417_, v_a_2407_, v_a_2408_, v_a_2409_, v_a_2410_);
if (lean_obj_tag(v___x_2418_) == 0)
{
lean_object* v_a_2419_; lean_object* v_fvarId_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v_a_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2436_; 
v_a_2419_ = lean_ctor_get(v___x_2418_, 0);
lean_inc(v_a_2419_);
lean_dec_ref_known(v___x_2418_, 1);
v_fvarId_2420_ = lean_ctor_get(v_a_2419_, 0);
lean_inc_n(v_fvarId_2420_, 2);
v___x_2421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2421_, 0, v_fvarId_2420_);
v___x_2422_ = lean_unsigned_to_nat(1u);
v___x_2423_ = lean_mk_empty_array_with_capacity(v___x_2422_);
v___x_2424_ = lean_array_push(v___x_2423_, v___x_2421_);
v___x_2425_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2425_, 0, v_contJpId_2405_);
lean_ctor_set(v___x_2425_, 1, v___x_2424_);
v___x_2426_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_remapSets___redArg(v_fvarId_2420_, v_selfSets_2406_);
v_a_2427_ = lean_ctor_get(v___x_2426_, 0);
v_isSharedCheck_2436_ = !lean_is_exclusive(v___x_2426_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2429_ = v___x_2426_;
v_isShared_2430_ = v_isSharedCheck_2436_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_a_2427_);
lean_dec(v___x_2426_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2436_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2434_; 
v___x_2431_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_a_2427_, v___x_2425_);
lean_dec(v_a_2427_);
v___x_2432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2432_, 0, v_a_2419_);
lean_ctor_set(v___x_2432_, 1, v___x_2431_);
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 0, v___x_2432_);
v___x_2434_ = v___x_2429_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v___x_2432_);
v___x_2434_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
return v___x_2434_;
}
}
}
else
{
lean_object* v_a_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2444_; 
lean_dec_ref(v_selfSets_2406_);
lean_dec(v_contJpId_2405_);
v_a_2437_ = lean_ctor_get(v___x_2418_, 0);
v_isSharedCheck_2444_ = !lean_is_exclusive(v___x_2418_);
if (v_isSharedCheck_2444_ == 0)
{
v___x_2439_ = v___x_2418_;
v_isShared_2440_ = v_isSharedCheck_2444_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_a_2437_);
lean_dec(v___x_2418_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2444_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
lean_object* v___x_2442_; 
if (v_isShared_2440_ == 0)
{
v___x_2442_ = v___x_2439_;
goto v_reusejp_2441_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_a_2437_);
v___x_2442_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2441_;
}
v_reusejp_2441_:
{
return v___x_2442_;
}
}
}
}
else
{
lean_object* v_a_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2452_; 
lean_dec_ref(v_selfSets_2406_);
lean_dec(v_contJpId_2405_);
lean_dec_ref(v_args_2404_);
lean_dec_ref(v_info_2403_);
lean_dec_ref(v_decl_2402_);
v_a_2445_ = lean_ctor_get(v___x_2413_, 0);
v_isSharedCheck_2452_ = !lean_is_exclusive(v___x_2413_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2447_ = v___x_2413_;
v_isShared_2448_ = v_isSharedCheck_2452_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_a_2445_);
lean_dec(v___x_2413_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2452_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v___x_2450_; 
if (v_isShared_2448_ == 0)
{
v___x_2450_ = v___x_2447_;
goto v_reusejp_2449_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v_a_2445_);
v___x_2450_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2449_;
}
v_reusejp_2449_:
{
return v___x_2450_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath___boxed(lean_object* v_decl_2453_, lean_object* v_info_2454_, lean_object* v_args_2455_, lean_object* v_contJpId_2456_, lean_object* v_selfSets_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_){
_start:
{
lean_object* v_res_2463_; 
v_res_2463_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(v_decl_2453_, v_info_2454_, v_args_2455_, v_contJpId_2456_, v_selfSets_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_);
lean_dec(v_a_2461_);
lean_dec_ref(v_a_2460_);
lean_dec(v_a_2459_);
lean_dec_ref(v_a_2458_);
return v_res_2463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(lean_object* v_alt_2464_, lean_object* v_f_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_){
_start:
{
lean_object* v___y_2472_; 
switch(lean_obj_tag(v_alt_2464_))
{
case 0:
{
lean_object* v_code_2491_; 
v_code_2491_ = lean_ctor_get(v_alt_2464_, 2);
lean_inc_ref(v_code_2491_);
v___y_2472_ = v_code_2491_;
goto v___jp_2471_;
}
case 1:
{
lean_object* v_code_2492_; 
v_code_2492_ = lean_ctor_get(v_alt_2464_, 1);
lean_inc_ref(v_code_2492_);
v___y_2472_ = v_code_2492_;
goto v___jp_2471_;
}
default: 
{
lean_object* v_code_2493_; 
v_code_2493_ = lean_ctor_get(v_alt_2464_, 0);
lean_inc_ref(v_code_2493_);
v___y_2472_ = v_code_2493_;
goto v___jp_2471_;
}
}
v___jp_2471_:
{
lean_object* v___x_2473_; 
lean_inc(v___y_2469_);
lean_inc_ref(v___y_2468_);
lean_inc(v___y_2467_);
lean_inc_ref(v___y_2466_);
v___x_2473_ = lean_apply_6(v_f_2465_, v___y_2472_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, lean_box(0));
if (lean_obj_tag(v___x_2473_) == 0)
{
lean_object* v_a_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2482_; 
v_a_2474_ = lean_ctor_get(v___x_2473_, 0);
v_isSharedCheck_2482_ = !lean_is_exclusive(v___x_2473_);
if (v_isSharedCheck_2482_ == 0)
{
v___x_2476_ = v___x_2473_;
v_isShared_2477_ = v_isSharedCheck_2482_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_a_2474_);
lean_dec(v___x_2473_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2482_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v___x_2478_; lean_object* v___x_2480_; 
v___x_2478_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_2464_, v_a_2474_);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 0, v___x_2478_);
v___x_2480_ = v___x_2476_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v___x_2478_);
v___x_2480_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
return v___x_2480_;
}
}
}
else
{
lean_object* v_a_2483_; lean_object* v___x_2485_; uint8_t v_isShared_2486_; uint8_t v_isSharedCheck_2490_; 
lean_dec_ref(v_alt_2464_);
v_a_2483_ = lean_ctor_get(v___x_2473_, 0);
v_isSharedCheck_2490_ = !lean_is_exclusive(v___x_2473_);
if (v_isSharedCheck_2490_ == 0)
{
v___x_2485_ = v___x_2473_;
v_isShared_2486_ = v_isSharedCheck_2490_;
goto v_resetjp_2484_;
}
else
{
lean_inc(v_a_2483_);
lean_dec(v___x_2473_);
v___x_2485_ = lean_box(0);
v_isShared_2486_ = v_isSharedCheck_2490_;
goto v_resetjp_2484_;
}
v_resetjp_2484_:
{
lean_object* v___x_2488_; 
if (v_isShared_2486_ == 0)
{
v___x_2488_ = v___x_2485_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v_a_2483_);
v___x_2488_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
return v___x_2488_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg___boxed(lean_object* v_alt_2494_, lean_object* v_f_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_){
_start:
{
lean_object* v_res_2501_; 
v_res_2501_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_alt_2494_, v_f_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_);
lean_dec(v___y_2499_);
lean_dec_ref(v___y_2498_);
lean_dec(v___y_2497_);
lean_dec_ref(v___y_2496_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(uint8_t v_pu_2502_, lean_object* v_alt_2503_, lean_object* v_f_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_){
_start:
{
lean_object* v___x_2510_; 
v___x_2510_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_alt_2503_, v_f_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
return v___x_2510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___boxed(lean_object* v_pu_2511_, lean_object* v_alt_2512_, lean_object* v_f_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_){
_start:
{
uint8_t v_pu_boxed_2519_; lean_object* v_res_2520_; 
v_pu_boxed_2519_ = lean_unbox(v_pu_2511_);
v_res_2520_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0(v_pu_boxed_2519_, v_alt_2512_, v_f_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_);
lean_dec(v___y_2517_);
lean_dec_ref(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
return v_res_2520_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2521_; 
v___x_2521_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(lean_object* v_msg_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v_toApplicative_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2563_; 
v___x_2528_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__0);
v___x_2529_ = l_StateRefT_x27_instMonad___redArg(v___x_2528_);
v_toApplicative_2530_ = lean_ctor_get(v___x_2529_, 0);
v_isSharedCheck_2563_ = !lean_is_exclusive(v___x_2529_);
if (v_isSharedCheck_2563_ == 0)
{
lean_object* v_unused_2564_; 
v_unused_2564_ = lean_ctor_get(v___x_2529_, 1);
lean_dec(v_unused_2564_);
v___x_2532_ = v___x_2529_;
v_isShared_2533_ = v_isSharedCheck_2563_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_toApplicative_2530_);
lean_dec(v___x_2529_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2563_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v_toFunctor_2534_; lean_object* v_toSeq_2535_; lean_object* v_toSeqLeft_2536_; lean_object* v_toSeqRight_2537_; lean_object* v___x_2539_; uint8_t v_isShared_2540_; uint8_t v_isSharedCheck_2561_; 
v_toFunctor_2534_ = lean_ctor_get(v_toApplicative_2530_, 0);
v_toSeq_2535_ = lean_ctor_get(v_toApplicative_2530_, 2);
v_toSeqLeft_2536_ = lean_ctor_get(v_toApplicative_2530_, 3);
v_toSeqRight_2537_ = lean_ctor_get(v_toApplicative_2530_, 4);
v_isSharedCheck_2561_ = !lean_is_exclusive(v_toApplicative_2530_);
if (v_isSharedCheck_2561_ == 0)
{
lean_object* v_unused_2562_; 
v_unused_2562_ = lean_ctor_get(v_toApplicative_2530_, 1);
lean_dec(v_unused_2562_);
v___x_2539_ = v_toApplicative_2530_;
v_isShared_2540_ = v_isSharedCheck_2561_;
goto v_resetjp_2538_;
}
else
{
lean_inc(v_toSeqRight_2537_);
lean_inc(v_toSeqLeft_2536_);
lean_inc(v_toSeq_2535_);
lean_inc(v_toFunctor_2534_);
lean_dec(v_toApplicative_2530_);
v___x_2539_ = lean_box(0);
v_isShared_2540_ = v_isSharedCheck_2561_;
goto v_resetjp_2538_;
}
v_resetjp_2538_:
{
lean_object* v___f_2541_; lean_object* v___f_2542_; lean_object* v___f_2543_; lean_object* v___f_2544_; lean_object* v___x_2545_; lean_object* v___f_2546_; lean_object* v___f_2547_; lean_object* v___f_2548_; lean_object* v___x_2550_; 
v___f_2541_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__1));
v___f_2542_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__0___closed__2));
lean_inc_ref(v_toFunctor_2534_);
v___f_2543_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2543_, 0, v_toFunctor_2534_);
v___f_2544_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2544_, 0, v_toFunctor_2534_);
v___x_2545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2545_, 0, v___f_2543_);
lean_ctor_set(v___x_2545_, 1, v___f_2544_);
v___f_2546_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2546_, 0, v_toSeqRight_2537_);
v___f_2547_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2547_, 0, v_toSeqLeft_2536_);
v___f_2548_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2548_, 0, v_toSeq_2535_);
if (v_isShared_2540_ == 0)
{
lean_ctor_set(v___x_2539_, 4, v___f_2546_);
lean_ctor_set(v___x_2539_, 3, v___f_2547_);
lean_ctor_set(v___x_2539_, 2, v___f_2548_);
lean_ctor_set(v___x_2539_, 1, v___f_2541_);
lean_ctor_set(v___x_2539_, 0, v___x_2545_);
v___x_2550_ = v___x_2539_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v___x_2545_);
lean_ctor_set(v_reuseFailAlloc_2560_, 1, v___f_2541_);
lean_ctor_set(v_reuseFailAlloc_2560_, 2, v___f_2548_);
lean_ctor_set(v_reuseFailAlloc_2560_, 3, v___f_2547_);
lean_ctor_set(v_reuseFailAlloc_2560_, 4, v___f_2546_);
v___x_2550_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
lean_object* v___x_2552_; 
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 1, v___f_2542_);
lean_ctor_set(v___x_2532_, 0, v___x_2550_);
v___x_2552_ = v___x_2532_;
goto v_reusejp_2551_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v___x_2550_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v___f_2542_);
v___x_2552_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2551_;
}
v_reusejp_2551_:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___f_2556_; lean_object* v___x_6567__overap_2557_; lean_object* v___x_2558_; 
v___x_2553_ = l_StateRefT_x27_instMonad___redArg(v___x_2552_);
v___x_2554_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___closed__0);
v___x_2555_ = l_instInhabitedOfMonad___redArg(v___x_2553_, v___x_2554_);
v___f_2556_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2556_, 0, v___x_2555_);
v___x_6567__overap_2557_ = lean_panic_fn_borrowed(v___f_2556_, v_msg_2522_);
lean_dec_ref(v___f_2556_);
lean_inc(v___y_2526_);
lean_inc_ref(v___y_2525_);
lean_inc(v___y_2524_);
lean_inc_ref(v___y_2523_);
v___x_2558_ = lean_apply_5(v___x_6567__overap_2557_, v___y_2523_, v___y_2524_, v___y_2525_, v___y_2526_, lean_box(0));
return v___x_2558_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2___boxed(lean_object* v_msg_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_){
_start:
{
lean_object* v_res_2571_; 
v_res_2571_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(v_msg_2565_, v___y_2566_, v___y_2567_, v___y_2568_, v___y_2569_);
lean_dec(v___y_2569_);
lean_dec_ref(v___y_2568_);
lean_dec(v___y_2567_);
lean_dec_ref(v___y_2566_);
return v_res_2571_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4(void){
_start:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2578_ = lean_box(0);
v___x_2579_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__3));
v___x_2580_ = l_Lean_Expr_const___override(v___x_2579_, v___x_2578_);
return v___x_2580_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0___boxed(lean_object* v_resetTokenId_2581_, lean_object* v_origAllocId_2582_, lean_object* v_isSharedId_2583_, lean_object* v_resultType_2584_, lean_object* v_x_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_){
_start:
{
lean_object* v_res_2591_; 
v_res_2591_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(v_resetTokenId_2581_, v_origAllocId_2582_, v_isSharedId_2583_, v_resultType_2584_, v_x_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_);
lean_dec(v___y_2589_);
lean_dec_ref(v___y_2588_);
lean_dec(v___y_2587_);
lean_dec_ref(v___y_2586_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(lean_object* v_resetTokenId_2592_, lean_object* v_origAllocId_2593_, lean_object* v_isSharedId_2594_, lean_object* v_resultType_2595_, lean_object* v_i_2596_, lean_object* v_as_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_){
_start:
{
lean_object* v___x_2603_; uint8_t v___x_2604_; 
v___x_2603_ = lean_array_get_size(v_as_2597_);
v___x_2604_ = lean_nat_dec_lt(v_i_2596_, v___x_2603_);
if (v___x_2604_ == 0)
{
lean_object* v___x_2605_; 
lean_dec(v_i_2596_);
lean_dec_ref(v_resultType_2595_);
lean_dec(v_isSharedId_2594_);
lean_dec(v_origAllocId_2593_);
lean_dec(v_resetTokenId_2592_);
v___x_2605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2605_, 0, v_as_2597_);
return v___x_2605_;
}
else
{
lean_object* v___f_2606_; lean_object* v_a_2607_; lean_object* v___x_2608_; 
lean_inc_ref(v_resultType_2595_);
lean_inc(v_isSharedId_2594_);
lean_inc(v_origAllocId_2593_);
lean_inc(v_resetTokenId_2592_);
v___f_2606_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2606_, 0, v_resetTokenId_2592_);
lean_closure_set(v___f_2606_, 1, v_origAllocId_2593_);
lean_closure_set(v___f_2606_, 2, v_isSharedId_2594_);
lean_closure_set(v___f_2606_, 3, v_resultType_2595_);
v_a_2607_ = lean_array_fget_borrowed(v_as_2597_, v_i_2596_);
lean_inc(v_a_2607_);
v___x_2608_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_a_2607_, v___f_2606_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
if (lean_obj_tag(v___x_2608_) == 0)
{
lean_object* v_a_2609_; size_t v___x_2610_; size_t v___x_2611_; uint8_t v___x_2612_; 
v_a_2609_ = lean_ctor_get(v___x_2608_, 0);
lean_inc(v_a_2609_);
lean_dec_ref_known(v___x_2608_, 1);
v___x_2610_ = lean_ptr_addr(v_a_2607_);
v___x_2611_ = lean_ptr_addr(v_a_2609_);
v___x_2612_ = lean_usize_dec_eq(v___x_2610_, v___x_2611_);
if (v___x_2612_ == 0)
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2613_ = lean_unsigned_to_nat(1u);
v___x_2614_ = lean_nat_add(v_i_2596_, v___x_2613_);
v___x_2615_ = lean_array_fset(v_as_2597_, v_i_2596_, v_a_2609_);
lean_dec(v_i_2596_);
v_i_2596_ = v___x_2614_;
v_as_2597_ = v___x_2615_;
goto _start;
}
else
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
lean_dec(v_a_2609_);
v___x_2617_ = lean_unsigned_to_nat(1u);
v___x_2618_ = lean_nat_add(v_i_2596_, v___x_2617_);
lean_dec(v_i_2596_);
v_i_2596_ = v___x_2618_;
goto _start;
}
}
else
{
lean_object* v_a_2620_; lean_object* v___x_2622_; uint8_t v_isShared_2623_; uint8_t v_isSharedCheck_2627_; 
lean_dec_ref(v_as_2597_);
lean_dec(v_i_2596_);
lean_dec_ref(v_resultType_2595_);
lean_dec(v_isSharedId_2594_);
lean_dec(v_origAllocId_2593_);
lean_dec(v_resetTokenId_2592_);
v_a_2620_ = lean_ctor_get(v___x_2608_, 0);
v_isSharedCheck_2627_ = !lean_is_exclusive(v___x_2608_);
if (v_isSharedCheck_2627_ == 0)
{
v___x_2622_ = v___x_2608_;
v_isShared_2623_ = v_isSharedCheck_2627_;
goto v_resetjp_2621_;
}
else
{
lean_inc(v_a_2620_);
lean_dec(v___x_2608_);
v___x_2622_ = lean_box(0);
v_isShared_2623_ = v_isSharedCheck_2627_;
goto v_resetjp_2621_;
}
v_resetjp_2621_:
{
lean_object* v___x_2625_; 
if (v_isShared_2623_ == 0)
{
v___x_2625_ = v___x_2622_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v_a_2620_);
v___x_2625_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
return v___x_2625_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7(void){
_start:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___x_2630_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__6));
v___x_2631_ = lean_unsigned_to_nat(6u);
v___x_2632_ = lean_unsigned_to_nat(208u);
v___x_2633_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__5));
v___x_2634_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor_spec__1___redArg___closed__1));
v___x_2635_ = l_mkPanicMessageWithDecl(v___x_2634_, v___x_2633_, v___x_2632_, v___x_2631_, v___x_2630_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(lean_object* v_resetTokenId_2636_, lean_object* v_code_2637_, lean_object* v_origAllocId_2638_, lean_object* v_isSharedId_2639_, lean_object* v_currentRetType_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_){
_start:
{
switch(lean_obj_tag(v_code_2637_))
{
case 0:
{
lean_object* v_decl_2646_; lean_object* v_value_2647_; 
v_decl_2646_ = lean_ctor_get(v_code_2637_, 0);
v_value_2647_ = lean_ctor_get(v_decl_2646_, 3);
lean_inc(v_value_2647_);
if (lean_obj_tag(v_value_2647_) == 12)
{
lean_object* v_k_2648_; lean_object* v_fvarId_2649_; lean_object* v_binderName_2650_; lean_object* v_type_2651_; lean_object* v_var_2652_; lean_object* v_i_2653_; uint8_t v_updateHeader_2654_; lean_object* v_args_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2771_; 
v_k_2648_ = lean_ctor_get(v_code_2637_, 1);
v_fvarId_2649_ = lean_ctor_get(v_decl_2646_, 0);
v_binderName_2650_ = lean_ctor_get(v_decl_2646_, 1);
v_type_2651_ = lean_ctor_get(v_decl_2646_, 2);
v_var_2652_ = lean_ctor_get(v_value_2647_, 0);
v_i_2653_ = lean_ctor_get(v_value_2647_, 1);
v_updateHeader_2654_ = lean_ctor_get_uint8(v_value_2647_, sizeof(void*)*3);
v_args_2655_ = lean_ctor_get(v_value_2647_, 2);
v_isSharedCheck_2771_ = !lean_is_exclusive(v_value_2647_);
if (v_isSharedCheck_2771_ == 0)
{
v___x_2657_ = v_value_2647_;
v_isShared_2658_ = v_isSharedCheck_2771_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_args_2655_);
lean_inc(v_i_2653_);
lean_inc(v_var_2652_);
lean_dec(v_value_2647_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2771_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
uint8_t v___x_2659_; 
v___x_2659_ = l_Lean_instBEqFVarId_beq(v_resetTokenId_2636_, v_var_2652_);
lean_dec(v_var_2652_);
if (v___x_2659_ == 0)
{
lean_object* v___x_2660_; 
lean_del_object(v___x_2657_);
lean_dec_ref(v_args_2655_);
lean_dec_ref(v_i_2653_);
lean_inc_ref(v_k_2648_);
v___x_2660_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_2648_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2660_) == 0)
{
lean_object* v_a_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2683_; 
v_a_2661_ = lean_ctor_get(v___x_2660_, 0);
v_isSharedCheck_2683_ = !lean_is_exclusive(v___x_2660_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2663_ = v___x_2660_;
v_isShared_2664_ = v_isSharedCheck_2683_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_a_2661_);
lean_dec(v___x_2660_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2683_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
size_t v___x_2665_; size_t v___x_2666_; uint8_t v___x_2667_; 
v___x_2665_ = lean_ptr_addr(v_k_2648_);
v___x_2666_ = lean_ptr_addr(v_a_2661_);
v___x_2667_ = lean_usize_dec_eq(v___x_2665_, v___x_2666_);
if (v___x_2667_ == 0)
{
lean_object* v___x_2669_; uint8_t v_isShared_2670_; uint8_t v_isSharedCheck_2677_; 
lean_inc_ref(v_decl_2646_);
v_isSharedCheck_2677_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2677_ == 0)
{
lean_object* v_unused_2678_; lean_object* v_unused_2679_; 
v_unused_2678_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2678_);
v_unused_2679_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2679_);
v___x_2669_ = v_code_2637_;
v_isShared_2670_ = v_isSharedCheck_2677_;
goto v_resetjp_2668_;
}
else
{
lean_dec(v_code_2637_);
v___x_2669_ = lean_box(0);
v_isShared_2670_ = v_isSharedCheck_2677_;
goto v_resetjp_2668_;
}
v_resetjp_2668_:
{
lean_object* v___x_2672_; 
if (v_isShared_2670_ == 0)
{
lean_ctor_set(v___x_2669_, 1, v_a_2661_);
v___x_2672_ = v___x_2669_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v_decl_2646_);
lean_ctor_set(v_reuseFailAlloc_2676_, 1, v_a_2661_);
v___x_2672_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
lean_object* v___x_2674_; 
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 0, v___x_2672_);
v___x_2674_ = v___x_2663_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v___x_2672_);
v___x_2674_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
return v___x_2674_;
}
}
}
}
else
{
lean_object* v___x_2681_; 
lean_dec(v_a_2661_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 0, v_code_2637_);
v___x_2681_ = v___x_2663_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_code_2637_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 2);
return v___x_2660_;
}
}
else
{
lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2768_; 
lean_inc_ref(v_k_2648_);
lean_inc_ref(v_decl_2646_);
v_isSharedCheck_2768_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2768_ == 0)
{
lean_object* v_unused_2769_; lean_object* v_unused_2770_; 
v_unused_2769_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2769_);
v_unused_2770_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2770_);
v___x_2685_ = v_code_2637_;
v_isShared_2686_ = v_isSharedCheck_2768_;
goto v_resetjp_2684_;
}
else
{
lean_dec(v_code_2637_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2768_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
uint8_t v___x_2687_; lean_object* v___x_2688_; 
v___x_2687_ = 0;
v___x_2688_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_collectSucceedingSets(v_fvarId_2649_, v_k_2648_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2688_) == 0)
{
lean_object* v_a_2689_; lean_object* v_fst_2690_; lean_object* v_snd_2691_; lean_object* v___x_2692_; 
v_a_2689_ = lean_ctor_get(v___x_2688_, 0);
lean_inc(v_a_2689_);
lean_dec_ref_known(v___x_2688_, 1);
v_fst_2690_ = lean_ctor_get(v_a_2689_, 0);
lean_inc(v_fst_2690_);
v_snd_2691_ = lean_ctor_get(v_a_2689_, 1);
lean_inc(v_snd_2691_);
lean_dec(v_a_2689_);
v___x_2692_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_partitionSelfSets(v_origAllocId_2638_, v_fst_2690_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
lean_dec(v_fst_2690_);
if (lean_obj_tag(v___x_2692_) == 0)
{
lean_object* v_a_2693_; lean_object* v_fst_2694_; lean_object* v_snd_2695_; uint8_t v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2699_; 
v_a_2693_ = lean_ctor_get(v___x_2692_, 0);
lean_inc(v_a_2693_);
lean_dec_ref_known(v___x_2692_, 1);
v_fst_2694_ = lean_ctor_get(v_a_2693_, 0);
lean_inc(v_fst_2694_);
v_snd_2695_ = lean_ctor_get(v_a_2693_, 1);
lean_inc(v_snd_2695_);
lean_dec(v_a_2693_);
v___x_2696_ = 1;
v___x_2697_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_snd_2695_, v_snd_2691_);
lean_dec(v_snd_2695_);
lean_inc_ref(v_type_2651_);
lean_inc(v_binderName_2650_);
lean_inc(v_fvarId_2649_);
if (v_isShared_2658_ == 0)
{
lean_ctor_set_tag(v___x_2657_, 0);
lean_ctor_set(v___x_2657_, 2, v_type_2651_);
lean_ctor_set(v___x_2657_, 1, v_binderName_2650_);
lean_ctor_set(v___x_2657_, 0, v_fvarId_2649_);
v___x_2699_ = v___x_2657_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v_fvarId_2649_);
lean_ctor_set(v_reuseFailAlloc_2751_, 1, v_binderName_2650_);
lean_ctor_set(v_reuseFailAlloc_2751_, 2, v_type_2651_);
v___x_2699_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
lean_object* v___x_2700_; lean_object* v___x_2701_; 
lean_ctor_set_uint8(v___x_2699_, sizeof(void*)*3, v___x_2687_);
v___x_2700_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__1));
v___x_2701_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_2700_, v_a_2642_);
if (lean_obj_tag(v___x_2701_) == 0)
{
lean_object* v_a_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; 
v_a_2702_ = lean_ctor_get(v___x_2701_, 0);
lean_inc(v_a_2702_);
lean_dec_ref_known(v___x_2701_, 1);
v___x_2703_ = lean_unsigned_to_nat(1u);
v___x_2704_ = lean_mk_empty_array_with_capacity(v___x_2703_);
v___x_2705_ = lean_array_push(v___x_2704_, v___x_2699_);
lean_inc_ref(v_currentRetType_2640_);
v___x_2706_ = l_Lean_Compiler_LCNF_mkFunDecl(v___x_2696_, v_a_2702_, v_currentRetType_2640_, v___x_2705_, v___x_2697_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2706_) == 0)
{
lean_object* v_a_2707_; lean_object* v_fvarId_2708_; lean_object* v___x_2709_; 
v_a_2707_ = lean_ctor_get(v___x_2706_, 0);
lean_inc(v_a_2707_);
lean_dec_ref_known(v___x_2706_, 1);
v_fvarId_2708_ = lean_ctor_get(v_a_2707_, 0);
lean_inc(v_fvarId_2708_);
lean_inc_ref(v_args_2655_);
lean_inc_ref(v_i_2653_);
lean_inc_ref(v_decl_2646_);
v___x_2709_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkSlowPath(v_decl_2646_, v_i_2653_, v_args_2655_, v_fvarId_2708_, v_fst_2694_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2709_) == 0)
{
lean_object* v_a_2710_; lean_object* v___x_2711_; 
v_a_2710_ = lean_ctor_get(v___x_2709_, 0);
lean_inc(v_a_2710_);
lean_dec_ref_known(v___x_2709_, 1);
lean_inc(v_fvarId_2708_);
v___x_2711_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_mkFastPath(v_resetTokenId_2636_, v_i_2653_, v_updateHeader_2654_, v_args_2655_, v_fvarId_2708_, v_origAllocId_2638_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
lean_dec(v_origAllocId_2638_);
lean_dec_ref(v_args_2655_);
lean_dec_ref(v_i_2653_);
if (lean_obj_tag(v___x_2711_) == 0)
{
lean_object* v_a_2712_; lean_object* v___x_2713_; 
v_a_2712_ = lean_ctor_get(v___x_2711_, 0);
lean_inc(v_a_2712_);
lean_dec_ref_known(v___x_2711_, 1);
v___x_2713_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_2696_, v_decl_2646_, v_a_2642_);
lean_dec_ref(v_decl_2646_);
if (lean_obj_tag(v___x_2713_) == 0)
{
lean_object* v___x_2714_; lean_object* v___x_2715_; 
lean_dec_ref_known(v___x_2713_, 1);
v___x_2714_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4);
v___x_2715_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_isSharedId_2639_, v___x_2714_, v_currentRetType_2640_, v_a_2710_, v_a_2712_);
if (lean_obj_tag(v___x_2715_) == 0)
{
lean_object* v_a_2716_; lean_object* v___x_2718_; uint8_t v_isShared_2719_; uint8_t v_isSharedCheck_2726_; 
v_a_2716_ = lean_ctor_get(v___x_2715_, 0);
v_isSharedCheck_2726_ = !lean_is_exclusive(v___x_2715_);
if (v_isSharedCheck_2726_ == 0)
{
v___x_2718_ = v___x_2715_;
v_isShared_2719_ = v_isSharedCheck_2726_;
goto v_resetjp_2717_;
}
else
{
lean_inc(v_a_2716_);
lean_dec(v___x_2715_);
v___x_2718_ = lean_box(0);
v_isShared_2719_ = v_isSharedCheck_2726_;
goto v_resetjp_2717_;
}
v_resetjp_2717_:
{
lean_object* v___x_2721_; 
if (v_isShared_2686_ == 0)
{
lean_ctor_set_tag(v___x_2685_, 2);
lean_ctor_set(v___x_2685_, 1, v_a_2716_);
lean_ctor_set(v___x_2685_, 0, v_a_2707_);
v___x_2721_ = v___x_2685_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v_a_2707_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v_a_2716_);
v___x_2721_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
lean_object* v___x_2723_; 
if (v_isShared_2719_ == 0)
{
lean_ctor_set(v___x_2718_, 0, v___x_2721_);
v___x_2723_ = v___x_2718_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2721_);
v___x_2723_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
return v___x_2723_;
}
}
}
}
else
{
lean_dec(v_a_2707_);
lean_del_object(v___x_2685_);
return v___x_2715_;
}
}
else
{
lean_object* v_a_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2734_; 
lean_dec(v_a_2712_);
lean_dec(v_a_2710_);
lean_dec(v_a_2707_);
lean_del_object(v___x_2685_);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
v_a_2727_ = lean_ctor_get(v___x_2713_, 0);
v_isSharedCheck_2734_ = !lean_is_exclusive(v___x_2713_);
if (v_isSharedCheck_2734_ == 0)
{
v___x_2729_ = v___x_2713_;
v_isShared_2730_ = v_isSharedCheck_2734_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_a_2727_);
lean_dec(v___x_2713_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2734_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
lean_object* v___x_2732_; 
if (v_isShared_2730_ == 0)
{
v___x_2732_ = v___x_2729_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v_a_2727_);
v___x_2732_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
return v___x_2732_;
}
}
}
}
else
{
lean_dec(v_a_2710_);
lean_dec(v_a_2707_);
lean_del_object(v___x_2685_);
lean_dec_ref(v_decl_2646_);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
return v___x_2711_;
}
}
else
{
lean_dec(v_a_2707_);
lean_del_object(v___x_2685_);
lean_dec_ref(v_args_2655_);
lean_dec_ref(v_i_2653_);
lean_dec_ref(v_decl_2646_);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
return v___x_2709_;
}
}
else
{
lean_object* v_a_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2742_; 
lean_dec(v_fst_2694_);
lean_del_object(v___x_2685_);
lean_dec_ref(v_args_2655_);
lean_dec_ref(v_i_2653_);
lean_dec_ref(v_decl_2646_);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
v_a_2735_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2742_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2742_ == 0)
{
v___x_2737_ = v___x_2706_;
v_isShared_2738_ = v_isSharedCheck_2742_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_a_2735_);
lean_dec(v___x_2706_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2742_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
lean_object* v___x_2740_; 
if (v_isShared_2738_ == 0)
{
v___x_2740_ = v___x_2737_;
goto v_reusejp_2739_;
}
else
{
lean_object* v_reuseFailAlloc_2741_; 
v_reuseFailAlloc_2741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2741_, 0, v_a_2735_);
v___x_2740_ = v_reuseFailAlloc_2741_;
goto v_reusejp_2739_;
}
v_reusejp_2739_:
{
return v___x_2740_;
}
}
}
}
else
{
lean_object* v_a_2743_; lean_object* v___x_2745_; uint8_t v_isShared_2746_; uint8_t v_isSharedCheck_2750_; 
lean_dec_ref(v___x_2699_);
lean_dec_ref(v___x_2697_);
lean_dec(v_fst_2694_);
lean_del_object(v___x_2685_);
lean_dec_ref(v_args_2655_);
lean_dec_ref(v_i_2653_);
lean_dec_ref(v_decl_2646_);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
v_a_2743_ = lean_ctor_get(v___x_2701_, 0);
v_isSharedCheck_2750_ = !lean_is_exclusive(v___x_2701_);
if (v_isSharedCheck_2750_ == 0)
{
v___x_2745_ = v___x_2701_;
v_isShared_2746_ = v_isSharedCheck_2750_;
goto v_resetjp_2744_;
}
else
{
lean_inc(v_a_2743_);
lean_dec(v___x_2701_);
v___x_2745_ = lean_box(0);
v_isShared_2746_ = v_isSharedCheck_2750_;
goto v_resetjp_2744_;
}
v_resetjp_2744_:
{
lean_object* v___x_2748_; 
if (v_isShared_2746_ == 0)
{
v___x_2748_ = v___x_2745_;
goto v_reusejp_2747_;
}
else
{
lean_object* v_reuseFailAlloc_2749_; 
v_reuseFailAlloc_2749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2749_, 0, v_a_2743_);
v___x_2748_ = v_reuseFailAlloc_2749_;
goto v_reusejp_2747_;
}
v_reusejp_2747_:
{
return v___x_2748_;
}
}
}
}
}
else
{
lean_object* v_a_2752_; lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2759_; 
lean_dec(v_snd_2691_);
lean_del_object(v___x_2685_);
lean_del_object(v___x_2657_);
lean_dec_ref(v_args_2655_);
lean_dec_ref(v_i_2653_);
lean_dec_ref(v_decl_2646_);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
v_a_2752_ = lean_ctor_get(v___x_2692_, 0);
v_isSharedCheck_2759_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2759_ == 0)
{
v___x_2754_ = v___x_2692_;
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
else
{
lean_inc(v_a_2752_);
lean_dec(v___x_2692_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v___x_2757_; 
if (v_isShared_2755_ == 0)
{
v___x_2757_ = v___x_2754_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v_a_2752_);
v___x_2757_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
return v___x_2757_;
}
}
}
}
else
{
lean_object* v_a_2760_; lean_object* v___x_2762_; uint8_t v_isShared_2763_; uint8_t v_isSharedCheck_2767_; 
lean_del_object(v___x_2685_);
lean_del_object(v___x_2657_);
lean_dec_ref(v_args_2655_);
lean_dec_ref(v_i_2653_);
lean_dec_ref(v_decl_2646_);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
v_a_2760_ = lean_ctor_get(v___x_2688_, 0);
v_isSharedCheck_2767_ = !lean_is_exclusive(v___x_2688_);
if (v_isSharedCheck_2767_ == 0)
{
v___x_2762_ = v___x_2688_;
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
else
{
lean_inc(v_a_2760_);
lean_dec(v___x_2688_);
v___x_2762_ = lean_box(0);
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
v_resetjp_2761_:
{
lean_object* v___x_2765_; 
if (v_isShared_2763_ == 0)
{
v___x_2765_ = v___x_2762_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v_a_2760_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
}
}
}
}
}
else
{
lean_object* v_k_2772_; lean_object* v___x_2773_; 
lean_dec(v_value_2647_);
v_k_2772_ = lean_ctor_get(v_code_2637_, 1);
lean_inc_ref(v_k_2772_);
v___x_2773_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_2772_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2773_) == 0)
{
lean_object* v_a_2774_; lean_object* v___x_2776_; uint8_t v_isShared_2777_; uint8_t v_isSharedCheck_2796_; 
v_a_2774_ = lean_ctor_get(v___x_2773_, 0);
v_isSharedCheck_2796_ = !lean_is_exclusive(v___x_2773_);
if (v_isSharedCheck_2796_ == 0)
{
v___x_2776_ = v___x_2773_;
v_isShared_2777_ = v_isSharedCheck_2796_;
goto v_resetjp_2775_;
}
else
{
lean_inc(v_a_2774_);
lean_dec(v___x_2773_);
v___x_2776_ = lean_box(0);
v_isShared_2777_ = v_isSharedCheck_2796_;
goto v_resetjp_2775_;
}
v_resetjp_2775_:
{
size_t v___x_2778_; size_t v___x_2779_; uint8_t v___x_2780_; 
v___x_2778_ = lean_ptr_addr(v_k_2772_);
v___x_2779_ = lean_ptr_addr(v_a_2774_);
v___x_2780_ = lean_usize_dec_eq(v___x_2778_, v___x_2779_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2782_; uint8_t v_isShared_2783_; uint8_t v_isSharedCheck_2790_; 
lean_inc_ref(v_decl_2646_);
v_isSharedCheck_2790_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2790_ == 0)
{
lean_object* v_unused_2791_; lean_object* v_unused_2792_; 
v_unused_2791_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2791_);
v_unused_2792_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2792_);
v___x_2782_ = v_code_2637_;
v_isShared_2783_ = v_isSharedCheck_2790_;
goto v_resetjp_2781_;
}
else
{
lean_dec(v_code_2637_);
v___x_2782_ = lean_box(0);
v_isShared_2783_ = v_isSharedCheck_2790_;
goto v_resetjp_2781_;
}
v_resetjp_2781_:
{
lean_object* v___x_2785_; 
if (v_isShared_2783_ == 0)
{
lean_ctor_set(v___x_2782_, 1, v_a_2774_);
v___x_2785_ = v___x_2782_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v_decl_2646_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_a_2774_);
v___x_2785_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2787_; 
if (v_isShared_2777_ == 0)
{
lean_ctor_set(v___x_2776_, 0, v___x_2785_);
v___x_2787_ = v___x_2776_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v___x_2785_);
v___x_2787_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
return v___x_2787_;
}
}
}
}
else
{
lean_object* v___x_2794_; 
lean_dec(v_a_2774_);
if (v_isShared_2777_ == 0)
{
lean_ctor_set(v___x_2776_, 0, v_code_2637_);
v___x_2794_ = v___x_2776_;
goto v_reusejp_2793_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v_code_2637_);
v___x_2794_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2793_;
}
v_reusejp_2793_:
{
return v___x_2794_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 2);
return v___x_2773_;
}
}
}
case 2:
{
lean_object* v_decl_2797_; lean_object* v_k_2798_; lean_object* v_params_2799_; lean_object* v_type_2800_; lean_object* v_value_2801_; uint8_t v___x_2802_; lean_object* v___x_2803_; 
v_decl_2797_ = lean_ctor_get(v_code_2637_, 0);
v_k_2798_ = lean_ctor_get(v_code_2637_, 1);
v_params_2799_ = lean_ctor_get(v_decl_2797_, 2);
v_type_2800_ = lean_ctor_get(v_decl_2797_, 3);
v_value_2801_ = lean_ctor_get(v_decl_2797_, 4);
v___x_2802_ = 1;
lean_inc_ref(v_type_2800_);
lean_inc(v_isSharedId_2639_);
lean_inc(v_origAllocId_2638_);
lean_inc_ref(v_value_2801_);
lean_inc(v_resetTokenId_2636_);
v___x_2803_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_value_2801_, v_origAllocId_2638_, v_isSharedId_2639_, v_type_2800_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2803_) == 0)
{
lean_object* v_a_2804_; lean_object* v___x_2805_; 
v_a_2804_ = lean_ctor_get(v___x_2803_, 0);
lean_inc(v_a_2804_);
lean_dec_ref_known(v___x_2803_, 1);
lean_inc_ref(v_params_2799_);
lean_inc_ref(v_type_2800_);
lean_inc_ref(v_decl_2797_);
v___x_2805_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2802_, v_decl_2797_, v_type_2800_, v_params_2799_, v_a_2804_, v_a_2642_);
if (lean_obj_tag(v___x_2805_) == 0)
{
lean_object* v_a_2806_; lean_object* v___x_2807_; 
v_a_2806_ = lean_ctor_get(v___x_2805_, 0);
lean_inc(v_a_2806_);
lean_dec_ref_known(v___x_2805_, 1);
lean_inc_ref(v_k_2798_);
v___x_2807_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_2798_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2807_) == 0)
{
lean_object* v_a_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2845_; 
v_a_2808_ = lean_ctor_get(v___x_2807_, 0);
v_isSharedCheck_2845_ = !lean_is_exclusive(v___x_2807_);
if (v_isSharedCheck_2845_ == 0)
{
v___x_2810_ = v___x_2807_;
v_isShared_2811_ = v_isSharedCheck_2845_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_a_2808_);
lean_dec(v___x_2807_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2845_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
size_t v___x_2812_; size_t v___x_2813_; uint8_t v___x_2814_; 
v___x_2812_ = lean_ptr_addr(v_k_2798_);
v___x_2813_ = lean_ptr_addr(v_a_2808_);
v___x_2814_ = lean_usize_dec_eq(v___x_2812_, v___x_2813_);
if (v___x_2814_ == 0)
{
lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2824_; 
v_isSharedCheck_2824_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2824_ == 0)
{
lean_object* v_unused_2825_; lean_object* v_unused_2826_; 
v_unused_2825_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2825_);
v_unused_2826_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2826_);
v___x_2816_ = v_code_2637_;
v_isShared_2817_ = v_isSharedCheck_2824_;
goto v_resetjp_2815_;
}
else
{
lean_dec(v_code_2637_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2824_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___x_2819_; 
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 1, v_a_2808_);
lean_ctor_set(v___x_2816_, 0, v_a_2806_);
v___x_2819_ = v___x_2816_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v_a_2806_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_a_2808_);
v___x_2819_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
lean_object* v___x_2821_; 
if (v_isShared_2811_ == 0)
{
lean_ctor_set(v___x_2810_, 0, v___x_2819_);
v___x_2821_ = v___x_2810_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2819_);
v___x_2821_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
return v___x_2821_;
}
}
}
}
else
{
size_t v___x_2827_; size_t v___x_2828_; uint8_t v___x_2829_; 
v___x_2827_ = lean_ptr_addr(v_decl_2797_);
v___x_2828_ = lean_ptr_addr(v_a_2806_);
v___x_2829_ = lean_usize_dec_eq(v___x_2827_, v___x_2828_);
if (v___x_2829_ == 0)
{
lean_object* v___x_2831_; uint8_t v_isShared_2832_; uint8_t v_isSharedCheck_2839_; 
v_isSharedCheck_2839_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2839_ == 0)
{
lean_object* v_unused_2840_; lean_object* v_unused_2841_; 
v_unused_2840_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2840_);
v_unused_2841_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2841_);
v___x_2831_ = v_code_2637_;
v_isShared_2832_ = v_isSharedCheck_2839_;
goto v_resetjp_2830_;
}
else
{
lean_dec(v_code_2637_);
v___x_2831_ = lean_box(0);
v_isShared_2832_ = v_isSharedCheck_2839_;
goto v_resetjp_2830_;
}
v_resetjp_2830_:
{
lean_object* v___x_2834_; 
if (v_isShared_2832_ == 0)
{
lean_ctor_set(v___x_2831_, 1, v_a_2808_);
lean_ctor_set(v___x_2831_, 0, v_a_2806_);
v___x_2834_ = v___x_2831_;
goto v_reusejp_2833_;
}
else
{
lean_object* v_reuseFailAlloc_2838_; 
v_reuseFailAlloc_2838_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2838_, 0, v_a_2806_);
lean_ctor_set(v_reuseFailAlloc_2838_, 1, v_a_2808_);
v___x_2834_ = v_reuseFailAlloc_2838_;
goto v_reusejp_2833_;
}
v_reusejp_2833_:
{
lean_object* v___x_2836_; 
if (v_isShared_2811_ == 0)
{
lean_ctor_set(v___x_2810_, 0, v___x_2834_);
v___x_2836_ = v___x_2810_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2837_; 
v_reuseFailAlloc_2837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2837_, 0, v___x_2834_);
v___x_2836_ = v_reuseFailAlloc_2837_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
return v___x_2836_;
}
}
}
}
else
{
lean_object* v___x_2843_; 
lean_dec(v_a_2808_);
lean_dec(v_a_2806_);
if (v_isShared_2811_ == 0)
{
lean_ctor_set(v___x_2810_, 0, v_code_2637_);
v___x_2843_ = v___x_2810_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v_code_2637_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
return v___x_2843_;
}
}
}
}
}
else
{
lean_dec(v_a_2806_);
lean_dec_ref_known(v_code_2637_, 2);
return v___x_2807_;
}
}
else
{
lean_object* v_a_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2853_; 
lean_dec_ref_known(v_code_2637_, 2);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
v_a_2846_ = lean_ctor_get(v___x_2805_, 0);
v_isSharedCheck_2853_ = !lean_is_exclusive(v___x_2805_);
if (v_isSharedCheck_2853_ == 0)
{
v___x_2848_ = v___x_2805_;
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_a_2846_);
lean_dec(v___x_2805_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2851_; 
if (v_isShared_2849_ == 0)
{
v___x_2851_ = v___x_2848_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_a_2846_);
v___x_2851_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
return v___x_2851_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 2);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
return v___x_2803_;
}
}
case 4:
{
lean_object* v_cases_2854_; lean_object* v_typeName_2855_; lean_object* v_resultType_2856_; lean_object* v_discr_2857_; lean_object* v_alts_2858_; lean_object* v___x_2860_; uint8_t v_isShared_2861_; uint8_t v_isSharedCheck_2897_; 
lean_dec_ref(v_currentRetType_2640_);
v_cases_2854_ = lean_ctor_get(v_code_2637_, 0);
lean_inc_ref(v_cases_2854_);
v_typeName_2855_ = lean_ctor_get(v_cases_2854_, 0);
v_resultType_2856_ = lean_ctor_get(v_cases_2854_, 1);
v_discr_2857_ = lean_ctor_get(v_cases_2854_, 2);
v_alts_2858_ = lean_ctor_get(v_cases_2854_, 3);
v_isSharedCheck_2897_ = !lean_is_exclusive(v_cases_2854_);
if (v_isSharedCheck_2897_ == 0)
{
v___x_2860_ = v_cases_2854_;
v_isShared_2861_ = v_isSharedCheck_2897_;
goto v_resetjp_2859_;
}
else
{
lean_inc(v_alts_2858_);
lean_inc(v_discr_2857_);
lean_inc(v_resultType_2856_);
lean_inc(v_typeName_2855_);
lean_dec(v_cases_2854_);
v___x_2860_ = lean_box(0);
v_isShared_2861_ = v_isSharedCheck_2897_;
goto v_resetjp_2859_;
}
v_resetjp_2859_:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; 
v___x_2862_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_2858_);
lean_inc_ref(v_resultType_2856_);
v___x_2863_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(v_resetTokenId_2636_, v_origAllocId_2638_, v_isSharedId_2639_, v_resultType_2856_, v___x_2862_, v_alts_2858_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2863_) == 0)
{
lean_object* v_a_2864_; lean_object* v___x_2866_; uint8_t v_isShared_2867_; uint8_t v_isSharedCheck_2888_; 
v_a_2864_ = lean_ctor_get(v___x_2863_, 0);
v_isSharedCheck_2888_ = !lean_is_exclusive(v___x_2863_);
if (v_isSharedCheck_2888_ == 0)
{
v___x_2866_ = v___x_2863_;
v_isShared_2867_ = v_isSharedCheck_2888_;
goto v_resetjp_2865_;
}
else
{
lean_inc(v_a_2864_);
lean_dec(v___x_2863_);
v___x_2866_ = lean_box(0);
v_isShared_2867_ = v_isSharedCheck_2888_;
goto v_resetjp_2865_;
}
v_resetjp_2865_:
{
size_t v___x_2868_; size_t v___x_2869_; uint8_t v___x_2870_; 
v___x_2868_ = lean_ptr_addr(v_alts_2858_);
lean_dec_ref(v_alts_2858_);
v___x_2869_ = lean_ptr_addr(v_a_2864_);
v___x_2870_ = lean_usize_dec_eq(v___x_2868_, v___x_2869_);
if (v___x_2870_ == 0)
{
lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2883_; 
v_isSharedCheck_2883_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2883_ == 0)
{
lean_object* v_unused_2884_; 
v_unused_2884_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2884_);
v___x_2872_ = v_code_2637_;
v_isShared_2873_ = v_isSharedCheck_2883_;
goto v_resetjp_2871_;
}
else
{
lean_dec(v_code_2637_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2883_;
goto v_resetjp_2871_;
}
v_resetjp_2871_:
{
lean_object* v___x_2875_; 
if (v_isShared_2861_ == 0)
{
lean_ctor_set(v___x_2860_, 3, v_a_2864_);
v___x_2875_ = v___x_2860_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_typeName_2855_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v_resultType_2856_);
lean_ctor_set(v_reuseFailAlloc_2882_, 2, v_discr_2857_);
lean_ctor_set(v_reuseFailAlloc_2882_, 3, v_a_2864_);
v___x_2875_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
lean_object* v___x_2877_; 
if (v_isShared_2873_ == 0)
{
lean_ctor_set(v___x_2872_, 0, v___x_2875_);
v___x_2877_ = v___x_2872_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2875_);
v___x_2877_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
lean_object* v___x_2879_; 
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 0, v___x_2877_);
v___x_2879_ = v___x_2866_;
goto v_reusejp_2878_;
}
else
{
lean_object* v_reuseFailAlloc_2880_; 
v_reuseFailAlloc_2880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2880_, 0, v___x_2877_);
v___x_2879_ = v_reuseFailAlloc_2880_;
goto v_reusejp_2878_;
}
v_reusejp_2878_:
{
return v___x_2879_;
}
}
}
}
}
else
{
lean_object* v___x_2886_; 
lean_dec(v_a_2864_);
lean_del_object(v___x_2860_);
lean_dec(v_discr_2857_);
lean_dec_ref(v_resultType_2856_);
lean_dec(v_typeName_2855_);
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 0, v_code_2637_);
v___x_2886_ = v___x_2866_;
goto v_reusejp_2885_;
}
else
{
lean_object* v_reuseFailAlloc_2887_; 
v_reuseFailAlloc_2887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2887_, 0, v_code_2637_);
v___x_2886_ = v_reuseFailAlloc_2887_;
goto v_reusejp_2885_;
}
v_reusejp_2885_:
{
return v___x_2886_;
}
}
}
}
else
{
lean_object* v_a_2889_; lean_object* v___x_2891_; uint8_t v_isShared_2892_; uint8_t v_isSharedCheck_2896_; 
lean_del_object(v___x_2860_);
lean_dec_ref(v_alts_2858_);
lean_dec(v_discr_2857_);
lean_dec_ref(v_resultType_2856_);
lean_dec(v_typeName_2855_);
lean_dec_ref_known(v_code_2637_, 1);
v_a_2889_ = lean_ctor_get(v___x_2863_, 0);
v_isSharedCheck_2896_ = !lean_is_exclusive(v___x_2863_);
if (v_isSharedCheck_2896_ == 0)
{
v___x_2891_ = v___x_2863_;
v_isShared_2892_ = v_isSharedCheck_2896_;
goto v_resetjp_2890_;
}
else
{
lean_inc(v_a_2889_);
lean_dec(v___x_2863_);
v___x_2891_ = lean_box(0);
v_isShared_2892_ = v_isSharedCheck_2896_;
goto v_resetjp_2890_;
}
v_resetjp_2890_:
{
lean_object* v___x_2894_; 
if (v_isShared_2892_ == 0)
{
v___x_2894_ = v___x_2891_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v_a_2889_);
v___x_2894_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
return v___x_2894_;
}
}
}
}
}
case 7:
{
lean_object* v_fvarId_2898_; lean_object* v_i_2899_; lean_object* v_y_2900_; lean_object* v_k_2901_; lean_object* v___x_2902_; 
v_fvarId_2898_ = lean_ctor_get(v_code_2637_, 0);
v_i_2899_ = lean_ctor_get(v_code_2637_, 1);
v_y_2900_ = lean_ctor_get(v_code_2637_, 2);
v_k_2901_ = lean_ctor_get(v_code_2637_, 3);
lean_inc_ref(v_k_2901_);
v___x_2902_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_2901_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; lean_object* v___x_2905_; uint8_t v_isShared_2906_; uint8_t v_isSharedCheck_2927_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2927_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2927_ == 0)
{
v___x_2905_ = v___x_2902_;
v_isShared_2906_ = v_isSharedCheck_2927_;
goto v_resetjp_2904_;
}
else
{
lean_inc(v_a_2903_);
lean_dec(v___x_2902_);
v___x_2905_ = lean_box(0);
v_isShared_2906_ = v_isSharedCheck_2927_;
goto v_resetjp_2904_;
}
v_resetjp_2904_:
{
size_t v___x_2907_; size_t v___x_2908_; uint8_t v___x_2909_; 
v___x_2907_ = lean_ptr_addr(v_k_2901_);
v___x_2908_ = lean_ptr_addr(v_a_2903_);
v___x_2909_ = lean_usize_dec_eq(v___x_2907_, v___x_2908_);
if (v___x_2909_ == 0)
{
lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_2919_; 
lean_inc(v_y_2900_);
lean_inc(v_i_2899_);
lean_inc(v_fvarId_2898_);
v_isSharedCheck_2919_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2919_ == 0)
{
lean_object* v_unused_2920_; lean_object* v_unused_2921_; lean_object* v_unused_2922_; lean_object* v_unused_2923_; 
v_unused_2920_ = lean_ctor_get(v_code_2637_, 3);
lean_dec(v_unused_2920_);
v_unused_2921_ = lean_ctor_get(v_code_2637_, 2);
lean_dec(v_unused_2921_);
v_unused_2922_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2922_);
v_unused_2923_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2923_);
v___x_2911_ = v_code_2637_;
v_isShared_2912_ = v_isSharedCheck_2919_;
goto v_resetjp_2910_;
}
else
{
lean_dec(v_code_2637_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_2919_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
lean_object* v___x_2914_; 
if (v_isShared_2912_ == 0)
{
lean_ctor_set(v___x_2911_, 3, v_a_2903_);
v___x_2914_ = v___x_2911_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v_fvarId_2898_);
lean_ctor_set(v_reuseFailAlloc_2918_, 1, v_i_2899_);
lean_ctor_set(v_reuseFailAlloc_2918_, 2, v_y_2900_);
lean_ctor_set(v_reuseFailAlloc_2918_, 3, v_a_2903_);
v___x_2914_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
lean_object* v___x_2916_; 
if (v_isShared_2906_ == 0)
{
lean_ctor_set(v___x_2905_, 0, v___x_2914_);
v___x_2916_ = v___x_2905_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v___x_2914_);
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
else
{
lean_object* v___x_2925_; 
lean_dec(v_a_2903_);
if (v_isShared_2906_ == 0)
{
lean_ctor_set(v___x_2905_, 0, v_code_2637_);
v___x_2925_ = v___x_2905_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v_code_2637_);
v___x_2925_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
return v___x_2925_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 4);
return v___x_2902_;
}
}
case 8:
{
lean_object* v_fvarId_2928_; lean_object* v_i_2929_; lean_object* v_y_2930_; lean_object* v_k_2931_; lean_object* v___x_2932_; 
v_fvarId_2928_ = lean_ctor_get(v_code_2637_, 0);
v_i_2929_ = lean_ctor_get(v_code_2637_, 1);
v_y_2930_ = lean_ctor_get(v_code_2637_, 2);
v_k_2931_ = lean_ctor_get(v_code_2637_, 3);
lean_inc_ref(v_k_2931_);
v___x_2932_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_2931_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2932_) == 0)
{
lean_object* v_a_2933_; lean_object* v___x_2935_; uint8_t v_isShared_2936_; uint8_t v_isSharedCheck_2957_; 
v_a_2933_ = lean_ctor_get(v___x_2932_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___x_2932_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2935_ = v___x_2932_;
v_isShared_2936_ = v_isSharedCheck_2957_;
goto v_resetjp_2934_;
}
else
{
lean_inc(v_a_2933_);
lean_dec(v___x_2932_);
v___x_2935_ = lean_box(0);
v_isShared_2936_ = v_isSharedCheck_2957_;
goto v_resetjp_2934_;
}
v_resetjp_2934_:
{
size_t v___x_2937_; size_t v___x_2938_; uint8_t v___x_2939_; 
v___x_2937_ = lean_ptr_addr(v_k_2931_);
v___x_2938_ = lean_ptr_addr(v_a_2933_);
v___x_2939_ = lean_usize_dec_eq(v___x_2937_, v___x_2938_);
if (v___x_2939_ == 0)
{
lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2949_; 
lean_inc(v_y_2930_);
lean_inc(v_i_2929_);
lean_inc(v_fvarId_2928_);
v_isSharedCheck_2949_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2949_ == 0)
{
lean_object* v_unused_2950_; lean_object* v_unused_2951_; lean_object* v_unused_2952_; lean_object* v_unused_2953_; 
v_unused_2950_ = lean_ctor_get(v_code_2637_, 3);
lean_dec(v_unused_2950_);
v_unused_2951_ = lean_ctor_get(v_code_2637_, 2);
lean_dec(v_unused_2951_);
v_unused_2952_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2952_);
v_unused_2953_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2953_);
v___x_2941_ = v_code_2637_;
v_isShared_2942_ = v_isSharedCheck_2949_;
goto v_resetjp_2940_;
}
else
{
lean_dec(v_code_2637_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2949_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2944_; 
if (v_isShared_2942_ == 0)
{
lean_ctor_set(v___x_2941_, 3, v_a_2933_);
v___x_2944_ = v___x_2941_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_fvarId_2928_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v_i_2929_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_y_2930_);
lean_ctor_set(v_reuseFailAlloc_2948_, 3, v_a_2933_);
v___x_2944_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
lean_object* v___x_2946_; 
if (v_isShared_2936_ == 0)
{
lean_ctor_set(v___x_2935_, 0, v___x_2944_);
v___x_2946_ = v___x_2935_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v___x_2944_);
v___x_2946_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
return v___x_2946_;
}
}
}
}
else
{
lean_object* v___x_2955_; 
lean_dec(v_a_2933_);
if (v_isShared_2936_ == 0)
{
lean_ctor_set(v___x_2935_, 0, v_code_2637_);
v___x_2955_ = v___x_2935_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_code_2637_);
v___x_2955_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
return v___x_2955_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 4);
return v___x_2932_;
}
}
case 9:
{
lean_object* v_fvarId_2958_; lean_object* v_i_2959_; lean_object* v_offset_2960_; lean_object* v_y_2961_; lean_object* v_ty_2962_; lean_object* v_k_2963_; lean_object* v___x_2964_; 
v_fvarId_2958_ = lean_ctor_get(v_code_2637_, 0);
v_i_2959_ = lean_ctor_get(v_code_2637_, 1);
v_offset_2960_ = lean_ctor_get(v_code_2637_, 2);
v_y_2961_ = lean_ctor_get(v_code_2637_, 3);
v_ty_2962_ = lean_ctor_get(v_code_2637_, 4);
v_k_2963_ = lean_ctor_get(v_code_2637_, 5);
lean_inc_ref(v_k_2963_);
v___x_2964_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_2963_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2964_) == 0)
{
lean_object* v_a_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2991_; 
v_a_2965_ = lean_ctor_get(v___x_2964_, 0);
v_isSharedCheck_2991_ = !lean_is_exclusive(v___x_2964_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2967_ = v___x_2964_;
v_isShared_2968_ = v_isSharedCheck_2991_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_a_2965_);
lean_dec(v___x_2964_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2991_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
size_t v___x_2969_; size_t v___x_2970_; uint8_t v___x_2971_; 
v___x_2969_ = lean_ptr_addr(v_k_2963_);
v___x_2970_ = lean_ptr_addr(v_a_2965_);
v___x_2971_ = lean_usize_dec_eq(v___x_2969_, v___x_2970_);
if (v___x_2971_ == 0)
{
lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2981_; 
lean_inc_ref(v_ty_2962_);
lean_inc(v_y_2961_);
lean_inc(v_offset_2960_);
lean_inc(v_i_2959_);
lean_inc(v_fvarId_2958_);
v_isSharedCheck_2981_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_2981_ == 0)
{
lean_object* v_unused_2982_; lean_object* v_unused_2983_; lean_object* v_unused_2984_; lean_object* v_unused_2985_; lean_object* v_unused_2986_; lean_object* v_unused_2987_; 
v_unused_2982_ = lean_ctor_get(v_code_2637_, 5);
lean_dec(v_unused_2982_);
v_unused_2983_ = lean_ctor_get(v_code_2637_, 4);
lean_dec(v_unused_2983_);
v_unused_2984_ = lean_ctor_get(v_code_2637_, 3);
lean_dec(v_unused_2984_);
v_unused_2985_ = lean_ctor_get(v_code_2637_, 2);
lean_dec(v_unused_2985_);
v_unused_2986_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_2986_);
v_unused_2987_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_2987_);
v___x_2973_ = v_code_2637_;
v_isShared_2974_ = v_isSharedCheck_2981_;
goto v_resetjp_2972_;
}
else
{
lean_dec(v_code_2637_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_2981_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v___x_2976_; 
if (v_isShared_2974_ == 0)
{
lean_ctor_set(v___x_2973_, 5, v_a_2965_);
v___x_2976_ = v___x_2973_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_fvarId_2958_);
lean_ctor_set(v_reuseFailAlloc_2980_, 1, v_i_2959_);
lean_ctor_set(v_reuseFailAlloc_2980_, 2, v_offset_2960_);
lean_ctor_set(v_reuseFailAlloc_2980_, 3, v_y_2961_);
lean_ctor_set(v_reuseFailAlloc_2980_, 4, v_ty_2962_);
lean_ctor_set(v_reuseFailAlloc_2980_, 5, v_a_2965_);
v___x_2976_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
lean_object* v___x_2978_; 
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 0, v___x_2976_);
v___x_2978_ = v___x_2967_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v___x_2976_);
v___x_2978_ = v_reuseFailAlloc_2979_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
return v___x_2978_;
}
}
}
}
else
{
lean_object* v___x_2989_; 
lean_dec(v_a_2965_);
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 0, v_code_2637_);
v___x_2989_ = v___x_2967_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v_code_2637_);
v___x_2989_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
return v___x_2989_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 6);
return v___x_2964_;
}
}
case 10:
{
lean_object* v_fvarId_2992_; lean_object* v_cidx_2993_; lean_object* v_k_2994_; lean_object* v___x_2995_; 
v_fvarId_2992_ = lean_ctor_get(v_code_2637_, 0);
v_cidx_2993_ = lean_ctor_get(v_code_2637_, 1);
v_k_2994_ = lean_ctor_get(v_code_2637_, 2);
lean_inc_ref(v_k_2994_);
v___x_2995_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_2994_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_2995_) == 0)
{
lean_object* v_a_2996_; lean_object* v___x_2998_; uint8_t v_isShared_2999_; uint8_t v_isSharedCheck_3019_; 
v_a_2996_ = lean_ctor_get(v___x_2995_, 0);
v_isSharedCheck_3019_ = !lean_is_exclusive(v___x_2995_);
if (v_isSharedCheck_3019_ == 0)
{
v___x_2998_ = v___x_2995_;
v_isShared_2999_ = v_isSharedCheck_3019_;
goto v_resetjp_2997_;
}
else
{
lean_inc(v_a_2996_);
lean_dec(v___x_2995_);
v___x_2998_ = lean_box(0);
v_isShared_2999_ = v_isSharedCheck_3019_;
goto v_resetjp_2997_;
}
v_resetjp_2997_:
{
size_t v___x_3000_; size_t v___x_3001_; uint8_t v___x_3002_; 
v___x_3000_ = lean_ptr_addr(v_k_2994_);
v___x_3001_ = lean_ptr_addr(v_a_2996_);
v___x_3002_ = lean_usize_dec_eq(v___x_3000_, v___x_3001_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3012_; 
lean_inc(v_cidx_2993_);
lean_inc(v_fvarId_2992_);
v_isSharedCheck_3012_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_3012_ == 0)
{
lean_object* v_unused_3013_; lean_object* v_unused_3014_; lean_object* v_unused_3015_; 
v_unused_3013_ = lean_ctor_get(v_code_2637_, 2);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_3014_);
v_unused_3015_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_3015_);
v___x_3004_ = v_code_2637_;
v_isShared_3005_ = v_isSharedCheck_3012_;
goto v_resetjp_3003_;
}
else
{
lean_dec(v_code_2637_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3012_;
goto v_resetjp_3003_;
}
v_resetjp_3003_:
{
lean_object* v___x_3007_; 
if (v_isShared_3005_ == 0)
{
lean_ctor_set(v___x_3004_, 2, v_a_2996_);
v___x_3007_ = v___x_3004_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v_fvarId_2992_);
lean_ctor_set(v_reuseFailAlloc_3011_, 1, v_cidx_2993_);
lean_ctor_set(v_reuseFailAlloc_3011_, 2, v_a_2996_);
v___x_3007_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
lean_object* v___x_3009_; 
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 0, v___x_3007_);
v___x_3009_ = v___x_2998_;
goto v_reusejp_3008_;
}
else
{
lean_object* v_reuseFailAlloc_3010_; 
v_reuseFailAlloc_3010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3010_, 0, v___x_3007_);
v___x_3009_ = v_reuseFailAlloc_3010_;
goto v_reusejp_3008_;
}
v_reusejp_3008_:
{
return v___x_3009_;
}
}
}
}
else
{
lean_object* v___x_3017_; 
lean_dec(v_a_2996_);
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 0, v_code_2637_);
v___x_3017_ = v___x_2998_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_code_2637_);
v___x_3017_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
return v___x_3017_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 3);
return v___x_2995_;
}
}
case 11:
{
lean_object* v_fvarId_3020_; lean_object* v_n_3021_; uint8_t v_check_3022_; uint8_t v_persistent_3023_; lean_object* v_k_3024_; lean_object* v___x_3025_; 
v_fvarId_3020_ = lean_ctor_get(v_code_2637_, 0);
v_n_3021_ = lean_ctor_get(v_code_2637_, 1);
v_check_3022_ = lean_ctor_get_uint8(v_code_2637_, sizeof(void*)*3);
v_persistent_3023_ = lean_ctor_get_uint8(v_code_2637_, sizeof(void*)*3 + 1);
v_k_3024_ = lean_ctor_get(v_code_2637_, 2);
lean_inc_ref(v_k_3024_);
v___x_3025_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_3024_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_3025_) == 0)
{
lean_object* v_a_3026_; lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3049_; 
v_a_3026_ = lean_ctor_get(v___x_3025_, 0);
v_isSharedCheck_3049_ = !lean_is_exclusive(v___x_3025_);
if (v_isSharedCheck_3049_ == 0)
{
v___x_3028_ = v___x_3025_;
v_isShared_3029_ = v_isSharedCheck_3049_;
goto v_resetjp_3027_;
}
else
{
lean_inc(v_a_3026_);
lean_dec(v___x_3025_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3049_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
size_t v___x_3030_; size_t v___x_3031_; uint8_t v___x_3032_; 
v___x_3030_ = lean_ptr_addr(v_k_3024_);
v___x_3031_ = lean_ptr_addr(v_a_3026_);
v___x_3032_ = lean_usize_dec_eq(v___x_3030_, v___x_3031_);
if (v___x_3032_ == 0)
{
lean_object* v___x_3034_; uint8_t v_isShared_3035_; uint8_t v_isSharedCheck_3042_; 
lean_inc(v_n_3021_);
lean_inc(v_fvarId_3020_);
v_isSharedCheck_3042_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_3042_ == 0)
{
lean_object* v_unused_3043_; lean_object* v_unused_3044_; lean_object* v_unused_3045_; 
v_unused_3043_ = lean_ctor_get(v_code_2637_, 2);
lean_dec(v_unused_3043_);
v_unused_3044_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_3044_);
v_unused_3045_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_3045_);
v___x_3034_ = v_code_2637_;
v_isShared_3035_ = v_isSharedCheck_3042_;
goto v_resetjp_3033_;
}
else
{
lean_dec(v_code_2637_);
v___x_3034_ = lean_box(0);
v_isShared_3035_ = v_isSharedCheck_3042_;
goto v_resetjp_3033_;
}
v_resetjp_3033_:
{
lean_object* v___x_3037_; 
if (v_isShared_3035_ == 0)
{
lean_ctor_set(v___x_3034_, 2, v_a_3026_);
v___x_3037_ = v___x_3034_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v_fvarId_3020_);
lean_ctor_set(v_reuseFailAlloc_3041_, 1, v_n_3021_);
lean_ctor_set(v_reuseFailAlloc_3041_, 2, v_a_3026_);
lean_ctor_set_uint8(v_reuseFailAlloc_3041_, sizeof(void*)*3, v_check_3022_);
lean_ctor_set_uint8(v_reuseFailAlloc_3041_, sizeof(void*)*3 + 1, v_persistent_3023_);
v___x_3037_ = v_reuseFailAlloc_3041_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
lean_object* v___x_3039_; 
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 0, v___x_3037_);
v___x_3039_ = v___x_3028_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v___x_3037_);
v___x_3039_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
return v___x_3039_;
}
}
}
}
else
{
lean_object* v___x_3047_; 
lean_dec(v_a_3026_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 0, v_code_2637_);
v___x_3047_ = v___x_3028_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v_code_2637_);
v___x_3047_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
return v___x_3047_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 3);
return v___x_3025_;
}
}
case 12:
{
lean_object* v_fvarId_3050_; lean_object* v_n_3051_; uint8_t v_check_3052_; uint8_t v_persistent_3053_; lean_object* v_objs_x3f_3054_; lean_object* v_k_3055_; uint8_t v___x_3056_; 
v_fvarId_3050_ = lean_ctor_get(v_code_2637_, 0);
v_n_3051_ = lean_ctor_get(v_code_2637_, 1);
v_check_3052_ = lean_ctor_get_uint8(v_code_2637_, sizeof(void*)*4);
v_persistent_3053_ = lean_ctor_get_uint8(v_code_2637_, sizeof(void*)*4 + 1);
v_objs_x3f_3054_ = lean_ctor_get(v_code_2637_, 2);
v_k_3055_ = lean_ctor_get(v_code_2637_, 3);
v___x_3056_ = l_Lean_instBEqFVarId_beq(v_resetTokenId_2636_, v_fvarId_3050_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3057_; 
lean_inc_ref(v_k_3055_);
v___x_3057_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_3055_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_3057_) == 0)
{
lean_object* v_a_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3082_; 
v_a_3058_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3082_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3082_ == 0)
{
v___x_3060_ = v___x_3057_;
v_isShared_3061_ = v_isSharedCheck_3082_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_a_3058_);
lean_dec(v___x_3057_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3082_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
size_t v___x_3062_; size_t v___x_3063_; uint8_t v___x_3064_; 
v___x_3062_ = lean_ptr_addr(v_k_3055_);
v___x_3063_ = lean_ptr_addr(v_a_3058_);
v___x_3064_ = lean_usize_dec_eq(v___x_3062_, v___x_3063_);
if (v___x_3064_ == 0)
{
lean_object* v___x_3066_; uint8_t v_isShared_3067_; uint8_t v_isSharedCheck_3074_; 
lean_inc(v_objs_x3f_3054_);
lean_inc(v_n_3051_);
lean_inc(v_fvarId_3050_);
v_isSharedCheck_3074_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_3074_ == 0)
{
lean_object* v_unused_3075_; lean_object* v_unused_3076_; lean_object* v_unused_3077_; lean_object* v_unused_3078_; 
v_unused_3075_ = lean_ctor_get(v_code_2637_, 3);
lean_dec(v_unused_3075_);
v_unused_3076_ = lean_ctor_get(v_code_2637_, 2);
lean_dec(v_unused_3076_);
v_unused_3077_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_3077_);
v_unused_3078_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_3078_);
v___x_3066_ = v_code_2637_;
v_isShared_3067_ = v_isSharedCheck_3074_;
goto v_resetjp_3065_;
}
else
{
lean_dec(v_code_2637_);
v___x_3066_ = lean_box(0);
v_isShared_3067_ = v_isSharedCheck_3074_;
goto v_resetjp_3065_;
}
v_resetjp_3065_:
{
lean_object* v___x_3069_; 
if (v_isShared_3067_ == 0)
{
lean_ctor_set(v___x_3066_, 3, v_a_3058_);
v___x_3069_ = v___x_3066_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v_fvarId_3050_);
lean_ctor_set(v_reuseFailAlloc_3073_, 1, v_n_3051_);
lean_ctor_set(v_reuseFailAlloc_3073_, 2, v_objs_x3f_3054_);
lean_ctor_set(v_reuseFailAlloc_3073_, 3, v_a_3058_);
lean_ctor_set_uint8(v_reuseFailAlloc_3073_, sizeof(void*)*4, v_check_3052_);
lean_ctor_set_uint8(v_reuseFailAlloc_3073_, sizeof(void*)*4 + 1, v_persistent_3053_);
v___x_3069_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
lean_object* v___x_3071_; 
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 0, v___x_3069_);
v___x_3071_ = v___x_3060_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v___x_3069_);
v___x_3071_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
return v___x_3071_;
}
}
}
}
else
{
lean_object* v___x_3080_; 
lean_dec(v_a_3058_);
if (v_isShared_3061_ == 0)
{
lean_ctor_set(v___x_3060_, 0, v_code_2637_);
v___x_3080_ = v___x_3060_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3081_; 
v_reuseFailAlloc_3081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3081_, 0, v_code_2637_);
v___x_3080_ = v_reuseFailAlloc_3081_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
return v___x_3080_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 4);
return v___x_3057_;
}
}
else
{
lean_object* v___x_3083_; uint8_t v___x_3084_; 
lean_inc_ref(v_k_3055_);
lean_inc(v_n_3051_);
lean_dec_ref_known(v_code_2637_, 4);
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
v___x_3083_ = lean_unsigned_to_nat(1u);
v___x_3084_ = lean_nat_dec_eq(v_n_3051_, v___x_3083_);
lean_dec(v_n_3051_);
if (v___x_3084_ == 0)
{
lean_object* v___x_3085_; lean_object* v___x_3086_; 
lean_dec_ref(v_k_3055_);
lean_dec(v_resetTokenId_2636_);
v___x_3085_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__7);
v___x_3086_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__2(v___x_3085_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
return v___x_3086_;
}
else
{
lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3087_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_3087_, 0, v_resetTokenId_2636_);
lean_ctor_set(v___x_3087_, 1, v_k_3055_);
v___x_3088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3088_, 0, v___x_3087_);
return v___x_3088_;
}
}
}
case 13:
{
lean_object* v_fvarId_3089_; lean_object* v_k_3090_; lean_object* v___x_3091_; 
v_fvarId_3089_ = lean_ctor_get(v_code_2637_, 0);
v_k_3090_ = lean_ctor_get(v_code_2637_, 1);
lean_inc_ref(v_k_3090_);
v___x_3091_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_2636_, v_k_3090_, v_origAllocId_2638_, v_isSharedId_2639_, v_currentRetType_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
if (lean_obj_tag(v___x_3091_) == 0)
{
lean_object* v_a_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3114_; 
v_a_3092_ = lean_ctor_get(v___x_3091_, 0);
v_isSharedCheck_3114_ = !lean_is_exclusive(v___x_3091_);
if (v_isSharedCheck_3114_ == 0)
{
v___x_3094_ = v___x_3091_;
v_isShared_3095_ = v_isSharedCheck_3114_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_a_3092_);
lean_dec(v___x_3091_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3114_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
size_t v___x_3096_; size_t v___x_3097_; uint8_t v___x_3098_; 
v___x_3096_ = lean_ptr_addr(v_k_3090_);
v___x_3097_ = lean_ptr_addr(v_a_3092_);
v___x_3098_ = lean_usize_dec_eq(v___x_3096_, v___x_3097_);
if (v___x_3098_ == 0)
{
lean_object* v___x_3100_; uint8_t v_isShared_3101_; uint8_t v_isSharedCheck_3108_; 
lean_inc(v_fvarId_3089_);
v_isSharedCheck_3108_ = !lean_is_exclusive(v_code_2637_);
if (v_isSharedCheck_3108_ == 0)
{
lean_object* v_unused_3109_; lean_object* v_unused_3110_; 
v_unused_3109_ = lean_ctor_get(v_code_2637_, 1);
lean_dec(v_unused_3109_);
v_unused_3110_ = lean_ctor_get(v_code_2637_, 0);
lean_dec(v_unused_3110_);
v___x_3100_ = v_code_2637_;
v_isShared_3101_ = v_isSharedCheck_3108_;
goto v_resetjp_3099_;
}
else
{
lean_dec(v_code_2637_);
v___x_3100_ = lean_box(0);
v_isShared_3101_ = v_isSharedCheck_3108_;
goto v_resetjp_3099_;
}
v_resetjp_3099_:
{
lean_object* v___x_3103_; 
if (v_isShared_3101_ == 0)
{
lean_ctor_set(v___x_3100_, 1, v_a_3092_);
v___x_3103_ = v___x_3100_;
goto v_reusejp_3102_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v_fvarId_3089_);
lean_ctor_set(v_reuseFailAlloc_3107_, 1, v_a_3092_);
v___x_3103_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3102_;
}
v_reusejp_3102_:
{
lean_object* v___x_3105_; 
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 0, v___x_3103_);
v___x_3105_ = v___x_3094_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3106_; 
v_reuseFailAlloc_3106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3106_, 0, v___x_3103_);
v___x_3105_ = v_reuseFailAlloc_3106_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
return v___x_3105_;
}
}
}
}
else
{
lean_object* v___x_3112_; 
lean_dec(v_a_3092_);
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 0, v_code_2637_);
v___x_3112_ = v___x_3094_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3113_; 
v_reuseFailAlloc_3113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3113_, 0, v_code_2637_);
v___x_3112_ = v_reuseFailAlloc_3113_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
return v___x_3112_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_2637_, 2);
return v___x_3091_;
}
}
default: 
{
lean_object* v___x_3115_; 
lean_dec_ref(v_currentRetType_2640_);
lean_dec(v_isSharedId_2639_);
lean_dec(v_origAllocId_2638_);
lean_dec(v_resetTokenId_2636_);
v___x_3115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3115_, 0, v_code_2637_);
return v___x_3115_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___lam__0(lean_object* v_resetTokenId_3116_, lean_object* v_origAllocId_3117_, lean_object* v_isSharedId_3118_, lean_object* v_resultType_3119_, lean_object* v_x_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v___x_3126_; 
v___x_3126_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_3116_, v_x_3120_, v_origAllocId_3117_, v_isSharedId_3118_, v_resultType_3119_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
return v___x_3126_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1___boxed(lean_object* v_resetTokenId_3127_, lean_object* v_origAllocId_3128_, lean_object* v_isSharedId_3129_, lean_object* v_resultType_3130_, lean_object* v_i_3131_, lean_object* v_as_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_){
_start:
{
lean_object* v_res_3138_; 
v_res_3138_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__1(v_resetTokenId_3127_, v_origAllocId_3128_, v_isSharedId_3129_, v_resultType_3130_, v_i_3131_, v_as_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_);
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
lean_dec(v___y_3134_);
lean_dec_ref(v___y_3133_);
return v_res_3138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___boxed(lean_object* v_resetTokenId_3139_, lean_object* v_code_3140_, lean_object* v_origAllocId_3141_, lean_object* v_isSharedId_3142_, lean_object* v_currentRetType_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_){
_start:
{
lean_object* v_res_3149_; 
v_res_3149_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_resetTokenId_3139_, v_code_3140_, v_origAllocId_3141_, v_isSharedId_3142_, v_currentRetType_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_);
lean_dec(v_a_3147_);
lean_dec_ref(v_a_3146_);
lean_dec(v_a_3145_);
lean_dec_ref(v_a_3144_);
return v_res_3149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(lean_object* v_currentRetType_3159_, lean_object* v_ds_3160_, lean_object* v_decl_3161_, lean_object* v_nFields_3162_, lean_object* v_origAllocId_3163_, lean_object* v_k_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor(v_nFields_3162_, v_origAllocId_3163_, v_ds_3160_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
if (lean_obj_tag(v___x_3170_) == 0)
{
lean_object* v_a_3171_; lean_object* v_fst_3172_; lean_object* v_snd_3173_; lean_object* v___x_3175_; uint8_t v_isShared_3176_; uint8_t v_isSharedCheck_3294_; 
v_a_3171_ = lean_ctor_get(v___x_3170_, 0);
lean_inc(v_a_3171_);
lean_dec_ref_known(v___x_3170_, 1);
v_fst_3172_ = lean_ctor_get(v_a_3171_, 0);
v_snd_3173_ = lean_ctor_get(v_a_3171_, 1);
v_isSharedCheck_3294_ = !lean_is_exclusive(v_a_3171_);
if (v_isSharedCheck_3294_ == 0)
{
v___x_3175_ = v_a_3171_;
v_isShared_3176_ = v_isSharedCheck_3294_;
goto v_resetjp_3174_;
}
else
{
lean_inc(v_snd_3173_);
lean_inc(v_fst_3172_);
lean_dec(v_a_3171_);
v___x_3175_ = lean_box(0);
v_isShared_3176_ = v_isSharedCheck_3294_;
goto v_resetjp_3174_;
}
v_resetjp_3174_:
{
lean_object* v___x_3177_; lean_object* v___x_3178_; 
v___x_3177_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__1));
v___x_3178_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_3177_, v_a_3166_);
if (lean_obj_tag(v___x_3178_) == 0)
{
lean_object* v_a_3179_; uint8_t v___x_3180_; lean_object* v___x_3181_; uint8_t v___x_3182_; lean_object* v___x_3183_; 
v_a_3179_ = lean_ctor_get(v___x_3178_, 0);
lean_inc(v_a_3179_);
lean_dec_ref_known(v___x_3178_, 1);
v___x_3180_ = 1;
v___x_3181_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont___closed__4);
v___x_3182_ = 0;
v___x_3183_ = l_Lean_Compiler_LCNF_mkParam(v___x_3180_, v_a_3179_, v___x_3181_, v___x_3182_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
if (lean_obj_tag(v___x_3183_) == 0)
{
lean_object* v_a_3184_; lean_object* v_fvarId_3185_; lean_object* v_binderName_3186_; lean_object* v_fvarId_3187_; lean_object* v___x_3188_; 
v_a_3184_ = lean_ctor_get(v___x_3183_, 0);
lean_inc(v_a_3184_);
lean_dec_ref_known(v___x_3183_, 1);
v_fvarId_3185_ = lean_ctor_get(v_decl_3161_, 0);
v_binderName_3186_ = lean_ctor_get(v_decl_3161_, 1);
v_fvarId_3187_ = lean_ctor_get(v_a_3184_, 0);
lean_inc_ref(v_currentRetType_3159_);
lean_inc(v_fvarId_3187_);
lean_inc(v_origAllocId_3163_);
lean_inc(v_fvarId_3185_);
v___x_3188_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont(v_fvarId_3185_, v_k_3164_, v_origAllocId_3163_, v_fvarId_3187_, v_currentRetType_3159_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
if (lean_obj_tag(v___x_3188_) == 0)
{
lean_object* v_a_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; 
v_a_3189_ = lean_ctor_get(v___x_3188_, 0);
lean_inc(v_a_3189_);
lean_dec_ref_known(v___x_3188_, 1);
v___x_3190_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
lean_inc_ref(v_currentRetType_3159_);
v___x_3191_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_a_3189_, v___x_3190_, v_currentRetType_3159_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
if (lean_obj_tag(v___x_3191_) == 0)
{
lean_object* v_a_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3277_; 
v_a_3192_ = lean_ctor_get(v___x_3191_, 0);
v_isSharedCheck_3277_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3277_ == 0)
{
v___x_3194_ = v___x_3191_;
v_isShared_3195_ = v_isSharedCheck_3277_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_a_3192_);
lean_dec(v___x_3191_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3277_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; 
v___x_3196_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath_spec__0___redArg___closed__4);
lean_inc(v_binderName_3186_);
lean_inc(v_fvarId_3185_);
v___x_3197_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3197_, 0, v_fvarId_3185_);
lean_ctor_set(v___x_3197_, 1, v_binderName_3186_);
lean_ctor_set(v___x_3197_, 2, v___x_3196_);
lean_ctor_set_uint8(v___x_3197_, sizeof(void*)*3, v___x_3182_);
v___x_3198_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__3));
v___x_3199_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_3198_, v_a_3166_);
if (lean_obj_tag(v___x_3199_) == 0)
{
lean_object* v_a_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; 
v_a_3200_ = lean_ctor_get(v___x_3199_, 0);
lean_inc(v_a_3200_);
lean_dec_ref_known(v___x_3199_, 1);
v___x_3201_ = lean_unsigned_to_nat(2u);
v___x_3202_ = lean_mk_empty_array_with_capacity(v___x_3201_);
v___x_3203_ = lean_array_push(v___x_3202_, v___x_3197_);
v___x_3204_ = lean_array_push(v___x_3203_, v_a_3184_);
lean_inc_ref(v_currentRetType_3159_);
v___x_3205_ = l_Lean_Compiler_LCNF_mkFunDecl(v___x_3180_, v_a_3200_, v_currentRetType_3159_, v___x_3204_, v_a_3192_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
if (lean_obj_tag(v___x_3205_) == 0)
{
lean_object* v_a_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; 
v_a_3206_ = lean_ctor_get(v___x_3205_, 0);
lean_inc(v_a_3206_);
lean_dec_ref_known(v___x_3205_, 1);
v___x_3207_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___closed__5));
v___x_3208_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_3207_, v_a_3166_);
if (lean_obj_tag(v___x_3208_) == 0)
{
lean_object* v_a_3209_; lean_object* v___x_3211_; 
v_a_3209_ = lean_ctor_get(v___x_3208_, 0);
lean_inc(v_a_3209_);
lean_dec_ref_known(v___x_3208_, 1);
lean_inc(v_origAllocId_3163_);
if (v_isShared_3195_ == 0)
{
lean_ctor_set_tag(v___x_3194_, 15);
lean_ctor_set(v___x_3194_, 0, v_origAllocId_3163_);
v___x_3211_ = v___x_3194_;
goto v_reusejp_3210_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_origAllocId_3163_);
v___x_3211_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3210_;
}
v_reusejp_3210_:
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Lean_Compiler_LCNF_mkLetDecl(v___x_3180_, v_a_3209_, v___x_3181_, v___x_3211_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
if (lean_obj_tag(v___x_3212_) == 0)
{
lean_object* v_a_3213_; lean_object* v_fvarId_3214_; lean_object* v_fvarId_3215_; lean_object* v___x_3216_; 
v_a_3213_ = lean_ctor_get(v___x_3212_, 0);
lean_inc(v_a_3213_);
lean_dec_ref_known(v___x_3212_, 1);
v_fvarId_3214_ = lean_ctor_get(v_a_3206_, 0);
v_fvarId_3215_ = lean_ctor_get(v_a_3213_, 0);
lean_inc(v_fvarId_3215_);
lean_inc(v_fvarId_3214_);
lean_inc(v_origAllocId_3163_);
v___x_3216_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkSlowPath(v_origAllocId_3163_, v_snd_3173_, v_fvarId_3214_, v_fvarId_3215_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
if (lean_obj_tag(v___x_3216_) == 0)
{
lean_object* v_a_3217_; lean_object* v___x_3218_; 
v_a_3217_ = lean_ctor_get(v___x_3216_, 0);
lean_inc(v_a_3217_);
lean_dec_ref_known(v___x_3216_, 1);
lean_inc(v_fvarId_3215_);
lean_inc(v_fvarId_3214_);
v___x_3218_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_mkFastPath(v_origAllocId_3163_, v_snd_3173_, v_fvarId_3214_, v_fvarId_3215_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
lean_dec(v_snd_3173_);
if (lean_obj_tag(v___x_3218_) == 0)
{
lean_object* v_a_3219_; lean_object* v___x_3220_; 
v_a_3219_ = lean_ctor_get(v___x_3218_, 0);
lean_inc(v_a_3219_);
lean_dec_ref_known(v___x_3218_, 1);
lean_inc(v_fvarId_3215_);
v___x_3220_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_mkIf___redArg(v_fvarId_3215_, v___x_3181_, v_currentRetType_3159_, v_a_3217_, v_a_3219_);
if (lean_obj_tag(v___x_3220_) == 0)
{
lean_object* v_a_3221_; lean_object* v___x_3223_; 
v_a_3221_ = lean_ctor_get(v___x_3220_, 0);
lean_inc(v_a_3221_);
lean_dec_ref_known(v___x_3220_, 1);
if (v_isShared_3176_ == 0)
{
lean_ctor_set(v___x_3175_, 1, v_a_3221_);
lean_ctor_set(v___x_3175_, 0, v_a_3213_);
v___x_3223_ = v___x_3175_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3243_; 
v_reuseFailAlloc_3243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3243_, 0, v_a_3213_);
lean_ctor_set(v_reuseFailAlloc_3243_, 1, v_a_3221_);
v___x_3223_ = v_reuseFailAlloc_3243_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
lean_object* v___x_3224_; 
v___x_3224_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_3180_, v_decl_3161_, v_a_3166_);
lean_dec_ref(v_decl_3161_);
if (lean_obj_tag(v___x_3224_) == 0)
{
lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3233_; 
v_isSharedCheck_3233_ = !lean_is_exclusive(v___x_3224_);
if (v_isSharedCheck_3233_ == 0)
{
lean_object* v_unused_3234_; 
v_unused_3234_ = lean_ctor_get(v___x_3224_, 0);
lean_dec(v_unused_3234_);
v___x_3226_ = v___x_3224_;
v_isShared_3227_ = v_isSharedCheck_3233_;
goto v_resetjp_3225_;
}
else
{
lean_dec(v___x_3224_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3233_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3231_; 
v___x_3228_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3228_, 0, v_a_3206_);
lean_ctor_set(v___x_3228_, 1, v___x_3223_);
v___x_3229_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_3172_, v___x_3228_);
lean_dec(v_fst_3172_);
if (v_isShared_3227_ == 0)
{
lean_ctor_set(v___x_3226_, 0, v___x_3229_);
v___x_3231_ = v___x_3226_;
goto v_reusejp_3230_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v___x_3229_);
v___x_3231_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3230_;
}
v_reusejp_3230_:
{
return v___x_3231_;
}
}
}
else
{
lean_object* v_a_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3242_; 
lean_dec_ref(v___x_3223_);
lean_dec(v_a_3206_);
lean_dec(v_fst_3172_);
v_a_3235_ = lean_ctor_get(v___x_3224_, 0);
v_isSharedCheck_3242_ = !lean_is_exclusive(v___x_3224_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3237_ = v___x_3224_;
v_isShared_3238_ = v_isSharedCheck_3242_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_a_3235_);
lean_dec(v___x_3224_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3242_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v___x_3240_; 
if (v_isShared_3238_ == 0)
{
v___x_3240_ = v___x_3237_;
goto v_reusejp_3239_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v_a_3235_);
v___x_3240_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3239_;
}
v_reusejp_3239_:
{
return v___x_3240_;
}
}
}
}
}
else
{
lean_dec(v_a_3213_);
lean_dec(v_a_3206_);
lean_del_object(v___x_3175_);
lean_dec(v_fst_3172_);
lean_dec_ref(v_decl_3161_);
return v___x_3220_;
}
}
else
{
lean_dec(v_a_3217_);
lean_dec(v_a_3213_);
lean_dec(v_a_3206_);
lean_del_object(v___x_3175_);
lean_dec(v_fst_3172_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
return v___x_3218_;
}
}
else
{
lean_dec(v_a_3213_);
lean_dec(v_a_3206_);
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
return v___x_3216_;
}
}
else
{
lean_object* v_a_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3251_; 
lean_dec(v_a_3206_);
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
v_a_3244_ = lean_ctor_get(v___x_3212_, 0);
v_isSharedCheck_3251_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3251_ == 0)
{
v___x_3246_ = v___x_3212_;
v_isShared_3247_ = v_isSharedCheck_3251_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_a_3244_);
lean_dec(v___x_3212_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3251_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v___x_3249_; 
if (v_isShared_3247_ == 0)
{
v___x_3249_ = v___x_3246_;
goto v_reusejp_3248_;
}
else
{
lean_object* v_reuseFailAlloc_3250_; 
v_reuseFailAlloc_3250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3250_, 0, v_a_3244_);
v___x_3249_ = v_reuseFailAlloc_3250_;
goto v_reusejp_3248_;
}
v_reusejp_3248_:
{
return v___x_3249_;
}
}
}
}
}
else
{
lean_object* v_a_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3260_; 
lean_dec(v_a_3206_);
lean_del_object(v___x_3194_);
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
v_a_3253_ = lean_ctor_get(v___x_3208_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___x_3208_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3255_ = v___x_3208_;
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_a_3253_);
lean_dec(v___x_3208_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3260_;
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
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_a_3253_);
v___x_3258_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
return v___x_3258_;
}
}
}
}
else
{
lean_object* v_a_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3268_; 
lean_del_object(v___x_3194_);
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
v_a_3261_ = lean_ctor_get(v___x_3205_, 0);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3205_);
if (v_isSharedCheck_3268_ == 0)
{
v___x_3263_ = v___x_3205_;
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_a_3261_);
lean_dec(v___x_3205_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3268_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3266_; 
if (v_isShared_3264_ == 0)
{
v___x_3266_ = v___x_3263_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v_a_3261_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
}
}
else
{
lean_object* v_a_3269_; lean_object* v___x_3271_; uint8_t v_isShared_3272_; uint8_t v_isSharedCheck_3276_; 
lean_dec_ref_known(v___x_3197_, 3);
lean_del_object(v___x_3194_);
lean_dec(v_a_3192_);
lean_dec(v_a_3184_);
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
v_a_3269_ = lean_ctor_get(v___x_3199_, 0);
v_isSharedCheck_3276_ = !lean_is_exclusive(v___x_3199_);
if (v_isSharedCheck_3276_ == 0)
{
v___x_3271_ = v___x_3199_;
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
else
{
lean_inc(v_a_3269_);
lean_dec(v___x_3199_);
v___x_3271_ = lean_box(0);
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
v_resetjp_3270_:
{
lean_object* v___x_3274_; 
if (v_isShared_3272_ == 0)
{
v___x_3274_ = v___x_3271_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v_a_3269_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
}
}
else
{
lean_dec(v_a_3184_);
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
return v___x_3191_;
}
}
else
{
lean_dec(v_a_3184_);
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
return v___x_3188_;
}
}
else
{
lean_object* v_a_3278_; lean_object* v___x_3280_; uint8_t v_isShared_3281_; uint8_t v_isSharedCheck_3285_; 
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec_ref(v_k_3164_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
v_a_3278_ = lean_ctor_get(v___x_3183_, 0);
v_isSharedCheck_3285_ = !lean_is_exclusive(v___x_3183_);
if (v_isSharedCheck_3285_ == 0)
{
v___x_3280_ = v___x_3183_;
v_isShared_3281_ = v_isSharedCheck_3285_;
goto v_resetjp_3279_;
}
else
{
lean_inc(v_a_3278_);
lean_dec(v___x_3183_);
v___x_3280_ = lean_box(0);
v_isShared_3281_ = v_isSharedCheck_3285_;
goto v_resetjp_3279_;
}
v_resetjp_3279_:
{
lean_object* v___x_3283_; 
if (v_isShared_3281_ == 0)
{
v___x_3283_ = v___x_3280_;
goto v_reusejp_3282_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v_a_3278_);
v___x_3283_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3282_;
}
v_reusejp_3282_:
{
return v___x_3283_;
}
}
}
}
else
{
lean_object* v_a_3286_; lean_object* v___x_3288_; uint8_t v_isShared_3289_; uint8_t v_isSharedCheck_3293_; 
lean_del_object(v___x_3175_);
lean_dec(v_snd_3173_);
lean_dec(v_fst_3172_);
lean_dec_ref(v_k_3164_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
v_a_3286_ = lean_ctor_get(v___x_3178_, 0);
v_isSharedCheck_3293_ = !lean_is_exclusive(v___x_3178_);
if (v_isSharedCheck_3293_ == 0)
{
v___x_3288_ = v___x_3178_;
v_isShared_3289_ = v_isSharedCheck_3293_;
goto v_resetjp_3287_;
}
else
{
lean_inc(v_a_3286_);
lean_dec(v___x_3178_);
v___x_3288_ = lean_box(0);
v_isShared_3289_ = v_isSharedCheck_3293_;
goto v_resetjp_3287_;
}
v_resetjp_3287_:
{
lean_object* v___x_3291_; 
if (v_isShared_3289_ == 0)
{
v___x_3291_ = v___x_3288_;
goto v_reusejp_3290_;
}
else
{
lean_object* v_reuseFailAlloc_3292_; 
v_reuseFailAlloc_3292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3292_, 0, v_a_3286_);
v___x_3291_ = v_reuseFailAlloc_3292_;
goto v_reusejp_3290_;
}
v_reusejp_3290_:
{
return v___x_3291_;
}
}
}
}
}
else
{
lean_object* v_a_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3302_; 
lean_dec_ref(v_k_3164_);
lean_dec(v_origAllocId_3163_);
lean_dec_ref(v_decl_3161_);
lean_dec_ref(v_currentRetType_3159_);
v_a_3295_ = lean_ctor_get(v___x_3170_, 0);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___x_3170_);
if (v_isSharedCheck_3302_ == 0)
{
v___x_3297_ = v___x_3170_;
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_a_3295_);
lean_dec(v___x_3170_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3300_; 
if (v_isShared_3298_ == 0)
{
v___x_3300_ = v___x_3297_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v_a_3295_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed(lean_object* v_resultType_3303_, lean_object* v_x_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(v_resultType_3303_, v_x_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_);
lean_dec(v___y_3308_);
lean_dec_ref(v___y_3307_);
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(lean_object* v_resultType_3311_, lean_object* v_i_3312_, lean_object* v_as_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_){
_start:
{
lean_object* v___x_3319_; uint8_t v___x_3320_; 
v___x_3319_ = lean_array_get_size(v_as_3313_);
v___x_3320_ = lean_nat_dec_lt(v_i_3312_, v___x_3319_);
if (v___x_3320_ == 0)
{
lean_object* v___x_3321_; 
lean_dec(v_i_3312_);
lean_dec_ref(v_resultType_3311_);
v___x_3321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3321_, 0, v_as_3313_);
return v___x_3321_;
}
else
{
lean_object* v___f_3322_; lean_object* v_a_3323_; lean_object* v___x_3324_; 
lean_inc_ref(v_resultType_3311_);
v___f_3322_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3322_, 0, v_resultType_3311_);
v_a_3323_ = lean_array_fget_borrowed(v_as_3313_, v_i_3312_);
lean_inc(v_a_3323_);
v___x_3324_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_processResetCont_spec__0___redArg(v_a_3323_, v___f_3322_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_);
if (lean_obj_tag(v___x_3324_) == 0)
{
lean_object* v_a_3325_; size_t v___x_3326_; size_t v___x_3327_; uint8_t v___x_3328_; 
v_a_3325_ = lean_ctor_get(v___x_3324_, 0);
lean_inc(v_a_3325_);
lean_dec_ref_known(v___x_3324_, 1);
v___x_3326_ = lean_ptr_addr(v_a_3323_);
v___x_3327_ = lean_ptr_addr(v_a_3325_);
v___x_3328_ = lean_usize_dec_eq(v___x_3326_, v___x_3327_);
if (v___x_3328_ == 0)
{
lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; 
v___x_3329_ = lean_unsigned_to_nat(1u);
v___x_3330_ = lean_nat_add(v_i_3312_, v___x_3329_);
v___x_3331_ = lean_array_fset(v_as_3313_, v_i_3312_, v_a_3325_);
lean_dec(v_i_3312_);
v_i_3312_ = v___x_3330_;
v_as_3313_ = v___x_3331_;
goto _start;
}
else
{
lean_object* v___x_3333_; lean_object* v___x_3334_; 
lean_dec(v_a_3325_);
v___x_3333_ = lean_unsigned_to_nat(1u);
v___x_3334_ = lean_nat_add(v_i_3312_, v___x_3333_);
lean_dec(v_i_3312_);
v_i_3312_ = v___x_3334_;
goto _start;
}
}
else
{
lean_object* v_a_3336_; lean_object* v___x_3338_; uint8_t v_isShared_3339_; uint8_t v_isSharedCheck_3343_; 
lean_dec_ref(v_as_3313_);
lean_dec(v_i_3312_);
lean_dec_ref(v_resultType_3311_);
v_a_3336_ = lean_ctor_get(v___x_3324_, 0);
v_isSharedCheck_3343_ = !lean_is_exclusive(v___x_3324_);
if (v_isSharedCheck_3343_ == 0)
{
v___x_3338_ = v___x_3324_;
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
else
{
lean_inc(v_a_3336_);
lean_dec(v___x_3324_);
v___x_3338_ = lean_box(0);
v_isShared_3339_ = v_isSharedCheck_3343_;
goto v_resetjp_3337_;
}
v_resetjp_3337_:
{
lean_object* v___x_3341_; 
if (v_isShared_3339_ == 0)
{
v___x_3341_ = v___x_3338_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v_a_3336_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
return v___x_3341_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(lean_object* v_code_3344_, lean_object* v_ds_3345_, lean_object* v_currentRetType_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_){
_start:
{
lean_object* v_code_3353_; lean_object* v_ds_3354_; lean_object* v_k_3355_; lean_object* v___y_3356_; lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; 
switch(lean_obj_tag(v_code_3344_))
{
case 0:
{
lean_object* v_decl_3364_; lean_object* v_value_3365_; 
v_decl_3364_ = lean_ctor_get(v_code_3344_, 0);
v_value_3365_ = lean_ctor_get(v_decl_3364_, 3);
if (lean_obj_tag(v_value_3365_) == 11)
{
lean_object* v_k_3366_; lean_object* v_n_3367_; lean_object* v_var_3368_; lean_object* v___x_3369_; 
lean_inc_ref(v_decl_3364_);
v_k_3366_ = lean_ctor_get(v_code_3344_, 1);
lean_inc_ref(v_k_3366_);
lean_dec_ref_known(v_code_3344_, 2);
v_n_3367_ = lean_ctor_get(v_value_3365_, 0);
lean_inc(v_n_3367_);
v_var_3368_ = lean_ctor_get(v_value_3365_, 1);
lean_inc(v_var_3368_);
v___x_3369_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(v_currentRetType_3346_, v_ds_3345_, v_decl_3364_, v_n_3367_, v_var_3368_, v_k_3366_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_);
return v___x_3369_;
}
else
{
lean_object* v_k_3370_; 
v_k_3370_ = lean_ctor_get(v_code_3344_, 1);
lean_inc_ref(v_k_3370_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3370_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
}
case 2:
{
lean_object* v_decl_3371_; lean_object* v_k_3372_; lean_object* v_params_3373_; lean_object* v_type_3374_; lean_object* v_value_3375_; uint8_t v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; 
v_decl_3371_ = lean_ctor_get(v_code_3344_, 0);
lean_inc_ref(v_decl_3371_);
v_k_3372_ = lean_ctor_get(v_code_3344_, 1);
lean_inc_ref(v_k_3372_);
lean_dec_ref_known(v_code_3344_, 2);
v_params_3373_ = lean_ctor_get(v_decl_3371_, 2);
lean_inc_ref(v_params_3373_);
v_type_3374_ = lean_ctor_get(v_decl_3371_, 3);
lean_inc_ref_n(v_type_3374_, 2);
v_value_3375_ = lean_ctor_get(v_decl_3371_, 4);
v___x_3376_ = 1;
v___x_3377_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
lean_inc_ref(v_value_3375_);
v___x_3378_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_value_3375_, v___x_3377_, v_type_3374_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_);
if (lean_obj_tag(v___x_3378_) == 0)
{
lean_object* v_a_3379_; lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3398_; 
v_a_3379_ = lean_ctor_get(v___x_3378_, 0);
v_isSharedCheck_3398_ = !lean_is_exclusive(v___x_3378_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3381_ = v___x_3378_;
v_isShared_3382_ = v_isSharedCheck_3398_;
goto v_resetjp_3380_;
}
else
{
lean_inc(v_a_3379_);
lean_dec(v___x_3378_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3398_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v___x_3383_; 
v___x_3383_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_3376_, v_decl_3371_, v_type_3374_, v_params_3373_, v_a_3379_, v_a_3348_);
if (lean_obj_tag(v___x_3383_) == 0)
{
lean_object* v_a_3384_; lean_object* v___x_3386_; 
v_a_3384_ = lean_ctor_get(v___x_3383_, 0);
lean_inc(v_a_3384_);
lean_dec_ref_known(v___x_3383_, 1);
if (v_isShared_3382_ == 0)
{
lean_ctor_set_tag(v___x_3381_, 2);
lean_ctor_set(v___x_3381_, 0, v_a_3384_);
v___x_3386_ = v___x_3381_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3389_; 
v_reuseFailAlloc_3389_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3389_, 0, v_a_3384_);
v___x_3386_ = v_reuseFailAlloc_3389_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
lean_object* v___x_3387_; 
v___x_3387_ = lean_array_push(v_ds_3345_, v___x_3386_);
v_code_3344_ = v_k_3372_;
v_ds_3345_ = v___x_3387_;
goto _start;
}
}
else
{
lean_object* v_a_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3397_; 
lean_del_object(v___x_3381_);
lean_dec_ref(v_k_3372_);
lean_dec_ref(v_currentRetType_3346_);
lean_dec_ref(v_ds_3345_);
v_a_3390_ = lean_ctor_get(v___x_3383_, 0);
v_isSharedCheck_3397_ = !lean_is_exclusive(v___x_3383_);
if (v_isSharedCheck_3397_ == 0)
{
v___x_3392_ = v___x_3383_;
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_a_3390_);
lean_dec(v___x_3383_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3397_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3395_; 
if (v_isShared_3393_ == 0)
{
v___x_3395_ = v___x_3392_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_a_3390_);
v___x_3395_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
return v___x_3395_;
}
}
}
}
}
else
{
lean_dec_ref(v_type_3374_);
lean_dec_ref(v_params_3373_);
lean_dec_ref(v_k_3372_);
lean_dec_ref(v_decl_3371_);
lean_dec_ref(v_currentRetType_3346_);
lean_dec_ref(v_ds_3345_);
return v___x_3378_;
}
}
case 4:
{
lean_object* v_cases_3399_; lean_object* v_typeName_3400_; lean_object* v_resultType_3401_; lean_object* v_discr_3402_; lean_object* v_alts_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3442_; 
lean_dec_ref(v_currentRetType_3346_);
v_cases_3399_ = lean_ctor_get(v_code_3344_, 0);
lean_inc_ref(v_cases_3399_);
v_typeName_3400_ = lean_ctor_get(v_cases_3399_, 0);
v_resultType_3401_ = lean_ctor_get(v_cases_3399_, 1);
v_discr_3402_ = lean_ctor_get(v_cases_3399_, 2);
v_alts_3403_ = lean_ctor_get(v_cases_3399_, 3);
v_isSharedCheck_3442_ = !lean_is_exclusive(v_cases_3399_);
if (v_isSharedCheck_3442_ == 0)
{
v___x_3405_ = v_cases_3399_;
v_isShared_3406_ = v_isSharedCheck_3442_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_alts_3403_);
lean_inc(v_discr_3402_);
lean_inc(v_resultType_3401_);
lean_inc(v_typeName_3400_);
lean_dec(v_cases_3399_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3442_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3407_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_3403_);
lean_inc_ref(v_resultType_3401_);
v___x_3408_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(v_resultType_3401_, v___x_3407_, v_alts_3403_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_);
if (lean_obj_tag(v___x_3408_) == 0)
{
lean_object* v_a_3409_; lean_object* v___x_3411_; uint8_t v_isShared_3412_; uint8_t v_isSharedCheck_3433_; 
v_a_3409_ = lean_ctor_get(v___x_3408_, 0);
v_isSharedCheck_3433_ = !lean_is_exclusive(v___x_3408_);
if (v_isSharedCheck_3433_ == 0)
{
v___x_3411_ = v___x_3408_;
v_isShared_3412_ = v_isSharedCheck_3433_;
goto v_resetjp_3410_;
}
else
{
lean_inc(v_a_3409_);
lean_dec(v___x_3408_);
v___x_3411_ = lean_box(0);
v_isShared_3412_ = v_isSharedCheck_3433_;
goto v_resetjp_3410_;
}
v_resetjp_3410_:
{
lean_object* v___y_3414_; size_t v___x_3419_; size_t v___x_3420_; uint8_t v___x_3421_; 
v___x_3419_ = lean_ptr_addr(v_alts_3403_);
lean_dec_ref(v_alts_3403_);
v___x_3420_ = lean_ptr_addr(v_a_3409_);
v___x_3421_ = lean_usize_dec_eq(v___x_3419_, v___x_3420_);
if (v___x_3421_ == 0)
{
lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3431_; 
v_isSharedCheck_3431_ = !lean_is_exclusive(v_code_3344_);
if (v_isSharedCheck_3431_ == 0)
{
lean_object* v_unused_3432_; 
v_unused_3432_ = lean_ctor_get(v_code_3344_, 0);
lean_dec(v_unused_3432_);
v___x_3423_ = v_code_3344_;
v_isShared_3424_ = v_isSharedCheck_3431_;
goto v_resetjp_3422_;
}
else
{
lean_dec(v_code_3344_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3431_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3426_; 
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 3, v_a_3409_);
v___x_3426_ = v___x_3405_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3430_; 
v_reuseFailAlloc_3430_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3430_, 0, v_typeName_3400_);
lean_ctor_set(v_reuseFailAlloc_3430_, 1, v_resultType_3401_);
lean_ctor_set(v_reuseFailAlloc_3430_, 2, v_discr_3402_);
lean_ctor_set(v_reuseFailAlloc_3430_, 3, v_a_3409_);
v___x_3426_ = v_reuseFailAlloc_3430_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
lean_object* v___x_3428_; 
if (v_isShared_3424_ == 0)
{
lean_ctor_set(v___x_3423_, 0, v___x_3426_);
v___x_3428_ = v___x_3423_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v___x_3426_);
v___x_3428_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
v___y_3414_ = v___x_3428_;
goto v___jp_3413_;
}
}
}
}
else
{
lean_dec(v_a_3409_);
lean_del_object(v___x_3405_);
lean_dec(v_discr_3402_);
lean_dec_ref(v_resultType_3401_);
lean_dec(v_typeName_3400_);
v___y_3414_ = v_code_3344_;
goto v___jp_3413_;
}
v___jp_3413_:
{
lean_object* v___x_3415_; lean_object* v___x_3417_; 
v___x_3415_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_ds_3345_, v___y_3414_);
lean_dec_ref(v_ds_3345_);
if (v_isShared_3412_ == 0)
{
lean_ctor_set(v___x_3411_, 0, v___x_3415_);
v___x_3417_ = v___x_3411_;
goto v_reusejp_3416_;
}
else
{
lean_object* v_reuseFailAlloc_3418_; 
v_reuseFailAlloc_3418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3418_, 0, v___x_3415_);
v___x_3417_ = v_reuseFailAlloc_3418_;
goto v_reusejp_3416_;
}
v_reusejp_3416_:
{
return v___x_3417_;
}
}
}
}
else
{
lean_object* v_a_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3441_; 
lean_del_object(v___x_3405_);
lean_dec_ref(v_alts_3403_);
lean_dec(v_discr_3402_);
lean_dec_ref(v_resultType_3401_);
lean_dec(v_typeName_3400_);
lean_dec_ref_known(v_code_3344_, 1);
lean_dec_ref(v_ds_3345_);
v_a_3434_ = lean_ctor_get(v___x_3408_, 0);
v_isSharedCheck_3441_ = !lean_is_exclusive(v___x_3408_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3436_ = v___x_3408_;
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_a_3434_);
lean_dec(v___x_3408_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3439_; 
if (v_isShared_3437_ == 0)
{
v___x_3439_ = v___x_3436_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3440_; 
v_reuseFailAlloc_3440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3440_, 0, v_a_3434_);
v___x_3439_ = v_reuseFailAlloc_3440_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
return v___x_3439_;
}
}
}
}
}
case 7:
{
lean_object* v_k_3443_; 
v_k_3443_ = lean_ctor_get(v_code_3344_, 3);
lean_inc_ref(v_k_3443_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3443_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
case 8:
{
lean_object* v_k_3444_; 
v_k_3444_ = lean_ctor_get(v_code_3344_, 3);
lean_inc_ref(v_k_3444_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3444_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
case 9:
{
lean_object* v_k_3445_; 
v_k_3445_ = lean_ctor_get(v_code_3344_, 5);
lean_inc_ref(v_k_3445_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3445_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
case 10:
{
lean_object* v_k_3446_; 
v_k_3446_ = lean_ctor_get(v_code_3344_, 2);
lean_inc_ref(v_k_3446_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3446_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
case 11:
{
lean_object* v_k_3447_; 
v_k_3447_ = lean_ctor_get(v_code_3344_, 2);
lean_inc_ref(v_k_3447_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3447_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
case 12:
{
lean_object* v_k_3448_; 
v_k_3448_ = lean_ctor_get(v_code_3344_, 3);
lean_inc_ref(v_k_3448_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3448_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
case 13:
{
lean_object* v_k_3449_; 
v_k_3449_ = lean_ctor_get(v_code_3344_, 1);
lean_inc_ref(v_k_3449_);
v_code_3353_ = v_code_3344_;
v_ds_3354_ = v_ds_3345_;
v_k_3355_ = v_k_3449_;
v___y_3356_ = v_a_3347_;
v___y_3357_ = v_a_3348_;
v___y_3358_ = v_a_3349_;
v___y_3359_ = v_a_3350_;
goto v___jp_3352_;
}
default: 
{
lean_object* v___x_3450_; lean_object* v___x_3451_; 
lean_dec_ref(v_currentRetType_3346_);
v___x_3450_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_ds_3345_, v_code_3344_);
lean_dec_ref(v_ds_3345_);
v___x_3451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3450_);
return v___x_3451_;
}
}
v___jp_3352_:
{
uint8_t v___x_3360_; lean_object* v_d_3361_; lean_object* v___x_3362_; 
v___x_3360_ = 1;
v_d_3361_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_3360_, v_code_3353_);
lean_dec_ref(v_code_3353_);
v___x_3362_ = lean_array_push(v_ds_3354_, v_d_3361_);
v_code_3344_ = v_k_3355_;
v_ds_3345_ = v___x_3362_;
v_a_3347_ = v___y_3356_;
v_a_3348_ = v___y_3357_;
v_a_3349_ = v___y_3358_;
v_a_3350_ = v___y_3359_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___lam__0(lean_object* v_resultType_3452_, lean_object* v_x_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_){
_start:
{
lean_object* v___x_3459_; lean_object* v___x_3460_; 
v___x_3459_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_3460_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_x_3453_, v___x_3459_, v_resultType_3452_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1___boxed(lean_object* v_resultType_3461_, lean_object* v_i_3462_, lean_object* v_as_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_){
_start:
{
lean_object* v_res_3469_; 
v_res_3469_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_spec__1(v_resultType_3461_, v_i_3462_, v_as_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_);
lean_dec(v___y_3467_);
lean_dec_ref(v___y_3466_);
lean_dec(v___y_3465_);
lean_dec_ref(v___y_3464_);
return v_res_3469_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse___boxed(lean_object* v_code_3470_, lean_object* v_ds_3471_, lean_object* v_currentRetType_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_, lean_object* v_a_3477_){
_start:
{
lean_object* v_res_3478_; 
v_res_3478_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_code_3470_, v_ds_3471_, v_currentRetType_3472_, v_a_3473_, v_a_3474_, v_a_3475_, v_a_3476_);
lean_dec(v_a_3476_);
lean_dec_ref(v_a_3475_);
lean_dec(v_a_3474_);
lean_dec_ref(v_a_3473_);
return v_res_3478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand___boxed(lean_object* v_currentRetType_3479_, lean_object* v_ds_3480_, lean_object* v_decl_3481_, lean_object* v_nFields_3482_, lean_object* v_origAllocId_3483_, lean_object* v_k_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_){
_start:
{
lean_object* v_res_3490_; 
v_res_3490_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse_expand(v_currentRetType_3479_, v_ds_3480_, v_decl_3481_, v_nFields_3482_, v_origAllocId_3483_, v_k_3484_, v_a_3485_, v_a_3486_, v_a_3487_, v_a_3488_);
lean_dec(v_a_3488_);
lean_dec_ref(v_a_3487_);
lean_dec(v_a_3486_);
lean_dec_ref(v_a_3485_);
return v_res_3490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(lean_object* v_f_3491_, lean_object* v_v_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_){
_start:
{
if (lean_obj_tag(v_v_3492_) == 0)
{
lean_object* v_code_3498_; lean_object* v___x_3500_; uint8_t v_isShared_3501_; uint8_t v_isSharedCheck_3522_; 
v_code_3498_ = lean_ctor_get(v_v_3492_, 0);
v_isSharedCheck_3522_ = !lean_is_exclusive(v_v_3492_);
if (v_isSharedCheck_3522_ == 0)
{
v___x_3500_ = v_v_3492_;
v_isShared_3501_ = v_isSharedCheck_3522_;
goto v_resetjp_3499_;
}
else
{
lean_inc(v_code_3498_);
lean_dec(v_v_3492_);
v___x_3500_ = lean_box(0);
v_isShared_3501_ = v_isSharedCheck_3522_;
goto v_resetjp_3499_;
}
v_resetjp_3499_:
{
lean_object* v___x_3502_; 
lean_inc(v___y_3496_);
lean_inc_ref(v___y_3495_);
lean_inc(v___y_3494_);
lean_inc_ref(v___y_3493_);
v___x_3502_ = lean_apply_6(v_f_3491_, v_code_3498_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_, lean_box(0));
if (lean_obj_tag(v___x_3502_) == 0)
{
lean_object* v_a_3503_; lean_object* v___x_3505_; uint8_t v_isShared_3506_; uint8_t v_isSharedCheck_3513_; 
v_a_3503_ = lean_ctor_get(v___x_3502_, 0);
v_isSharedCheck_3513_ = !lean_is_exclusive(v___x_3502_);
if (v_isSharedCheck_3513_ == 0)
{
v___x_3505_ = v___x_3502_;
v_isShared_3506_ = v_isSharedCheck_3513_;
goto v_resetjp_3504_;
}
else
{
lean_inc(v_a_3503_);
lean_dec(v___x_3502_);
v___x_3505_ = lean_box(0);
v_isShared_3506_ = v_isSharedCheck_3513_;
goto v_resetjp_3504_;
}
v_resetjp_3504_:
{
lean_object* v___x_3508_; 
if (v_isShared_3501_ == 0)
{
lean_ctor_set(v___x_3500_, 0, v_a_3503_);
v___x_3508_ = v___x_3500_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v_a_3503_);
v___x_3508_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
lean_object* v___x_3510_; 
if (v_isShared_3506_ == 0)
{
lean_ctor_set(v___x_3505_, 0, v___x_3508_);
v___x_3510_ = v___x_3505_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3511_; 
v_reuseFailAlloc_3511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3511_, 0, v___x_3508_);
v___x_3510_ = v_reuseFailAlloc_3511_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
return v___x_3510_;
}
}
}
}
else
{
lean_object* v_a_3514_; lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3521_; 
lean_del_object(v___x_3500_);
v_a_3514_ = lean_ctor_get(v___x_3502_, 0);
v_isSharedCheck_3521_ = !lean_is_exclusive(v___x_3502_);
if (v_isSharedCheck_3521_ == 0)
{
v___x_3516_ = v___x_3502_;
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
else
{
lean_inc(v_a_3514_);
lean_dec(v___x_3502_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
lean_object* v___x_3519_; 
if (v_isShared_3517_ == 0)
{
v___x_3519_ = v___x_3516_;
goto v_reusejp_3518_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v_a_3514_);
v___x_3519_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3518_;
}
v_reusejp_3518_:
{
return v___x_3519_;
}
}
}
}
}
else
{
lean_object* v___x_3523_; 
lean_dec_ref(v_f_3491_);
v___x_3523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3523_, 0, v_v_3492_);
return v___x_3523_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg___boxed(lean_object* v_f_3524_, lean_object* v_v_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_){
_start:
{
lean_object* v_res_3531_; 
v_res_3531_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v_f_3524_, v_v_3525_, v___y_3526_, v___y_3527_, v___y_3528_, v___y_3529_);
lean_dec(v___y_3529_);
lean_dec_ref(v___y_3528_);
lean_dec(v___y_3527_);
lean_dec_ref(v___y_3526_);
return v_res_3531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(uint8_t v_pu_3532_, lean_object* v_f_3533_, lean_object* v_v_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_){
_start:
{
lean_object* v___x_3540_; 
v___x_3540_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v_f_3533_, v_v_3534_, v___y_3535_, v___y_3536_, v___y_3537_, v___y_3538_);
return v___x_3540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___boxed(lean_object* v_pu_3541_, lean_object* v_f_3542_, lean_object* v_v_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_){
_start:
{
uint8_t v_pu_boxed_3549_; lean_object* v_res_3550_; 
v_pu_boxed_3549_ = lean_unbox(v_pu_3541_);
v_res_3550_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0(v_pu_boxed_3549_, v_f_3542_, v_v_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_);
lean_dec(v___y_3547_);
lean_dec_ref(v___y_3546_);
lean_dec(v___y_3545_);
lean_dec_ref(v___y_3544_);
return v_res_3550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(lean_object* v_decl_3551_, lean_object* v_x_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_){
_start:
{
lean_object* v_toSignature_3558_; lean_object* v_type_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; 
v_toSignature_3558_ = lean_ctor_get(v_decl_3551_, 0);
lean_inc_ref(v_toSignature_3558_);
lean_dec_ref(v_decl_3551_);
v_type_3559_ = lean_ctor_get(v_toSignature_3558_, 2);
lean_inc_ref(v_type_3559_);
lean_dec_ref(v_toSignature_3558_);
v___x_3560_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_eraseProjIncFor___closed__0));
v___x_3561_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Code_expandResetReuse(v_x_3552_, v___x_3560_, v_type_3559_, v___y_3553_, v___y_3554_, v___y_3555_, v___y_3556_);
return v___x_3561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed(lean_object* v_decl_3562_, lean_object* v_x_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_){
_start:
{
lean_object* v_res_3569_; 
v_res_3569_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0(v_decl_3562_, v_x_3563_, v___y_3564_, v___y_3565_, v___y_3566_, v___y_3567_);
lean_dec(v___y_3567_);
lean_dec_ref(v___y_3566_);
lean_dec(v___y_3565_);
lean_dec_ref(v___y_3564_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(lean_object* v_decl_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_){
_start:
{
lean_object* v___f_3576_; lean_object* v___x_3577_; 
lean_inc_ref(v_decl_3570_);
v___f_3576_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3576_, 0, v_decl_3570_);
v___x_3577_ = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_3571_);
if (lean_obj_tag(v___x_3577_) == 0)
{
lean_object* v_a_3578_; lean_object* v___x_3580_; uint8_t v_isShared_3581_; uint8_t v_isSharedCheck_3614_; 
v_a_3578_ = lean_ctor_get(v___x_3577_, 0);
v_isSharedCheck_3614_ = !lean_is_exclusive(v___x_3577_);
if (v_isSharedCheck_3614_ == 0)
{
v___x_3580_ = v___x_3577_;
v_isShared_3581_ = v_isSharedCheck_3614_;
goto v_resetjp_3579_;
}
else
{
lean_inc(v_a_3578_);
lean_dec(v___x_3577_);
v___x_3580_ = lean_box(0);
v_isShared_3581_ = v_isSharedCheck_3614_;
goto v_resetjp_3579_;
}
v_resetjp_3579_:
{
uint8_t v_resetReuse_3582_; 
v_resetReuse_3582_ = lean_ctor_get_uint8(v_a_3578_, sizeof(void*)*4 + 2);
lean_dec(v_a_3578_);
if (v_resetReuse_3582_ == 0)
{
lean_object* v___x_3584_; 
lean_dec_ref(v___f_3576_);
if (v_isShared_3581_ == 0)
{
lean_ctor_set(v___x_3580_, 0, v_decl_3570_);
v___x_3584_ = v___x_3580_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v_decl_3570_);
v___x_3584_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
return v___x_3584_;
}
}
else
{
lean_object* v_toSignature_3586_; lean_object* v_value_3587_; uint8_t v_recursive_3588_; lean_object* v_inlineAttr_x3f_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3613_; 
lean_del_object(v___x_3580_);
v_toSignature_3586_ = lean_ctor_get(v_decl_3570_, 0);
v_value_3587_ = lean_ctor_get(v_decl_3570_, 1);
v_recursive_3588_ = lean_ctor_get_uint8(v_decl_3570_, sizeof(void*)*3);
v_inlineAttr_x3f_3589_ = lean_ctor_get(v_decl_3570_, 2);
v_isSharedCheck_3613_ = !lean_is_exclusive(v_decl_3570_);
if (v_isSharedCheck_3613_ == 0)
{
v___x_3591_ = v_decl_3570_;
v_isShared_3592_ = v_isSharedCheck_3613_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_inlineAttr_x3f_3589_);
lean_inc(v_value_3587_);
lean_inc(v_toSignature_3586_);
lean_dec(v_decl_3570_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3613_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3593_; 
v___x_3593_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse_spec__0___redArg(v___f_3576_, v_value_3587_, v_a_3571_, v_a_3572_, v_a_3573_, v_a_3574_);
if (lean_obj_tag(v___x_3593_) == 0)
{
lean_object* v_a_3594_; lean_object* v___x_3596_; uint8_t v_isShared_3597_; uint8_t v_isSharedCheck_3604_; 
v_a_3594_ = lean_ctor_get(v___x_3593_, 0);
v_isSharedCheck_3604_ = !lean_is_exclusive(v___x_3593_);
if (v_isSharedCheck_3604_ == 0)
{
v___x_3596_ = v___x_3593_;
v_isShared_3597_ = v_isSharedCheck_3604_;
goto v_resetjp_3595_;
}
else
{
lean_inc(v_a_3594_);
lean_dec(v___x_3593_);
v___x_3596_ = lean_box(0);
v_isShared_3597_ = v_isSharedCheck_3604_;
goto v_resetjp_3595_;
}
v_resetjp_3595_:
{
lean_object* v___x_3599_; 
if (v_isShared_3592_ == 0)
{
lean_ctor_set(v___x_3591_, 1, v_a_3594_);
v___x_3599_ = v___x_3591_;
goto v_reusejp_3598_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v_toSignature_3586_);
lean_ctor_set(v_reuseFailAlloc_3603_, 1, v_a_3594_);
lean_ctor_set(v_reuseFailAlloc_3603_, 2, v_inlineAttr_x3f_3589_);
lean_ctor_set_uint8(v_reuseFailAlloc_3603_, sizeof(void*)*3, v_recursive_3588_);
v___x_3599_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3598_;
}
v_reusejp_3598_:
{
lean_object* v___x_3601_; 
if (v_isShared_3597_ == 0)
{
lean_ctor_set(v___x_3596_, 0, v___x_3599_);
v___x_3601_ = v___x_3596_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v___x_3599_);
v___x_3601_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
return v___x_3601_;
}
}
}
}
else
{
lean_object* v_a_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3612_; 
lean_del_object(v___x_3591_);
lean_dec(v_inlineAttr_x3f_3589_);
lean_dec_ref(v_toSignature_3586_);
v_a_3605_ = lean_ctor_get(v___x_3593_, 0);
v_isSharedCheck_3612_ = !lean_is_exclusive(v___x_3593_);
if (v_isSharedCheck_3612_ == 0)
{
v___x_3607_ = v___x_3593_;
v_isShared_3608_ = v_isSharedCheck_3612_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_a_3605_);
lean_dec(v___x_3593_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3612_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
lean_object* v___x_3610_; 
if (v_isShared_3608_ == 0)
{
v___x_3610_ = v___x_3607_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3611_; 
v_reuseFailAlloc_3611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3611_, 0, v_a_3605_);
v___x_3610_ = v_reuseFailAlloc_3611_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
return v___x_3610_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3615_; lean_object* v___x_3617_; uint8_t v_isShared_3618_; uint8_t v_isSharedCheck_3622_; 
lean_dec_ref(v___f_3576_);
lean_dec_ref(v_decl_3570_);
v_a_3615_ = lean_ctor_get(v___x_3577_, 0);
v_isSharedCheck_3622_ = !lean_is_exclusive(v___x_3577_);
if (v_isSharedCheck_3622_ == 0)
{
v___x_3617_ = v___x_3577_;
v_isShared_3618_ = v_isSharedCheck_3622_;
goto v_resetjp_3616_;
}
else
{
lean_inc(v_a_3615_);
lean_dec(v___x_3577_);
v___x_3617_ = lean_box(0);
v_isShared_3618_ = v_isSharedCheck_3622_;
goto v_resetjp_3616_;
}
v_resetjp_3616_:
{
lean_object* v___x_3620_; 
if (v_isShared_3618_ == 0)
{
v___x_3620_ = v___x_3617_;
goto v_reusejp_3619_;
}
else
{
lean_object* v_reuseFailAlloc_3621_; 
v_reuseFailAlloc_3621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3621_, 0, v_a_3615_);
v___x_3620_ = v_reuseFailAlloc_3621_;
goto v_reusejp_3619_;
}
v_reusejp_3619_:
{
return v___x_3620_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse___boxed(lean_object* v_decl_3623_, lean_object* v_a_3624_, lean_object* v_a_3625_, lean_object* v_a_3626_, lean_object* v_a_3627_, lean_object* v_a_3628_){
_start:
{
lean_object* v_res_3629_; 
v_res_3629_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_Decl_expandResetReuse(v_decl_3623_, v_a_3624_, v_a_3625_, v_a_3626_, v_a_3627_);
lean_dec(v_a_3627_);
lean_dec_ref(v_a_3626_);
lean_dec(v_a_3625_);
lean_dec_ref(v_a_3624_);
return v_res_3629_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_expandResetReuse___closed__3(void){
_start:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; uint8_t v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; 
v___x_3634_ = lean_unsigned_to_nat(0u);
v___x_3635_ = ((lean_object*)(l_Lean_Compiler_LCNF_expandResetReuse___closed__2));
v___x_3636_ = 2;
v___x_3637_ = ((lean_object*)(l_Lean_Compiler_LCNF_expandResetReuse___closed__1));
v___x_3638_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_3637_, v___x_3636_, v___x_3635_, v___x_3634_);
return v___x_3638_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_expandResetReuse(void){
_start:
{
lean_object* v___x_3639_; 
v___x_3639_ = lean_obj_once(&l_Lean_Compiler_LCNF_expandResetReuse___closed__3, &l_Lean_Compiler_LCNF_expandResetReuse___closed__3_once, _init_l_Lean_Compiler_LCNF_expandResetReuse___closed__3);
return v___x_3639_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3695_ = lean_unsigned_to_nat(2743268278u);
v___x_3696_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_3697_ = l_Lean_Name_num___override(v___x_3696_, v___x_3695_);
return v___x_3697_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; 
v___x_3699_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_3700_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_3701_ = l_Lean_Name_str___override(v___x_3700_, v___x_3699_);
return v___x_3701_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___x_3703_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_3704_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_3705_ = l_Lean_Name_str___override(v___x_3704_, v___x_3703_);
return v___x_3705_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3706_ = lean_unsigned_to_nat(2u);
v___x_3707_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_3708_ = l_Lean_Name_num___override(v___x_3707_, v___x_3706_);
return v___x_3708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3710_; uint8_t v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; 
v___x_3710_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_));
v___x_3711_ = 1;
v___x_3712_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_);
v___x_3713_ = l_Lean_registerTraceClass(v___x_3710_, v___x_3711_, v___x_3712_);
return v___x_3713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2____boxed(lean_object* v_a_3714_){
_start:
{
lean_object* v_res_3715_; 
v_res_3715_ = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_();
return v_res_3715_;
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
res = l___private_Lean_Compiler_LCNF_ExpandResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExpandResetReuse_2743268278____hygCtx___hyg_2_();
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
