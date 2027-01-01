// Lean compiler output
// Module: Lean.Compiler.LCNF.FVarUtil
// Imports: public import Lean.Compiler.LCNF.CompilerM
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
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateFVarImp___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_pure(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Compiler.LCNF.Expr.mapFVarM"};
static const lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Compiler.LCNF.FVarUtil"};
static const lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Compiler.LCNF.Expr.forFVarM"};
static const lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__0_value),((lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__1_value)}};
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarExpr___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarLetValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarLetValue___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarParam___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__35(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__37(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__29(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__31(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__33(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__30(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__32(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__34(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__34___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__36(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__10(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarCode___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__11(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__12(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__15(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__21(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__21, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__7(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instTraverseFVarAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__7, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instTraverseFVarAlt___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__1(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_anyFVar___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__5_value;
static const lean_closure_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__0_value),((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__1_value)}};
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__7_value),((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__3_value),((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__4_value),((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__5_value)}};
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_anyFVar___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__8_value),((lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__6_value)}};
static const lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_anyFVar___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_anyFVar(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_allFVar(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__0(lean_object* v_fvarId_1_, lean_object* v_toPure_2_, lean_object* v_e_3_, lean_object* v_____do__lift_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = l_Lean_instBEqFVarId_beq(v_fvarId_1_, v_____do__lift_4_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; lean_object* v___x_7_; 
lean_dec_ref(v_e_3_);
v___x_6_ = l_Lean_Expr_fvar___override(v_____do__lift_4_);
v___x_7_ = lean_apply_2(v_toPure_2_, lean_box(0), v___x_6_);
return v___x_7_;
}
else
{
lean_object* v___x_8_; 
lean_dec(v_____do__lift_4_);
v___x_8_ = lean_apply_2(v_toPure_2_, lean_box(0), v_e_3_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__0___boxed(lean_object* v_fvarId_9_, lean_object* v_toPure_10_, lean_object* v_e_11_, lean_object* v_____do__lift_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__0(v_fvarId_9_, v_toPure_10_, v_e_11_, v_____do__lift_12_);
lean_dec(v_fvarId_9_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__1(lean_object* v_fn_14_, lean_object* v_____do__lift_15_, lean_object* v_toPure_16_, lean_object* v_arg_17_, lean_object* v_e_18_, lean_object* v_____do__lift_19_){
_start:
{
size_t v___x_20_; size_t v___x_21_; uint8_t v___x_22_; 
v___x_20_ = lean_ptr_addr(v_fn_14_);
v___x_21_ = lean_ptr_addr(v_____do__lift_15_);
v___x_22_ = lean_usize_dec_eq(v___x_20_, v___x_21_);
if (v___x_22_ == 0)
{
lean_object* v___x_23_; lean_object* v___x_24_; 
lean_dec_ref(v_e_18_);
v___x_23_ = l_Lean_Expr_app___override(v_____do__lift_15_, v_____do__lift_19_);
v___x_24_ = lean_apply_2(v_toPure_16_, lean_box(0), v___x_23_);
return v___x_24_;
}
else
{
size_t v___x_25_; size_t v___x_26_; uint8_t v___x_27_; 
v___x_25_ = lean_ptr_addr(v_arg_17_);
v___x_26_ = lean_ptr_addr(v_____do__lift_19_);
v___x_27_ = lean_usize_dec_eq(v___x_25_, v___x_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; lean_object* v___x_29_; 
lean_dec_ref(v_e_18_);
v___x_28_ = l_Lean_Expr_app___override(v_____do__lift_15_, v_____do__lift_19_);
v___x_29_ = lean_apply_2(v_toPure_16_, lean_box(0), v___x_28_);
return v___x_29_;
}
else
{
lean_object* v___x_30_; 
lean_dec_ref(v_____do__lift_19_);
lean_dec_ref(v_____do__lift_15_);
v___x_30_ = lean_apply_2(v_toPure_16_, lean_box(0), v_e_18_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__1___boxed(lean_object* v_fn_31_, lean_object* v_____do__lift_32_, lean_object* v_toPure_33_, lean_object* v_arg_34_, lean_object* v_e_35_, lean_object* v_____do__lift_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__1(v_fn_31_, v_____do__lift_32_, v_toPure_33_, v_arg_34_, v_e_35_, v_____do__lift_36_);
lean_dec_ref(v_arg_34_);
lean_dec_ref(v_fn_31_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__3(lean_object* v_binderType_38_, lean_object* v_____do__lift_39_, lean_object* v_binderName_40_, uint8_t v_binderInfo_41_, lean_object* v_toPure_42_, lean_object* v_body_43_, lean_object* v_e_44_, lean_object* v_____do__lift_45_){
_start:
{
size_t v___x_46_; size_t v___x_47_; uint8_t v___x_48_; 
v___x_46_ = lean_ptr_addr(v_binderType_38_);
v___x_47_ = lean_ptr_addr(v_____do__lift_39_);
v___x_48_ = lean_usize_dec_eq(v___x_46_, v___x_47_);
if (v___x_48_ == 0)
{
lean_object* v___x_49_; lean_object* v___x_50_; 
lean_dec_ref(v_e_44_);
v___x_49_ = l_Lean_Expr_lam___override(v_binderName_40_, v_____do__lift_39_, v_____do__lift_45_, v_binderInfo_41_);
v___x_50_ = lean_apply_2(v_toPure_42_, lean_box(0), v___x_49_);
return v___x_50_;
}
else
{
size_t v___x_51_; size_t v___x_52_; uint8_t v___x_53_; 
v___x_51_ = lean_ptr_addr(v_body_43_);
v___x_52_ = lean_ptr_addr(v_____do__lift_45_);
v___x_53_ = lean_usize_dec_eq(v___x_51_, v___x_52_);
if (v___x_53_ == 0)
{
lean_object* v___x_54_; lean_object* v___x_55_; 
lean_dec_ref(v_e_44_);
v___x_54_ = l_Lean_Expr_lam___override(v_binderName_40_, v_____do__lift_39_, v_____do__lift_45_, v_binderInfo_41_);
v___x_55_ = lean_apply_2(v_toPure_42_, lean_box(0), v___x_54_);
return v___x_55_;
}
else
{
uint8_t v___x_56_; 
v___x_56_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_41_, v_binderInfo_41_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; lean_object* v___x_58_; 
lean_dec_ref(v_e_44_);
v___x_57_ = l_Lean_Expr_lam___override(v_binderName_40_, v_____do__lift_39_, v_____do__lift_45_, v_binderInfo_41_);
v___x_58_ = lean_apply_2(v_toPure_42_, lean_box(0), v___x_57_);
return v___x_58_;
}
else
{
lean_object* v___x_59_; 
lean_dec_ref(v_____do__lift_45_);
lean_dec(v_binderName_40_);
lean_dec_ref(v_____do__lift_39_);
v___x_59_ = lean_apply_2(v_toPure_42_, lean_box(0), v_e_44_);
return v___x_59_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__3___boxed(lean_object* v_binderType_60_, lean_object* v_____do__lift_61_, lean_object* v_binderName_62_, lean_object* v_binderInfo_63_, lean_object* v_toPure_64_, lean_object* v_body_65_, lean_object* v_e_66_, lean_object* v_____do__lift_67_){
_start:
{
uint8_t v_binderInfo_648__boxed_68_; lean_object* v_res_69_; 
v_binderInfo_648__boxed_68_ = lean_unbox(v_binderInfo_63_);
v_res_69_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__3(v_binderType_60_, v_____do__lift_61_, v_binderName_62_, v_binderInfo_648__boxed_68_, v_toPure_64_, v_body_65_, v_e_66_, v_____do__lift_67_);
lean_dec_ref(v_body_65_);
lean_dec_ref(v_binderType_60_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__5(lean_object* v_binderType_70_, lean_object* v_____do__lift_71_, lean_object* v_binderName_72_, uint8_t v_binderInfo_73_, lean_object* v_toPure_74_, lean_object* v_body_75_, lean_object* v_e_76_, lean_object* v_____do__lift_77_){
_start:
{
size_t v___x_78_; size_t v___x_79_; uint8_t v___x_80_; 
v___x_78_ = lean_ptr_addr(v_binderType_70_);
v___x_79_ = lean_ptr_addr(v_____do__lift_71_);
v___x_80_ = lean_usize_dec_eq(v___x_78_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; lean_object* v___x_82_; 
lean_dec_ref(v_e_76_);
v___x_81_ = l_Lean_Expr_forallE___override(v_binderName_72_, v_____do__lift_71_, v_____do__lift_77_, v_binderInfo_73_);
v___x_82_ = lean_apply_2(v_toPure_74_, lean_box(0), v___x_81_);
return v___x_82_;
}
else
{
size_t v___x_83_; size_t v___x_84_; uint8_t v___x_85_; 
v___x_83_ = lean_ptr_addr(v_body_75_);
v___x_84_ = lean_ptr_addr(v_____do__lift_77_);
v___x_85_ = lean_usize_dec_eq(v___x_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; lean_object* v___x_87_; 
lean_dec_ref(v_e_76_);
v___x_86_ = l_Lean_Expr_forallE___override(v_binderName_72_, v_____do__lift_71_, v_____do__lift_77_, v_binderInfo_73_);
v___x_87_ = lean_apply_2(v_toPure_74_, lean_box(0), v___x_86_);
return v___x_87_;
}
else
{
uint8_t v___x_88_; 
v___x_88_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_73_, v_binderInfo_73_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; lean_object* v___x_90_; 
lean_dec_ref(v_e_76_);
v___x_89_ = l_Lean_Expr_forallE___override(v_binderName_72_, v_____do__lift_71_, v_____do__lift_77_, v_binderInfo_73_);
v___x_90_ = lean_apply_2(v_toPure_74_, lean_box(0), v___x_89_);
return v___x_90_;
}
else
{
lean_object* v___x_91_; 
lean_dec_ref(v_____do__lift_77_);
lean_dec(v_binderName_72_);
lean_dec_ref(v_____do__lift_71_);
v___x_91_ = lean_apply_2(v_toPure_74_, lean_box(0), v_e_76_);
return v___x_91_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__5___boxed(lean_object* v_binderType_92_, lean_object* v_____do__lift_93_, lean_object* v_binderName_94_, lean_object* v_binderInfo_95_, lean_object* v_toPure_96_, lean_object* v_body_97_, lean_object* v_e_98_, lean_object* v_____do__lift_99_){
_start:
{
uint8_t v_binderInfo_694__boxed_100_; lean_object* v_res_101_; 
v_binderInfo_694__boxed_100_ = lean_unbox(v_binderInfo_95_);
v_res_101_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__5(v_binderType_92_, v_____do__lift_93_, v_binderName_94_, v_binderInfo_694__boxed_100_, v_toPure_96_, v_body_97_, v_e_98_, v_____do__lift_99_);
lean_dec_ref(v_body_97_);
lean_dec_ref(v_binderType_92_);
return v_res_101_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3(void){
_start:
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_105_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__2));
v___x_106_ = lean_unsigned_to_nat(41u);
v___x_107_ = lean_unsigned_to_nat(30u);
v___x_108_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__1));
v___x_109_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__0));
v___x_110_ = l_mkPanicMessageWithDecl(v___x_109_, v___x_108_, v___x_107_, v___x_106_, v___x_105_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__4(lean_object* v_binderType_111_, lean_object* v_binderName_112_, uint8_t v_binderInfo_113_, lean_object* v_toPure_114_, lean_object* v_body_115_, lean_object* v_e_116_, lean_object* v_inst_117_, lean_object* v_f_118_, lean_object* v_toBind_119_, lean_object* v_____do__lift_120_){
_start:
{
lean_object* v___x_121_; lean_object* v___f_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_121_ = lean_box(v_binderInfo_113_);
lean_inc_ref(v_body_115_);
v___f_122_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_122_, 0, v_binderType_111_);
lean_closure_set(v___f_122_, 1, v_____do__lift_120_);
lean_closure_set(v___f_122_, 2, v_binderName_112_);
lean_closure_set(v___f_122_, 3, v___x_121_);
lean_closure_set(v___f_122_, 4, v_toPure_114_);
lean_closure_set(v___f_122_, 5, v_body_115_);
lean_closure_set(v___f_122_, 6, v_e_116_);
v___x_123_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_117_, v_f_118_, v_body_115_);
v___x_124_ = lean_apply_4(v_toBind_119_, lean_box(0), lean_box(0), v___x_123_, v___f_122_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__4___boxed(lean_object* v_binderType_125_, lean_object* v_binderName_126_, lean_object* v_binderInfo_127_, lean_object* v_toPure_128_, lean_object* v_body_129_, lean_object* v_e_130_, lean_object* v_inst_131_, lean_object* v_f_132_, lean_object* v_toBind_133_, lean_object* v_____do__lift_134_){
_start:
{
uint8_t v_binderInfo_773__boxed_135_; lean_object* v_res_136_; 
v_binderInfo_773__boxed_135_ = lean_unbox(v_binderInfo_127_);
v_res_136_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__4(v_binderType_125_, v_binderName_126_, v_binderInfo_773__boxed_135_, v_toPure_128_, v_body_129_, v_e_130_, v_inst_131_, v_f_132_, v_toBind_133_, v_____do__lift_134_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__6(lean_object* v_binderType_137_, lean_object* v_binderName_138_, uint8_t v_binderInfo_139_, lean_object* v_toPure_140_, lean_object* v_body_141_, lean_object* v_e_142_, lean_object* v_inst_143_, lean_object* v_f_144_, lean_object* v_toBind_145_, lean_object* v_____do__lift_146_){
_start:
{
lean_object* v___x_147_; lean_object* v___f_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_147_ = lean_box(v_binderInfo_139_);
lean_inc_ref(v_body_141_);
v___f_148_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__5___boxed), 8, 7);
lean_closure_set(v___f_148_, 0, v_binderType_137_);
lean_closure_set(v___f_148_, 1, v_____do__lift_146_);
lean_closure_set(v___f_148_, 2, v_binderName_138_);
lean_closure_set(v___f_148_, 3, v___x_147_);
lean_closure_set(v___f_148_, 4, v_toPure_140_);
lean_closure_set(v___f_148_, 5, v_body_141_);
lean_closure_set(v___f_148_, 6, v_e_142_);
v___x_149_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_143_, v_f_144_, v_body_141_);
v___x_150_ = lean_apply_4(v_toBind_145_, lean_box(0), lean_box(0), v___x_149_, v___f_148_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__6___boxed(lean_object* v_binderType_151_, lean_object* v_binderName_152_, lean_object* v_binderInfo_153_, lean_object* v_toPure_154_, lean_object* v_body_155_, lean_object* v_e_156_, lean_object* v_inst_157_, lean_object* v_f_158_, lean_object* v_toBind_159_, lean_object* v_____do__lift_160_){
_start:
{
uint8_t v_binderInfo_782__boxed_161_; lean_object* v_res_162_; 
v_binderInfo_782__boxed_161_ = lean_unbox(v_binderInfo_153_);
v_res_162_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__6(v_binderType_151_, v_binderName_152_, v_binderInfo_782__boxed_161_, v_toPure_154_, v_body_155_, v_e_156_, v_inst_157_, v_f_158_, v_toBind_159_, v_____do__lift_160_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(lean_object* v_inst_163_, lean_object* v_f_164_, lean_object* v_e_165_){
_start:
{
lean_object* v_toApplicative_166_; lean_object* v_toBind_167_; lean_object* v_toPure_168_; uint8_t v___x_169_; 
v_toApplicative_166_ = lean_ctor_get(v_inst_163_, 0);
v_toBind_167_ = lean_ctor_get(v_inst_163_, 1);
lean_inc(v_toBind_167_);
v_toPure_168_ = lean_ctor_get(v_toApplicative_166_, 1);
v___x_169_ = l_Lean_Expr_hasFVar(v_e_165_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
lean_inc(v_toPure_168_);
lean_dec(v_toBind_167_);
lean_dec(v_f_164_);
lean_dec_ref(v_inst_163_);
v___x_170_ = lean_apply_2(v_toPure_168_, lean_box(0), v_e_165_);
return v___x_170_;
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_inst_163_);
v___x_172_ = l_instInhabitedOfMonad___redArg(v_inst_163_, v___x_171_);
switch(lean_ptr_tag(v_e_165_))
{
case 1:
{
lean_object* v_fvarId_173_; lean_object* v___f_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
lean_inc(v_toPure_168_);
lean_dec(v___x_172_);
lean_dec_ref(v_inst_163_);
v_fvarId_173_ = lean_ctor_get(v_e_165_, 0);
lean_inc_n(v_fvarId_173_, 2);
v___f_174_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_174_, 0, v_fvarId_173_);
lean_closure_set(v___f_174_, 1, v_toPure_168_);
lean_closure_set(v___f_174_, 2, v_e_165_);
v___x_175_ = lean_apply_1(v_f_164_, v_fvarId_173_);
v___x_176_ = lean_apply_4(v_toBind_167_, lean_box(0), lean_box(0), v___x_175_, v___f_174_);
return v___x_176_;
}
case 2:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
lean_dec_ref_known(v_e_165_, 1);
lean_dec(v_toBind_167_);
lean_dec(v_f_164_);
lean_dec_ref(v_inst_163_);
v___x_177_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3, &l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3);
v___x_178_ = l_panic___redArg(v___x_172_, v___x_177_);
lean_dec(v___x_172_);
return v___x_178_;
}
case 5:
{
lean_object* v_fn_179_; lean_object* v_arg_180_; lean_object* v___f_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
lean_dec(v___x_172_);
v_fn_179_ = lean_ctor_get(v_e_165_, 0);
lean_inc_ref_n(v_fn_179_, 2);
v_arg_180_ = lean_ctor_get(v_e_165_, 1);
lean_inc_ref(v_arg_180_);
lean_inc(v_toBind_167_);
lean_inc(v_f_164_);
lean_inc_ref(v_inst_163_);
lean_inc(v_toPure_168_);
v___f_181_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__2), 8, 7);
lean_closure_set(v___f_181_, 0, v_fn_179_);
lean_closure_set(v___f_181_, 1, v_toPure_168_);
lean_closure_set(v___f_181_, 2, v_arg_180_);
lean_closure_set(v___f_181_, 3, v_e_165_);
lean_closure_set(v___f_181_, 4, v_inst_163_);
lean_closure_set(v___f_181_, 5, v_f_164_);
lean_closure_set(v___f_181_, 6, v_toBind_167_);
v___x_182_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_163_, v_f_164_, v_fn_179_);
v___x_183_ = lean_apply_4(v_toBind_167_, lean_box(0), lean_box(0), v___x_182_, v___f_181_);
return v___x_183_;
}
case 6:
{
lean_object* v_binderName_184_; lean_object* v_binderType_185_; lean_object* v_body_186_; uint8_t v_binderInfo_187_; lean_object* v___x_188_; lean_object* v___f_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
lean_dec(v___x_172_);
v_binderName_184_ = lean_ctor_get(v_e_165_, 0);
lean_inc(v_binderName_184_);
v_binderType_185_ = lean_ctor_get(v_e_165_, 1);
lean_inc_ref_n(v_binderType_185_, 2);
v_body_186_ = lean_ctor_get(v_e_165_, 2);
lean_inc_ref(v_body_186_);
v_binderInfo_187_ = lean_ctor_get_uint8(v_e_165_, sizeof(void*)*3 + 8);
v___x_188_ = lean_box(v_binderInfo_187_);
lean_inc(v_toBind_167_);
lean_inc(v_f_164_);
lean_inc_ref(v_inst_163_);
lean_inc(v_toPure_168_);
v___f_189_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__4___boxed), 10, 9);
lean_closure_set(v___f_189_, 0, v_binderType_185_);
lean_closure_set(v___f_189_, 1, v_binderName_184_);
lean_closure_set(v___f_189_, 2, v___x_188_);
lean_closure_set(v___f_189_, 3, v_toPure_168_);
lean_closure_set(v___f_189_, 4, v_body_186_);
lean_closure_set(v___f_189_, 5, v_e_165_);
lean_closure_set(v___f_189_, 6, v_inst_163_);
lean_closure_set(v___f_189_, 7, v_f_164_);
lean_closure_set(v___f_189_, 8, v_toBind_167_);
v___x_190_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_163_, v_f_164_, v_binderType_185_);
v___x_191_ = lean_apply_4(v_toBind_167_, lean_box(0), lean_box(0), v___x_190_, v___f_189_);
return v___x_191_;
}
case 7:
{
lean_object* v_binderName_192_; lean_object* v_binderType_193_; lean_object* v_body_194_; uint8_t v_binderInfo_195_; lean_object* v___x_196_; lean_object* v___f_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
lean_dec(v___x_172_);
v_binderName_192_ = lean_ctor_get(v_e_165_, 0);
lean_inc(v_binderName_192_);
v_binderType_193_ = lean_ctor_get(v_e_165_, 1);
lean_inc_ref_n(v_binderType_193_, 2);
v_body_194_ = lean_ctor_get(v_e_165_, 2);
lean_inc_ref(v_body_194_);
v_binderInfo_195_ = lean_ctor_get_uint8(v_e_165_, sizeof(void*)*3 + 8);
v___x_196_ = lean_box(v_binderInfo_195_);
lean_inc(v_toBind_167_);
lean_inc(v_f_164_);
lean_inc_ref(v_inst_163_);
lean_inc(v_toPure_168_);
v___f_197_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__6___boxed), 10, 9);
lean_closure_set(v___f_197_, 0, v_binderType_193_);
lean_closure_set(v___f_197_, 1, v_binderName_192_);
lean_closure_set(v___f_197_, 2, v___x_196_);
lean_closure_set(v___f_197_, 3, v_toPure_168_);
lean_closure_set(v___f_197_, 4, v_body_194_);
lean_closure_set(v___f_197_, 5, v_e_165_);
lean_closure_set(v___f_197_, 6, v_inst_163_);
lean_closure_set(v___f_197_, 7, v_f_164_);
lean_closure_set(v___f_197_, 8, v_toBind_167_);
v___x_198_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_163_, v_f_164_, v_binderType_193_);
v___x_199_ = lean_apply_4(v_toBind_167_, lean_box(0), lean_box(0), v___x_198_, v___f_197_);
return v___x_199_;
}
case 8:
{
lean_object* v___x_200_; lean_object* v___x_201_; 
lean_dec_ref_known(v_e_165_, 4);
lean_dec(v_toBind_167_);
lean_dec(v_f_164_);
lean_dec_ref(v_inst_163_);
v___x_200_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3, &l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3);
v___x_201_ = l_panic___redArg(v___x_172_, v___x_200_);
lean_dec(v___x_172_);
return v___x_201_;
}
case 11:
{
lean_object* v___x_202_; lean_object* v___x_203_; 
lean_dec_ref_known(v_e_165_, 3);
lean_dec(v_toBind_167_);
lean_dec(v_f_164_);
lean_dec_ref(v_inst_163_);
v___x_202_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3, &l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__3);
v___x_203_ = l_panic___redArg(v___x_172_, v___x_202_);
lean_dec(v___x_172_);
return v___x_203_;
}
default: 
{
lean_object* v___x_204_; 
lean_inc(v_toPure_168_);
lean_dec(v___x_172_);
lean_dec(v_toBind_167_);
lean_dec(v_f_164_);
lean_dec_ref(v_inst_163_);
v___x_204_ = lean_apply_2(v_toPure_168_, lean_box(0), v_e_165_);
return v___x_204_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__2(lean_object* v_fn_205_, lean_object* v_toPure_206_, lean_object* v_arg_207_, lean_object* v_e_208_, lean_object* v_inst_209_, lean_object* v_f_210_, lean_object* v_toBind_211_, lean_object* v_____do__lift_212_){
_start:
{
lean_object* v___f_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
lean_inc_ref(v_arg_207_);
v___f_213_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_213_, 0, v_fn_205_);
lean_closure_set(v___f_213_, 1, v_____do__lift_212_);
lean_closure_set(v___f_213_, 2, v_toPure_206_);
lean_closure_set(v___f_213_, 3, v_arg_207_);
lean_closure_set(v___f_213_, 4, v_e_208_);
v___x_214_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_209_, v_f_210_, v_arg_207_);
v___x_215_ = lean_apply_4(v_toBind_211_, lean_box(0), lean_box(0), v___x_214_, v___f_213_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM(lean_object* v_m_216_, lean_object* v_inst_217_, lean_object* v_inst_218_, lean_object* v_f_219_, lean_object* v_e_220_){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_218_, v_f_219_, v_e_220_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_mapFVarM___boxed(lean_object* v_m_222_, lean_object* v_inst_223_, lean_object* v_inst_224_, lean_object* v_f_225_, lean_object* v_e_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Lean_Compiler_LCNF_Expr_mapFVarM(v_m_222_, v_inst_223_, v_inst_224_, v_f_225_, v_e_226_);
lean_dec(v_inst_223_);
return v_res_227_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_229_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__2));
v___x_230_ = lean_unsigned_to_nat(40u);
v___x_231_ = lean_unsigned_to_nat(49u);
v___x_232_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__0));
v___x_233_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg___closed__0));
v___x_234_ = l_mkPanicMessageWithDecl(v___x_233_, v___x_232_, v___x_231_, v___x_230_, v___x_229_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___lam__1(lean_object* v_inst_235_, lean_object* v_f_236_, lean_object* v_arg_237_, lean_object* v_____r_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_235_, v_f_236_, v_arg_237_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(lean_object* v_inst_240_, lean_object* v_f_241_, lean_object* v_e_242_){
_start:
{
lean_object* v_toApplicative_243_; lean_object* v_toBind_244_; lean_object* v_ty_246_; lean_object* v_body_247_; lean_object* v_toPure_251_; uint8_t v___x_252_; 
v_toApplicative_243_ = lean_ctor_get(v_inst_240_, 0);
v_toBind_244_ = lean_ctor_get(v_inst_240_, 1);
lean_inc(v_toBind_244_);
v_toPure_251_ = lean_ctor_get(v_toApplicative_243_, 1);
v___x_252_ = l_Lean_Expr_hasFVar(v_e_242_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; lean_object* v___x_254_; 
lean_inc(v_toPure_251_);
lean_dec(v_toBind_244_);
lean_dec_ref(v_e_242_);
lean_dec(v_f_241_);
lean_dec_ref(v_inst_240_);
v___x_253_ = lean_box(0);
v___x_254_ = lean_apply_2(v_toPure_251_, lean_box(0), v___x_253_);
return v___x_254_;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_box(0);
lean_inc_ref(v_inst_240_);
v___x_256_ = l_instInhabitedOfMonad___redArg(v_inst_240_, v___x_255_);
switch(lean_ptr_tag(v_e_242_))
{
case 1:
{
lean_object* v_fvarId_257_; lean_object* v___x_258_; 
lean_dec(v___x_256_);
lean_dec(v_toBind_244_);
lean_dec_ref(v_inst_240_);
v_fvarId_257_ = lean_ctor_get(v_e_242_, 0);
lean_inc(v_fvarId_257_);
lean_dec_ref_known(v_e_242_, 1);
v___x_258_ = lean_apply_1(v_f_241_, v_fvarId_257_);
return v___x_258_;
}
case 2:
{
lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec_ref_known(v_e_242_, 1);
lean_dec(v_toBind_244_);
lean_dec(v_f_241_);
lean_dec_ref(v_inst_240_);
v___x_259_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1, &l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1);
v___x_260_ = l_panic___redArg(v___x_256_, v___x_259_);
lean_dec(v___x_256_);
return v___x_260_;
}
case 5:
{
lean_object* v_fn_261_; lean_object* v_arg_262_; lean_object* v___f_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
lean_dec(v___x_256_);
v_fn_261_ = lean_ctor_get(v_e_242_, 0);
lean_inc_ref(v_fn_261_);
v_arg_262_ = lean_ctor_get(v_e_242_, 1);
lean_inc_ref(v_arg_262_);
lean_dec_ref_known(v_e_242_, 2);
lean_inc(v_f_241_);
lean_inc_ref(v_inst_240_);
v___f_263_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_263_, 0, v_inst_240_);
lean_closure_set(v___f_263_, 1, v_f_241_);
lean_closure_set(v___f_263_, 2, v_arg_262_);
v___x_264_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_240_, v_f_241_, v_fn_261_);
v___x_265_ = lean_apply_4(v_toBind_244_, lean_box(0), lean_box(0), v___x_264_, v___f_263_);
return v___x_265_;
}
case 6:
{
lean_object* v_binderType_266_; lean_object* v_body_267_; 
lean_dec(v___x_256_);
v_binderType_266_ = lean_ctor_get(v_e_242_, 1);
lean_inc_ref(v_binderType_266_);
v_body_267_ = lean_ctor_get(v_e_242_, 2);
lean_inc_ref(v_body_267_);
lean_dec_ref_known(v_e_242_, 3);
v_ty_246_ = v_binderType_266_;
v_body_247_ = v_body_267_;
goto v___jp_245_;
}
case 7:
{
lean_object* v_binderType_268_; lean_object* v_body_269_; 
lean_dec(v___x_256_);
v_binderType_268_ = lean_ctor_get(v_e_242_, 1);
lean_inc_ref(v_binderType_268_);
v_body_269_ = lean_ctor_get(v_e_242_, 2);
lean_inc_ref(v_body_269_);
lean_dec_ref_known(v_e_242_, 3);
v_ty_246_ = v_binderType_268_;
v_body_247_ = v_body_269_;
goto v___jp_245_;
}
case 8:
{
lean_object* v___x_270_; lean_object* v___x_271_; 
lean_dec_ref_known(v_e_242_, 4);
lean_dec(v_toBind_244_);
lean_dec(v_f_241_);
lean_dec_ref(v_inst_240_);
v___x_270_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1, &l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1);
v___x_271_ = l_panic___redArg(v___x_256_, v___x_270_);
lean_dec(v___x_256_);
return v___x_271_;
}
case 11:
{
lean_object* v___x_272_; lean_object* v___x_273_; 
lean_dec_ref_known(v_e_242_, 3);
lean_dec(v_toBind_244_);
lean_dec(v_f_241_);
lean_dec_ref(v_inst_240_);
v___x_272_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1, &l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___closed__1);
v___x_273_ = l_panic___redArg(v___x_256_, v___x_272_);
lean_dec(v___x_256_);
return v___x_273_;
}
default: 
{
lean_object* v___x_274_; 
lean_inc(v_toPure_251_);
lean_dec(v___x_256_);
lean_dec(v_toBind_244_);
lean_dec_ref(v_e_242_);
lean_dec(v_f_241_);
lean_dec_ref(v_inst_240_);
v___x_274_ = lean_apply_2(v_toPure_251_, lean_box(0), v___x_255_);
return v___x_274_;
}
}
}
v___jp_245_:
{
lean_object* v___f_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
lean_inc(v_f_241_);
lean_inc_ref(v_inst_240_);
v___f_248_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_248_, 0, v_inst_240_);
lean_closure_set(v___f_248_, 1, v_f_241_);
lean_closure_set(v___f_248_, 2, v_body_247_);
v___x_249_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_240_, v_f_241_, v_ty_246_);
v___x_250_ = lean_apply_4(v_toBind_244_, lean_box(0), lean_box(0), v___x_249_, v___f_248_);
return v___x_250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___redArg___lam__0(lean_object* v_inst_275_, lean_object* v_f_276_, lean_object* v_body_277_, lean_object* v_____r_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_275_, v_f_276_, v_body_277_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM(lean_object* v_m_280_, lean_object* v_inst_281_, lean_object* v_f_282_, lean_object* v_e_283_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_281_, v_f_282_, v_e_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__0(lean_object* v_m_285_, lean_object* v_inst_286_, lean_object* v_inst_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_287_, v___y_288_, v___y_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__0___boxed(lean_object* v_m_291_, lean_object* v_inst_292_, lean_object* v_inst_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__0(v_m_291_, v_inst_292_, v_inst_293_, v___y_294_, v___y_295_);
lean_dec(v_inst_292_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarExpr___lam__1(lean_object* v_m_297_, lean_object* v_inst_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_298_, v___y_299_, v___y_300_);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__0(lean_object* v_arg_308_, lean_object* v_toPure_309_, lean_object* v_____do__lift_310_){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateFVarImp___redArg(v_arg_308_, v_____do__lift_310_);
v___x_312_ = lean_apply_2(v_toPure_309_, lean_box(0), v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__1(uint8_t v_pu_313_, lean_object* v_arg_314_, lean_object* v_toPure_315_, lean_object* v_____do__lift_316_){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(v_pu_313_, v_arg_314_, v_____do__lift_316_);
v___x_318_ = lean_apply_2(v_toPure_315_, lean_box(0), v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__1___boxed(lean_object* v_pu_319_, lean_object* v_arg_320_, lean_object* v_toPure_321_, lean_object* v_____do__lift_322_){
_start:
{
uint8_t v_pu_boxed_323_; lean_object* v_res_324_; 
v_pu_boxed_323_ = lean_unbox(v_pu_319_);
v_res_324_ = l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__1(v_pu_boxed_323_, v_arg_320_, v_toPure_321_, v_____do__lift_322_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(uint8_t v_pu_325_, lean_object* v_inst_326_, lean_object* v_f_327_, lean_object* v_arg_328_){
_start:
{
switch(lean_obj_tag(v_arg_328_))
{
case 0:
{
lean_object* v_toApplicative_329_; lean_object* v_toPure_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v_toApplicative_329_ = lean_ctor_get(v_inst_326_, 0);
lean_inc_ref(v_toApplicative_329_);
lean_dec(v_f_327_);
lean_dec_ref(v_inst_326_);
v_toPure_330_ = lean_ctor_get(v_toApplicative_329_, 1);
lean_inc(v_toPure_330_);
lean_dec_ref(v_toApplicative_329_);
v___x_331_ = lean_box(0);
v___x_332_ = lean_apply_2(v_toPure_330_, lean_box(0), v___x_331_);
return v___x_332_;
}
case 1:
{
lean_object* v_toApplicative_333_; lean_object* v_toBind_334_; lean_object* v_toPure_335_; lean_object* v_fvarId_336_; lean_object* v___f_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v_toApplicative_333_ = lean_ctor_get(v_inst_326_, 0);
lean_inc_ref(v_toApplicative_333_);
v_toBind_334_ = lean_ctor_get(v_inst_326_, 1);
lean_inc(v_toBind_334_);
lean_dec_ref(v_inst_326_);
v_toPure_335_ = lean_ctor_get(v_toApplicative_333_, 1);
lean_inc(v_toPure_335_);
lean_dec_ref(v_toApplicative_333_);
v_fvarId_336_ = lean_ctor_get(v_arg_328_, 0);
lean_inc(v_fvarId_336_);
v___f_337_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_337_, 0, v_arg_328_);
lean_closure_set(v___f_337_, 1, v_toPure_335_);
v___x_338_ = lean_apply_1(v_f_327_, v_fvarId_336_);
v___x_339_ = lean_apply_4(v_toBind_334_, lean_box(0), lean_box(0), v___x_338_, v___f_337_);
return v___x_339_;
}
case 2:
{
lean_object* v_toApplicative_340_; lean_object* v_toBind_341_; lean_object* v_toPure_342_; lean_object* v_expr_343_; lean_object* v___x_344_; lean_object* v___f_345_; lean_object* v___x_346_; lean_object* v___x_347_; 
v_toApplicative_340_ = lean_ctor_get(v_inst_326_, 0);
v_toBind_341_ = lean_ctor_get(v_inst_326_, 1);
lean_inc(v_toBind_341_);
v_toPure_342_ = lean_ctor_get(v_toApplicative_340_, 1);
v_expr_343_ = lean_ctor_get(v_arg_328_, 0);
lean_inc_ref(v_expr_343_);
v___x_344_ = lean_box(v_pu_325_);
lean_inc(v_toPure_342_);
v___f_345_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_345_, 0, v___x_344_);
lean_closure_set(v___f_345_, 1, v_arg_328_);
lean_closure_set(v___f_345_, 2, v_toPure_342_);
v___x_346_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_326_, v_f_327_, v_expr_343_);
v___x_347_ = lean_apply_4(v_toBind_341_, lean_box(0), lean_box(0), v___x_346_, v___f_345_);
return v___x_347_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg___boxed(lean_object* v_pu_348_, lean_object* v_inst_349_, lean_object* v_f_350_, lean_object* v_arg_351_){
_start:
{
uint8_t v_pu_boxed_352_; lean_object* v_res_353_; 
v_pu_boxed_352_ = lean_unbox(v_pu_348_);
v_res_353_ = l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(v_pu_boxed_352_, v_inst_349_, v_f_350_, v_arg_351_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM(lean_object* v_m_354_, uint8_t v_pu_355_, lean_object* v_inst_356_, lean_object* v_inst_357_, lean_object* v_f_358_, lean_object* v_arg_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(v_pu_355_, v_inst_357_, v_f_358_, v_arg_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_mapFVarM___boxed(lean_object* v_m_361_, lean_object* v_pu_362_, lean_object* v_inst_363_, lean_object* v_inst_364_, lean_object* v_f_365_, lean_object* v_arg_366_){
_start:
{
uint8_t v_pu_boxed_367_; lean_object* v_res_368_; 
v_pu_boxed_367_ = lean_unbox(v_pu_362_);
v_res_368_ = l_Lean_Compiler_LCNF_Arg_mapFVarM(v_m_361_, v_pu_boxed_367_, v_inst_363_, v_inst_364_, v_f_365_, v_arg_366_);
lean_dec(v_inst_363_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(lean_object* v_inst_369_, lean_object* v_f_370_, lean_object* v_arg_371_){
_start:
{
switch(lean_obj_tag(v_arg_371_))
{
case 0:
{
lean_object* v_toApplicative_372_; lean_object* v_toPure_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v_toApplicative_372_ = lean_ctor_get(v_inst_369_, 0);
lean_inc_ref(v_toApplicative_372_);
lean_dec(v_f_370_);
lean_dec_ref(v_inst_369_);
v_toPure_373_ = lean_ctor_get(v_toApplicative_372_, 1);
lean_inc(v_toPure_373_);
lean_dec_ref(v_toApplicative_372_);
v___x_374_ = lean_box(0);
v___x_375_ = lean_apply_2(v_toPure_373_, lean_box(0), v___x_374_);
return v___x_375_;
}
case 1:
{
lean_object* v_fvarId_376_; lean_object* v___x_377_; 
lean_dec_ref(v_inst_369_);
v_fvarId_376_ = lean_ctor_get(v_arg_371_, 0);
lean_inc(v_fvarId_376_);
lean_dec_ref_known(v_arg_371_, 1);
v___x_377_ = lean_apply_1(v_f_370_, v_fvarId_376_);
return v___x_377_;
}
case 2:
{
lean_object* v_expr_378_; lean_object* v___x_379_; 
v_expr_378_ = lean_ctor_get(v_arg_371_, 0);
lean_inc_ref(v_expr_378_);
lean_dec_ref_known(v_arg_371_, 1);
v___x_379_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_369_, v_f_370_, v_expr_378_);
return v___x_379_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM(lean_object* v_m_380_, uint8_t v_pu_381_, lean_object* v_inst_382_, lean_object* v_f_383_, lean_object* v_arg_384_){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(v_inst_382_, v_f_383_, v_arg_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___boxed(lean_object* v_m_386_, lean_object* v_pu_387_, lean_object* v_inst_388_, lean_object* v_f_389_, lean_object* v_arg_390_){
_start:
{
uint8_t v_pu_boxed_391_; lean_object* v_res_392_; 
v_pu_boxed_391_ = lean_unbox(v_pu_387_);
v_res_392_ = l_Lean_Compiler_LCNF_Arg_forFVarM(v_m_386_, v_pu_boxed_391_, v_inst_388_, v_f_389_, v_arg_390_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__0(uint8_t v_pu_393_, lean_object* v_m_394_, lean_object* v_inst_395_, lean_object* v_inst_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(v_pu_393_, v_inst_396_, v___y_397_, v___y_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__0___boxed(lean_object* v_pu_400_, lean_object* v_m_401_, lean_object* v_inst_402_, lean_object* v_inst_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
uint8_t v_pu_boxed_406_; lean_object* v_res_407_; 
v_pu_boxed_406_ = lean_unbox(v_pu_400_);
v_res_407_ = l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__0(v_pu_boxed_406_, v_m_401_, v_inst_402_, v_inst_403_, v___y_404_, v___y_405_);
lean_dec(v_inst_402_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__1(lean_object* v_m_408_, lean_object* v_inst_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(v_inst_409_, v___y_410_, v___y_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg(uint8_t v_pu_414_){
_start:
{
lean_object* v___x_415_; lean_object* v___f_416_; lean_object* v___f_417_; lean_object* v___x_418_; 
v___x_415_ = lean_box(v_pu_414_);
v___f_416_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_416_, 0, v___x_415_);
v___f_417_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarArg___closed__0));
v___x_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_418_, 0, v___f_416_);
lean_ctor_set(v___x_418_, 1, v___f_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarArg___boxed(lean_object* v_pu_419_){
_start:
{
uint8_t v_pu_boxed_420_; lean_object* v_res_421_; 
v_pu_boxed_420_ = lean_unbox(v_pu_419_);
v_res_421_ = l_Lean_Compiler_LCNF_instTraverseFVarArg(v_pu_boxed_420_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__0(uint8_t v_pu_422_, lean_object* v_inst_423_, lean_object* v_f_424_, lean_object* v___y_425_){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(v_pu_422_, v_inst_423_, v_f_424_, v___y_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__0___boxed(lean_object* v_pu_427_, lean_object* v_inst_428_, lean_object* v_f_429_, lean_object* v___y_430_){
_start:
{
uint8_t v_pu_boxed_431_; lean_object* v_res_432_; 
v_pu_boxed_431_ = lean_unbox(v_pu_427_);
v_res_432_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__0(v_pu_boxed_431_, v_inst_428_, v_f_429_, v___y_430_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__1(lean_object* v_e_433_, lean_object* v_toPure_434_, lean_object* v_____do__lift_435_){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_433_, v_____do__lift_435_);
v___x_437_ = lean_apply_2(v_toPure_434_, lean_box(0), v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__2(uint8_t v_pu_438_, lean_object* v_e_439_, lean_object* v_toPure_440_, lean_object* v_____do__lift_441_){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_438_, v_e_439_, v_____do__lift_441_);
v___x_443_ = lean_apply_2(v_toPure_440_, lean_box(0), v___x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__2___boxed(lean_object* v_pu_444_, lean_object* v_e_445_, lean_object* v_toPure_446_, lean_object* v_____do__lift_447_){
_start:
{
uint8_t v_pu_boxed_448_; lean_object* v_res_449_; 
v_pu_boxed_448_ = lean_unbox(v_pu_444_);
v_res_449_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__2(v_pu_boxed_448_, v_e_445_, v_toPure_446_, v_____do__lift_447_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__7(lean_object* v_e_450_, lean_object* v_____do__lift_451_, lean_object* v_toPure_452_, lean_object* v_____do__lift_453_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(v_e_450_, v_____do__lift_451_, v_____do__lift_453_);
v___x_455_ = lean_apply_2(v_toPure_452_, lean_box(0), v___x_454_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__3(lean_object* v_e_456_, lean_object* v_toPure_457_, lean_object* v_args_458_, lean_object* v_inst_459_, lean_object* v___f_460_, lean_object* v_toBind_461_, lean_object* v_____do__lift_462_){
_start:
{
lean_object* v___f_463_; size_t v_sz_464_; size_t v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___f_463_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__7), 4, 3);
lean_closure_set(v___f_463_, 0, v_e_456_);
lean_closure_set(v___f_463_, 1, v_____do__lift_462_);
lean_closure_set(v___f_463_, 2, v_toPure_457_);
v_sz_464_ = lean_array_size(v_args_458_);
v___x_465_ = ((size_t)0ULL);
v___x_466_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_459_, v___f_460_, v_sz_464_, v___x_465_, v_args_458_);
v___x_467_ = lean_apply_4(v_toBind_461_, lean_box(0), lean_box(0), v___x_466_, v___f_463_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__8(lean_object* v_e_468_, lean_object* v_n_469_, lean_object* v_toPure_470_, lean_object* v_____do__lift_471_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(v_e_468_, v_n_469_, v_____do__lift_471_);
v___x_473_ = lean_apply_2(v_toPure_470_, lean_box(0), v___x_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__5(lean_object* v_e_474_, lean_object* v_____do__lift_475_, lean_object* v_i_476_, uint8_t v_updateHeader_477_, lean_object* v_toPure_478_, lean_object* v_____do__lift_479_){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_480_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(v_e_474_, v_____do__lift_475_, v_i_476_, v_updateHeader_477_, v_____do__lift_479_);
v___x_481_ = lean_apply_2(v_toPure_478_, lean_box(0), v___x_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__5___boxed(lean_object* v_e_482_, lean_object* v_____do__lift_483_, lean_object* v_i_484_, lean_object* v_updateHeader_485_, lean_object* v_toPure_486_, lean_object* v_____do__lift_487_){
_start:
{
uint8_t v_updateHeader_600__boxed_488_; lean_object* v_res_489_; 
v_updateHeader_600__boxed_488_ = lean_unbox(v_updateHeader_485_);
v_res_489_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__5(v_e_482_, v_____do__lift_483_, v_i_484_, v_updateHeader_600__boxed_488_, v_toPure_486_, v_____do__lift_487_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__4(lean_object* v_e_490_, lean_object* v_i_491_, uint8_t v_updateHeader_492_, lean_object* v_toPure_493_, lean_object* v_args_494_, lean_object* v_inst_495_, lean_object* v___f_496_, lean_object* v_toBind_497_, lean_object* v_____do__lift_498_){
_start:
{
lean_object* v___x_499_; lean_object* v___f_500_; size_t v_sz_501_; size_t v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_499_ = lean_box(v_updateHeader_492_);
v___f_500_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__5___boxed), 6, 5);
lean_closure_set(v___f_500_, 0, v_e_490_);
lean_closure_set(v___f_500_, 1, v_____do__lift_498_);
lean_closure_set(v___f_500_, 2, v_i_491_);
lean_closure_set(v___f_500_, 3, v___x_499_);
lean_closure_set(v___f_500_, 4, v_toPure_493_);
v_sz_501_ = lean_array_size(v_args_494_);
v___x_502_ = ((size_t)0ULL);
v___x_503_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_495_, v___f_496_, v_sz_501_, v___x_502_, v_args_494_);
v___x_504_ = lean_apply_4(v_toBind_497_, lean_box(0), lean_box(0), v___x_503_, v___f_500_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__4___boxed(lean_object* v_e_505_, lean_object* v_i_506_, lean_object* v_updateHeader_507_, lean_object* v_toPure_508_, lean_object* v_args_509_, lean_object* v_inst_510_, lean_object* v___f_511_, lean_object* v_toBind_512_, lean_object* v_____do__lift_513_){
_start:
{
uint8_t v_updateHeader_615__boxed_514_; lean_object* v_res_515_; 
v_updateHeader_615__boxed_514_ = lean_unbox(v_updateHeader_507_);
v_res_515_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__4(v_e_505_, v_i_506_, v_updateHeader_615__boxed_514_, v_toPure_508_, v_args_509_, v_inst_510_, v___f_511_, v_toBind_512_, v_____do__lift_513_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__6(lean_object* v_e_516_, lean_object* v_ty_517_, lean_object* v_toPure_518_, lean_object* v_____do__lift_519_){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(v_e_516_, v_ty_517_, v_____do__lift_519_);
v___x_521_ = lean_apply_2(v_toPure_518_, lean_box(0), v___x_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__9(lean_object* v_e_522_, lean_object* v_toPure_523_, lean_object* v_____do__lift_524_){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(v_e_522_, v_____do__lift_524_);
v___x_526_ = lean_apply_2(v_toPure_523_, lean_box(0), v___x_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__10(lean_object* v_e_527_, lean_object* v_toPure_528_, lean_object* v_____do__lift_529_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(v_e_527_, v_____do__lift_529_);
v___x_531_ = lean_apply_2(v_toPure_528_, lean_box(0), v___x_530_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg(uint8_t v_pu_532_, lean_object* v_inst_533_, lean_object* v_f_534_, lean_object* v_e_535_){
_start:
{
lean_object* v_toApplicative_536_; lean_object* v_toBind_537_; lean_object* v_toPure_538_; lean_object* v___x_539_; lean_object* v___f_540_; lean_object* v___f_541_; lean_object* v_args_543_; lean_object* v___x_548_; lean_object* v___f_549_; lean_object* v_fvarId_551_; 
v_toApplicative_536_ = lean_ctor_get(v_inst_533_, 0);
v_toBind_537_ = lean_ctor_get(v_inst_533_, 1);
lean_inc(v_toBind_537_);
v_toPure_538_ = lean_ctor_get(v_toApplicative_536_, 1);
v___x_539_ = lean_box(v_pu_532_);
lean_inc(v_f_534_);
lean_inc_ref(v_inst_533_);
v___f_540_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_540_, 0, v___x_539_);
lean_closure_set(v___f_540_, 1, v_inst_533_);
lean_closure_set(v___f_540_, 2, v_f_534_);
lean_inc_n(v_toPure_538_, 2);
lean_inc_n(v_e_535_, 2);
v___f_541_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__1), 3, 2);
lean_closure_set(v___f_541_, 0, v_e_535_);
lean_closure_set(v___f_541_, 1, v_toPure_538_);
v___x_548_ = lean_box(v_pu_532_);
v___f_549_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_549_, 0, v___x_548_);
lean_closure_set(v___f_549_, 1, v_e_535_);
lean_closure_set(v___f_549_, 2, v_toPure_538_);
switch(lean_obj_tag(v_e_535_))
{
case 2:
{
lean_object* v_struct_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_struct_554_ = lean_ctor_get(v_e_535_, 2);
lean_inc(v_struct_554_);
lean_dec_ref_known(v_e_535_, 3);
v___x_555_ = lean_apply_1(v_f_534_, v_struct_554_);
v___x_556_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_555_, v___f_549_);
return v___x_556_;
}
case 3:
{
lean_object* v_args_557_; size_t v_sz_558_; size_t v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
lean_dec_ref(v___f_549_);
lean_dec(v_f_534_);
v_args_557_ = lean_ctor_get(v_e_535_, 2);
lean_inc_ref(v_args_557_);
lean_dec_ref_known(v_e_535_, 3);
v_sz_558_ = lean_array_size(v_args_557_);
v___x_559_ = ((size_t)0ULL);
v___x_560_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_533_, v___f_540_, v_sz_558_, v___x_559_, v_args_557_);
v___x_561_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_560_, v___f_541_);
return v___x_561_;
}
case 4:
{
lean_object* v_fvarId_562_; lean_object* v_args_563_; lean_object* v___f_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
lean_inc(v_toPure_538_);
lean_dec_ref(v___f_549_);
lean_dec_ref(v___f_541_);
v_fvarId_562_ = lean_ctor_get(v_e_535_, 0);
lean_inc(v_fvarId_562_);
v_args_563_ = lean_ctor_get(v_e_535_, 1);
lean_inc_ref(v_args_563_);
lean_inc(v_toBind_537_);
v___f_564_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__3), 7, 6);
lean_closure_set(v___f_564_, 0, v_e_535_);
lean_closure_set(v___f_564_, 1, v_toPure_538_);
lean_closure_set(v___f_564_, 2, v_args_563_);
lean_closure_set(v___f_564_, 3, v_inst_533_);
lean_closure_set(v___f_564_, 4, v___f_540_);
lean_closure_set(v___f_564_, 5, v_toBind_537_);
v___x_565_ = lean_apply_1(v_f_534_, v_fvarId_562_);
v___x_566_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_565_, v___f_564_);
return v___x_566_;
}
case 5:
{
lean_object* v_args_567_; size_t v_sz_568_; size_t v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
lean_dec_ref(v___f_549_);
lean_dec(v_f_534_);
v_args_567_ = lean_ctor_get(v_e_535_, 1);
lean_inc_ref(v_args_567_);
lean_dec_ref_known(v_e_535_, 2);
v_sz_568_ = lean_array_size(v_args_567_);
v___x_569_ = ((size_t)0ULL);
v___x_570_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_533_, v___f_540_, v_sz_568_, v___x_569_, v_args_567_);
v___x_571_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_570_, v___f_541_);
return v___x_571_;
}
case 6:
{
lean_object* v_var_572_; 
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_var_572_ = lean_ctor_get(v_e_535_, 1);
lean_inc(v_var_572_);
lean_dec_ref_known(v_e_535_, 2);
v_fvarId_551_ = v_var_572_;
goto v___jp_550_;
}
case 7:
{
lean_object* v_var_573_; 
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_var_573_ = lean_ctor_get(v_e_535_, 1);
lean_inc(v_var_573_);
lean_dec_ref_known(v_e_535_, 2);
v_fvarId_551_ = v_var_573_;
goto v___jp_550_;
}
case 8:
{
lean_object* v_var_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_var_574_ = lean_ctor_get(v_e_535_, 2);
lean_inc(v_var_574_);
lean_dec_ref_known(v_e_535_, 3);
v___x_575_ = lean_apply_1(v_f_534_, v_var_574_);
v___x_576_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_575_, v___f_549_);
return v___x_576_;
}
case 9:
{
lean_object* v_args_577_; 
lean_dec_ref(v___f_549_);
lean_dec(v_f_534_);
v_args_577_ = lean_ctor_get(v_e_535_, 1);
lean_inc_ref(v_args_577_);
lean_dec_ref_known(v_e_535_, 2);
v_args_543_ = v_args_577_;
goto v___jp_542_;
}
case 10:
{
lean_object* v_args_578_; 
lean_dec_ref(v___f_549_);
lean_dec(v_f_534_);
v_args_578_ = lean_ctor_get(v_e_535_, 1);
lean_inc_ref(v_args_578_);
lean_dec_ref_known(v_e_535_, 2);
v_args_543_ = v_args_578_;
goto v___jp_542_;
}
case 11:
{
lean_object* v_n_579_; lean_object* v_var_580_; lean_object* v___f_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
lean_inc(v_toPure_538_);
lean_dec_ref(v___f_549_);
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_n_579_ = lean_ctor_get(v_e_535_, 0);
lean_inc(v_n_579_);
v_var_580_ = lean_ctor_get(v_e_535_, 1);
lean_inc(v_var_580_);
v___f_581_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__8), 4, 3);
lean_closure_set(v___f_581_, 0, v_e_535_);
lean_closure_set(v___f_581_, 1, v_n_579_);
lean_closure_set(v___f_581_, 2, v_toPure_538_);
v___x_582_ = lean_apply_1(v_f_534_, v_var_580_);
v___x_583_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_582_, v___f_581_);
return v___x_583_;
}
case 12:
{
lean_object* v_var_584_; lean_object* v_i_585_; uint8_t v_updateHeader_586_; lean_object* v_args_587_; lean_object* v___x_588_; lean_object* v___f_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
lean_inc(v_toPure_538_);
lean_dec_ref(v___f_549_);
lean_dec_ref(v___f_541_);
v_var_584_ = lean_ctor_get(v_e_535_, 0);
lean_inc(v_var_584_);
v_i_585_ = lean_ctor_get(v_e_535_, 1);
lean_inc_ref(v_i_585_);
v_updateHeader_586_ = lean_ctor_get_uint8(v_e_535_, sizeof(void*)*3);
v_args_587_ = lean_ctor_get(v_e_535_, 2);
lean_inc_ref(v_args_587_);
v___x_588_ = lean_box(v_updateHeader_586_);
lean_inc(v_toBind_537_);
v___f_589_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_589_, 0, v_e_535_);
lean_closure_set(v___f_589_, 1, v_i_585_);
lean_closure_set(v___f_589_, 2, v___x_588_);
lean_closure_set(v___f_589_, 3, v_toPure_538_);
lean_closure_set(v___f_589_, 4, v_args_587_);
lean_closure_set(v___f_589_, 5, v_inst_533_);
lean_closure_set(v___f_589_, 6, v___f_540_);
lean_closure_set(v___f_589_, 7, v_toBind_537_);
v___x_590_ = lean_apply_1(v_f_534_, v_var_584_);
v___x_591_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_590_, v___f_589_);
return v___x_591_;
}
case 13:
{
lean_object* v_ty_592_; lean_object* v_fvarId_593_; lean_object* v___f_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
lean_inc(v_toPure_538_);
lean_dec_ref(v___f_549_);
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_ty_592_ = lean_ctor_get(v_e_535_, 0);
lean_inc_ref(v_ty_592_);
v_fvarId_593_ = lean_ctor_get(v_e_535_, 1);
lean_inc(v_fvarId_593_);
v___f_594_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__6), 4, 3);
lean_closure_set(v___f_594_, 0, v_e_535_);
lean_closure_set(v___f_594_, 1, v_ty_592_);
lean_closure_set(v___f_594_, 2, v_toPure_538_);
v___x_595_ = lean_apply_1(v_f_534_, v_fvarId_593_);
v___x_596_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_595_, v___f_594_);
return v___x_596_;
}
case 14:
{
lean_object* v_fvarId_597_; lean_object* v___f_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
lean_inc(v_toPure_538_);
lean_dec_ref(v___f_549_);
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_fvarId_597_ = lean_ctor_get(v_e_535_, 0);
lean_inc(v_fvarId_597_);
v___f_598_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__9), 3, 2);
lean_closure_set(v___f_598_, 0, v_e_535_);
lean_closure_set(v___f_598_, 1, v_toPure_538_);
v___x_599_ = lean_apply_1(v_f_534_, v_fvarId_597_);
v___x_600_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_599_, v___f_598_);
return v___x_600_;
}
case 15:
{
lean_object* v_fvarId_601_; lean_object* v___f_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
lean_inc(v_toPure_538_);
lean_dec_ref(v___f_549_);
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec_ref(v_inst_533_);
v_fvarId_601_ = lean_ctor_get(v_e_535_, 0);
lean_inc(v_fvarId_601_);
v___f_602_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___lam__10), 3, 2);
lean_closure_set(v___f_602_, 0, v_e_535_);
lean_closure_set(v___f_602_, 1, v_toPure_538_);
v___x_603_ = lean_apply_1(v_f_534_, v_fvarId_601_);
v___x_604_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_603_, v___f_602_);
return v___x_604_;
}
default: 
{
lean_object* v___x_605_; 
lean_inc(v_toPure_538_);
lean_dec_ref(v___f_549_);
lean_dec_ref(v___f_541_);
lean_dec_ref(v___f_540_);
lean_dec(v_toBind_537_);
lean_dec(v_f_534_);
lean_dec_ref(v_inst_533_);
v___x_605_ = lean_apply_2(v_toPure_538_, lean_box(0), v_e_535_);
return v___x_605_;
}
}
v___jp_542_:
{
size_t v_sz_544_; size_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v_sz_544_ = lean_array_size(v_args_543_);
v___x_545_ = ((size_t)0ULL);
v___x_546_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_533_, v___f_540_, v_sz_544_, v___x_545_, v_args_543_);
v___x_547_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_546_, v___f_541_);
return v___x_547_;
}
v___jp_550_:
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = lean_apply_1(v_f_534_, v_fvarId_551_);
v___x_553_ = lean_apply_4(v_toBind_537_, lean_box(0), lean_box(0), v___x_552_, v___f_549_);
return v___x_553_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg___boxed(lean_object* v_pu_606_, lean_object* v_inst_607_, lean_object* v_f_608_, lean_object* v_e_609_){
_start:
{
uint8_t v_pu_boxed_610_; lean_object* v_res_611_; 
v_pu_boxed_610_ = lean_unbox(v_pu_606_);
v_res_611_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg(v_pu_boxed_610_, v_inst_607_, v_f_608_, v_e_609_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM(lean_object* v_m_612_, uint8_t v_pu_613_, lean_object* v_inst_614_, lean_object* v_inst_615_, lean_object* v_f_616_, lean_object* v_e_617_){
_start:
{
lean_object* v___x_618_; 
v___x_618_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg(v_pu_613_, v_inst_615_, v_f_616_, v_e_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_mapFVarM___boxed(lean_object* v_m_619_, lean_object* v_pu_620_, lean_object* v_inst_621_, lean_object* v_inst_622_, lean_object* v_f_623_, lean_object* v_e_624_){
_start:
{
uint8_t v_pu_boxed_625_; lean_object* v_res_626_; 
v_pu_boxed_625_ = lean_unbox(v_pu_620_);
v_res_626_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM(v_m_619_, v_pu_boxed_625_, v_inst_621_, v_inst_622_, v_f_623_, v_e_624_);
lean_dec(v_inst_621_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__0(lean_object* v_inst_627_, lean_object* v_f_628_, lean_object* v_x_629_, lean_object* v___y_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(v_inst_627_, v_f_628_, v___y_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__3(lean_object* v_args_632_, lean_object* v_toPure_633_, lean_object* v_inst_634_, lean_object* v___f_635_, lean_object* v_____r_636_){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; 
v___x_637_ = lean_unsigned_to_nat(0u);
v___x_638_ = lean_array_get_size(v_args_632_);
v___x_639_ = lean_box(0);
v___x_640_ = lean_nat_dec_lt(v___x_637_, v___x_638_);
if (v___x_640_ == 0)
{
lean_object* v___x_641_; 
lean_dec(v___f_635_);
lean_dec_ref(v_inst_634_);
lean_dec_ref(v_args_632_);
v___x_641_ = lean_apply_2(v_toPure_633_, lean_box(0), v___x_639_);
return v___x_641_;
}
else
{
size_t v___x_642_; size_t v___x_643_; lean_object* v___x_644_; 
lean_dec(v_toPure_633_);
v___x_642_ = ((size_t)0ULL);
v___x_643_ = lean_usize_of_nat(v___x_638_);
v___x_644_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_634_, v___f_635_, v_args_632_, v___x_642_, v___x_643_, v___x_639_);
return v___x_644_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg(lean_object* v_inst_645_, lean_object* v_f_646_, lean_object* v_e_647_){
_start:
{
lean_object* v_toApplicative_648_; lean_object* v_toBind_649_; lean_object* v_toPure_650_; lean_object* v___f_651_; lean_object* v_args_653_; 
v_toApplicative_648_ = lean_ctor_get(v_inst_645_, 0);
v_toBind_649_ = lean_ctor_get(v_inst_645_, 1);
v_toPure_650_ = lean_ctor_get(v_toApplicative_648_, 1);
lean_inc(v_f_646_);
lean_inc_ref(v_inst_645_);
v___f_651_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_651_, 0, v_inst_645_);
lean_closure_set(v___f_651_, 1, v_f_646_);
switch(lean_obj_tag(v_e_647_))
{
case 2:
{
lean_object* v_struct_662_; lean_object* v___x_663_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_struct_662_ = lean_ctor_get(v_e_647_, 2);
lean_inc(v_struct_662_);
lean_dec_ref_known(v_e_647_, 3);
v___x_663_ = lean_apply_1(v_f_646_, v_struct_662_);
return v___x_663_;
}
case 3:
{
lean_object* v_args_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
lean_dec(v_f_646_);
v_args_664_ = lean_ctor_get(v_e_647_, 2);
lean_inc_ref(v_args_664_);
lean_dec_ref_known(v_e_647_, 3);
v___x_665_ = lean_unsigned_to_nat(0u);
v___x_666_ = lean_array_get_size(v_args_664_);
v___x_667_ = lean_box(0);
v___x_668_ = lean_nat_dec_lt(v___x_665_, v___x_666_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; 
lean_inc(v_toPure_650_);
lean_dec_ref(v_args_664_);
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v___x_669_ = lean_apply_2(v_toPure_650_, lean_box(0), v___x_667_);
return v___x_669_;
}
else
{
size_t v___x_670_; size_t v___x_671_; lean_object* v___x_672_; 
v___x_670_ = ((size_t)0ULL);
v___x_671_ = lean_usize_of_nat(v___x_666_);
v___x_672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_645_, v___f_651_, v_args_664_, v___x_670_, v___x_671_, v___x_667_);
return v___x_672_;
}
}
case 4:
{
lean_object* v_fvarId_673_; lean_object* v_args_674_; lean_object* v___f_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
lean_inc(v_toPure_650_);
lean_inc(v_toBind_649_);
v_fvarId_673_ = lean_ctor_get(v_e_647_, 0);
lean_inc(v_fvarId_673_);
v_args_674_ = lean_ctor_get(v_e_647_, 1);
lean_inc_ref(v_args_674_);
lean_dec_ref_known(v_e_647_, 2);
v___f_675_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__3), 5, 4);
lean_closure_set(v___f_675_, 0, v_args_674_);
lean_closure_set(v___f_675_, 1, v_toPure_650_);
lean_closure_set(v___f_675_, 2, v_inst_645_);
lean_closure_set(v___f_675_, 3, v___f_651_);
v___x_676_ = lean_apply_1(v_f_646_, v_fvarId_673_);
v___x_677_ = lean_apply_4(v_toBind_649_, lean_box(0), lean_box(0), v___x_676_, v___f_675_);
return v___x_677_;
}
case 5:
{
lean_object* v_args_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; uint8_t v___x_682_; 
lean_dec(v_f_646_);
v_args_678_ = lean_ctor_get(v_e_647_, 1);
lean_inc_ref(v_args_678_);
lean_dec_ref_known(v_e_647_, 2);
v___x_679_ = lean_unsigned_to_nat(0u);
v___x_680_ = lean_array_get_size(v_args_678_);
v___x_681_ = lean_box(0);
v___x_682_ = lean_nat_dec_lt(v___x_679_, v___x_680_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; 
lean_inc(v_toPure_650_);
lean_dec_ref(v_args_678_);
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v___x_683_ = lean_apply_2(v_toPure_650_, lean_box(0), v___x_681_);
return v___x_683_;
}
else
{
size_t v___x_684_; size_t v___x_685_; lean_object* v___x_686_; 
v___x_684_ = ((size_t)0ULL);
v___x_685_ = lean_usize_of_nat(v___x_680_);
v___x_686_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_645_, v___f_651_, v_args_678_, v___x_684_, v___x_685_, v___x_681_);
return v___x_686_;
}
}
case 6:
{
lean_object* v_var_687_; lean_object* v___x_688_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_var_687_ = lean_ctor_get(v_e_647_, 1);
lean_inc(v_var_687_);
lean_dec_ref_known(v_e_647_, 2);
v___x_688_ = lean_apply_1(v_f_646_, v_var_687_);
return v___x_688_;
}
case 7:
{
lean_object* v_var_689_; lean_object* v___x_690_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_var_689_ = lean_ctor_get(v_e_647_, 1);
lean_inc(v_var_689_);
lean_dec_ref_known(v_e_647_, 2);
v___x_690_ = lean_apply_1(v_f_646_, v_var_689_);
return v___x_690_;
}
case 8:
{
lean_object* v_var_691_; lean_object* v___x_692_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_var_691_ = lean_ctor_get(v_e_647_, 2);
lean_inc(v_var_691_);
lean_dec_ref_known(v_e_647_, 3);
v___x_692_ = lean_apply_1(v_f_646_, v_var_691_);
return v___x_692_;
}
case 9:
{
lean_object* v_args_693_; 
lean_dec(v_f_646_);
v_args_693_ = lean_ctor_get(v_e_647_, 1);
lean_inc_ref(v_args_693_);
lean_dec_ref_known(v_e_647_, 2);
v_args_653_ = v_args_693_;
goto v___jp_652_;
}
case 10:
{
lean_object* v_args_694_; 
lean_dec(v_f_646_);
v_args_694_ = lean_ctor_get(v_e_647_, 1);
lean_inc_ref(v_args_694_);
lean_dec_ref_known(v_e_647_, 2);
v_args_653_ = v_args_694_;
goto v___jp_652_;
}
case 11:
{
lean_object* v_var_695_; lean_object* v___x_696_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_var_695_ = lean_ctor_get(v_e_647_, 1);
lean_inc(v_var_695_);
lean_dec_ref_known(v_e_647_, 2);
v___x_696_ = lean_apply_1(v_f_646_, v_var_695_);
return v___x_696_;
}
case 12:
{
lean_object* v_var_697_; lean_object* v_args_698_; lean_object* v___f_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
lean_inc(v_toPure_650_);
lean_inc(v_toBind_649_);
v_var_697_ = lean_ctor_get(v_e_647_, 0);
lean_inc(v_var_697_);
v_args_698_ = lean_ctor_get(v_e_647_, 2);
lean_inc_ref(v_args_698_);
lean_dec_ref_known(v_e_647_, 3);
v___f_699_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__3), 5, 4);
lean_closure_set(v___f_699_, 0, v_args_698_);
lean_closure_set(v___f_699_, 1, v_toPure_650_);
lean_closure_set(v___f_699_, 2, v_inst_645_);
lean_closure_set(v___f_699_, 3, v___f_651_);
v___x_700_ = lean_apply_1(v_f_646_, v_var_697_);
v___x_701_ = lean_apply_4(v_toBind_649_, lean_box(0), lean_box(0), v___x_700_, v___f_699_);
return v___x_701_;
}
case 13:
{
lean_object* v_fvarId_702_; lean_object* v___x_703_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_fvarId_702_ = lean_ctor_get(v_e_647_, 1);
lean_inc(v_fvarId_702_);
lean_dec_ref_known(v_e_647_, 2);
v___x_703_ = lean_apply_1(v_f_646_, v_fvarId_702_);
return v___x_703_;
}
case 14:
{
lean_object* v_fvarId_704_; lean_object* v___x_705_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_fvarId_704_ = lean_ctor_get(v_e_647_, 0);
lean_inc(v_fvarId_704_);
lean_dec_ref_known(v_e_647_, 1);
v___x_705_ = lean_apply_1(v_f_646_, v_fvarId_704_);
return v___x_705_;
}
case 15:
{
lean_object* v_fvarId_706_; lean_object* v___x_707_; 
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v_fvarId_706_ = lean_ctor_get(v_e_647_, 0);
lean_inc(v_fvarId_706_);
lean_dec_ref_known(v_e_647_, 1);
v___x_707_ = lean_apply_1(v_f_646_, v_fvarId_706_);
return v___x_707_;
}
default: 
{
lean_object* v___x_708_; lean_object* v___x_709_; 
lean_inc(v_toPure_650_);
lean_dec_ref(v___f_651_);
lean_dec(v_e_647_);
lean_dec(v_f_646_);
lean_dec_ref(v_inst_645_);
v___x_708_ = lean_box(0);
v___x_709_ = lean_apply_2(v_toPure_650_, lean_box(0), v___x_708_);
return v___x_709_;
}
}
v___jp_652_:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_654_ = lean_unsigned_to_nat(0u);
v___x_655_ = lean_array_get_size(v_args_653_);
v___x_656_ = lean_box(0);
v___x_657_ = lean_nat_dec_lt(v___x_654_, v___x_655_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; 
lean_inc(v_toPure_650_);
lean_dec_ref(v_args_653_);
lean_dec_ref(v___f_651_);
lean_dec_ref(v_inst_645_);
v___x_658_ = lean_apply_2(v_toPure_650_, lean_box(0), v___x_656_);
return v___x_658_;
}
else
{
size_t v___x_659_; size_t v___x_660_; lean_object* v___x_661_; 
v___x_659_ = ((size_t)0ULL);
v___x_660_ = lean_usize_of_nat(v___x_655_);
v___x_661_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_645_, v___f_651_, v_args_653_, v___x_659_, v___x_660_, v___x_656_);
return v___x_661_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM(lean_object* v_m_710_, uint8_t v_pu_711_, lean_object* v_inst_712_, lean_object* v_f_713_, lean_object* v_e_714_){
_start:
{
lean_object* v___x_715_; 
v___x_715_ = l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg(v_inst_712_, v_f_713_, v_e_714_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___boxed(lean_object* v_m_716_, lean_object* v_pu_717_, lean_object* v_inst_718_, lean_object* v_f_719_, lean_object* v_e_720_){
_start:
{
uint8_t v_pu_boxed_721_; lean_object* v_res_722_; 
v_pu_boxed_721_ = lean_unbox(v_pu_717_);
v_res_722_ = l_Lean_Compiler_LCNF_LetValue_forFVarM(v_m_716_, v_pu_boxed_721_, v_inst_718_, v_f_719_, v_e_720_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__0(uint8_t v_pu_723_, lean_object* v_m_724_, lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg(v_pu_723_, v_inst_726_, v___y_727_, v___y_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__0___boxed(lean_object* v_pu_730_, lean_object* v_m_731_, lean_object* v_inst_732_, lean_object* v_inst_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
uint8_t v_pu_boxed_736_; lean_object* v_res_737_; 
v_pu_boxed_736_ = lean_unbox(v_pu_730_);
v_res_737_ = l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__0(v_pu_boxed_736_, v_m_731_, v_inst_732_, v_inst_733_, v___y_734_, v___y_735_);
lean_dec(v_inst_732_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__1(lean_object* v_m_738_, lean_object* v_inst_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg(v_inst_739_, v___y_740_, v___y_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue(uint8_t v_pu_744_){
_start:
{
lean_object* v___x_745_; lean_object* v___f_746_; lean_object* v___f_747_; lean_object* v___x_748_; 
v___x_745_ = lean_box(v_pu_744_);
v___f_746_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarLetValue___lam__0___boxed), 6, 1);
lean_closure_set(v___f_746_, 0, v___x_745_);
v___f_747_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarLetValue___closed__0));
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v___f_746_);
lean_ctor_set(v___x_748_, 1, v___f_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetValue___boxed(lean_object* v_pu_749_){
_start:
{
uint8_t v_pu_boxed_750_; lean_object* v_res_751_; 
v_pu_boxed_750_ = lean_unbox(v_pu_749_);
v_res_751_ = l_Lean_Compiler_LCNF_instTraverseFVarLetValue(v_pu_boxed_750_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__0(uint8_t v_pu_752_, lean_object* v_decl_753_, lean_object* v_____do__lift_754_, lean_object* v_inst_755_, lean_object* v_____do__lift_756_){
_start:
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_757_ = lean_box(v_pu_752_);
v___x_758_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed), 9, 4);
lean_closure_set(v___x_758_, 0, v___x_757_);
lean_closure_set(v___x_758_, 1, v_decl_753_);
lean_closure_set(v___x_758_, 2, v_____do__lift_754_);
lean_closure_set(v___x_758_, 3, v_____do__lift_756_);
v___x_759_ = lean_apply_2(v_inst_755_, lean_box(0), v___x_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__0___boxed(lean_object* v_pu_760_, lean_object* v_decl_761_, lean_object* v_____do__lift_762_, lean_object* v_inst_763_, lean_object* v_____do__lift_764_){
_start:
{
uint8_t v_pu_boxed_765_; lean_object* v_res_766_; 
v_pu_boxed_765_ = lean_unbox(v_pu_760_);
v_res_766_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__0(v_pu_boxed_765_, v_decl_761_, v_____do__lift_762_, v_inst_763_, v_____do__lift_764_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__1(uint8_t v_pu_767_, lean_object* v_decl_768_, lean_object* v_inst_769_, lean_object* v_inst_770_, lean_object* v_f_771_, lean_object* v_value_772_, lean_object* v_toBind_773_, lean_object* v_____do__lift_774_){
_start:
{
lean_object* v___x_775_; lean_object* v___f_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_775_ = lean_box(v_pu_767_);
v___f_776_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_776_, 0, v___x_775_);
lean_closure_set(v___f_776_, 1, v_decl_768_);
lean_closure_set(v___f_776_, 2, v_____do__lift_774_);
lean_closure_set(v___f_776_, 3, v_inst_769_);
v___x_777_ = l_Lean_Compiler_LCNF_LetValue_mapFVarM___redArg(v_pu_767_, v_inst_770_, v_f_771_, v_value_772_);
v___x_778_ = lean_apply_4(v_toBind_773_, lean_box(0), lean_box(0), v___x_777_, v___f_776_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__1___boxed(lean_object* v_pu_779_, lean_object* v_decl_780_, lean_object* v_inst_781_, lean_object* v_inst_782_, lean_object* v_f_783_, lean_object* v_value_784_, lean_object* v_toBind_785_, lean_object* v_____do__lift_786_){
_start:
{
uint8_t v_pu_boxed_787_; lean_object* v_res_788_; 
v_pu_boxed_787_ = lean_unbox(v_pu_779_);
v_res_788_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__1(v_pu_boxed_787_, v_decl_780_, v_inst_781_, v_inst_782_, v_f_783_, v_value_784_, v_toBind_785_, v_____do__lift_786_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg(uint8_t v_pu_789_, lean_object* v_inst_790_, lean_object* v_inst_791_, lean_object* v_f_792_, lean_object* v_decl_793_){
_start:
{
lean_object* v_toBind_794_; lean_object* v_type_795_; lean_object* v_value_796_; lean_object* v___x_797_; lean_object* v___f_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v_toBind_794_ = lean_ctor_get(v_inst_791_, 1);
lean_inc_n(v_toBind_794_, 2);
v_type_795_ = lean_ctor_get(v_decl_793_, 2);
lean_inc_ref(v_type_795_);
v_value_796_ = lean_ctor_get(v_decl_793_, 3);
lean_inc(v_value_796_);
v___x_797_ = lean_box(v_pu_789_);
lean_inc(v_f_792_);
lean_inc_ref(v_inst_791_);
v___f_798_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_798_, 0, v___x_797_);
lean_closure_set(v___f_798_, 1, v_decl_793_);
lean_closure_set(v___f_798_, 2, v_inst_790_);
lean_closure_set(v___f_798_, 3, v_inst_791_);
lean_closure_set(v___f_798_, 4, v_f_792_);
lean_closure_set(v___f_798_, 5, v_value_796_);
lean_closure_set(v___f_798_, 6, v_toBind_794_);
v___x_799_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_791_, v_f_792_, v_type_795_);
v___x_800_ = lean_apply_4(v_toBind_794_, lean_box(0), lean_box(0), v___x_799_, v___f_798_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg___boxed(lean_object* v_pu_801_, lean_object* v_inst_802_, lean_object* v_inst_803_, lean_object* v_f_804_, lean_object* v_decl_805_){
_start:
{
uint8_t v_pu_boxed_806_; lean_object* v_res_807_; 
v_pu_boxed_806_ = lean_unbox(v_pu_801_);
v_res_807_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg(v_pu_boxed_806_, v_inst_802_, v_inst_803_, v_f_804_, v_decl_805_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM(lean_object* v_m_808_, uint8_t v_pu_809_, lean_object* v_inst_810_, lean_object* v_inst_811_, lean_object* v_f_812_, lean_object* v_decl_813_){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg(v_pu_809_, v_inst_810_, v_inst_811_, v_f_812_, v_decl_813_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_mapFVarM___boxed(lean_object* v_m_815_, lean_object* v_pu_816_, lean_object* v_inst_817_, lean_object* v_inst_818_, lean_object* v_f_819_, lean_object* v_decl_820_){
_start:
{
uint8_t v_pu_boxed_821_; lean_object* v_res_822_; 
v_pu_boxed_821_ = lean_unbox(v_pu_816_);
v_res_822_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM(v_m_815_, v_pu_boxed_821_, v_inst_817_, v_inst_818_, v_f_819_, v_decl_820_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg___lam__0(lean_object* v_inst_823_, lean_object* v_f_824_, lean_object* v_value_825_, lean_object* v_____r_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg(v_inst_823_, v_f_824_, v_value_825_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg(lean_object* v_inst_828_, lean_object* v_f_829_, lean_object* v_decl_830_){
_start:
{
lean_object* v_toBind_831_; lean_object* v_type_832_; lean_object* v_value_833_; lean_object* v___f_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_toBind_831_ = lean_ctor_get(v_inst_828_, 1);
lean_inc(v_toBind_831_);
v_type_832_ = lean_ctor_get(v_decl_830_, 2);
lean_inc_ref(v_type_832_);
v_value_833_ = lean_ctor_get(v_decl_830_, 3);
lean_inc(v_value_833_);
lean_dec_ref(v_decl_830_);
lean_inc(v_f_829_);
lean_inc_ref(v_inst_828_);
v___f_834_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_834_, 0, v_inst_828_);
lean_closure_set(v___f_834_, 1, v_f_829_);
lean_closure_set(v___f_834_, 2, v_value_833_);
v___x_835_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_828_, v_f_829_, v_type_832_);
v___x_836_ = lean_apply_4(v_toBind_831_, lean_box(0), lean_box(0), v___x_835_, v___f_834_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM(lean_object* v_m_837_, uint8_t v_pu_838_, lean_object* v_inst_839_, lean_object* v_f_840_, lean_object* v_decl_841_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg(v_inst_839_, v_f_840_, v_decl_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___boxed(lean_object* v_m_843_, lean_object* v_pu_844_, lean_object* v_inst_845_, lean_object* v_f_846_, lean_object* v_decl_847_){
_start:
{
uint8_t v_pu_boxed_848_; lean_object* v_res_849_; 
v_pu_boxed_848_ = lean_unbox(v_pu_844_);
v_res_849_ = l_Lean_Compiler_LCNF_LetDecl_forFVarM(v_m_843_, v_pu_boxed_848_, v_inst_845_, v_f_846_, v_decl_847_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__0(uint8_t v_pu_850_, lean_object* v_m_851_, lean_object* v_inst_852_, lean_object* v_inst_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
lean_object* v___x_856_; 
v___x_856_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg(v_pu_850_, v_inst_852_, v_inst_853_, v___y_854_, v___y_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__0___boxed(lean_object* v_pu_857_, lean_object* v_m_858_, lean_object* v_inst_859_, lean_object* v_inst_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
uint8_t v_pu_boxed_863_; lean_object* v_res_864_; 
v_pu_boxed_863_ = lean_unbox(v_pu_857_);
v_res_864_ = l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__0(v_pu_boxed_863_, v_m_858_, v_inst_859_, v_inst_860_, v___y_861_, v___y_862_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__1(lean_object* v_m_865_, lean_object* v_inst_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v___x_869_; 
v___x_869_ = l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg(v_inst_866_, v___y_867_, v___y_868_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl(uint8_t v_pu_871_){
_start:
{
lean_object* v___x_872_; lean_object* v___f_873_; lean_object* v___f_874_; lean_object* v___x_875_; 
v___x_872_ = lean_box(v_pu_871_);
v___f_873_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___lam__0___boxed), 6, 1);
lean_closure_set(v___f_873_, 0, v___x_872_);
v___f_874_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___closed__0));
v___x_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_875_, 0, v___f_873_);
lean_ctor_set(v___x_875_, 1, v___f_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarLetDecl___boxed(lean_object* v_pu_876_){
_start:
{
uint8_t v_pu_boxed_877_; lean_object* v_res_878_; 
v_pu_boxed_877_ = lean_unbox(v_pu_876_);
v_res_878_ = l_Lean_Compiler_LCNF_instTraverseFVarLetDecl(v_pu_boxed_877_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___lam__0(uint8_t v_pu_879_, lean_object* v_param_880_, lean_object* v_inst_881_, lean_object* v_____do__lift_882_){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_883_ = lean_box(v_pu_879_);
v___x_884_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed), 8, 3);
lean_closure_set(v___x_884_, 0, v___x_883_);
lean_closure_set(v___x_884_, 1, v_param_880_);
lean_closure_set(v___x_884_, 2, v_____do__lift_882_);
v___x_885_ = lean_apply_2(v_inst_881_, lean_box(0), v___x_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___lam__0___boxed(lean_object* v_pu_886_, lean_object* v_param_887_, lean_object* v_inst_888_, lean_object* v_____do__lift_889_){
_start:
{
uint8_t v_pu_boxed_890_; lean_object* v_res_891_; 
v_pu_boxed_890_ = lean_unbox(v_pu_886_);
v_res_891_ = l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___lam__0(v_pu_boxed_890_, v_param_887_, v_inst_888_, v_____do__lift_889_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg(uint8_t v_pu_892_, lean_object* v_inst_893_, lean_object* v_inst_894_, lean_object* v_f_895_, lean_object* v_param_896_){
_start:
{
lean_object* v_toBind_897_; lean_object* v_type_898_; lean_object* v___x_899_; lean_object* v___f_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v_toBind_897_ = lean_ctor_get(v_inst_894_, 1);
lean_inc(v_toBind_897_);
v_type_898_ = lean_ctor_get(v_param_896_, 2);
lean_inc_ref(v_type_898_);
v___x_899_ = lean_box(v_pu_892_);
v___f_900_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_900_, 0, v___x_899_);
lean_closure_set(v___f_900_, 1, v_param_896_);
lean_closure_set(v___f_900_, 2, v_inst_893_);
v___x_901_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_894_, v_f_895_, v_type_898_);
v___x_902_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_901_, v___f_900_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___redArg___boxed(lean_object* v_pu_903_, lean_object* v_inst_904_, lean_object* v_inst_905_, lean_object* v_f_906_, lean_object* v_param_907_){
_start:
{
uint8_t v_pu_boxed_908_; lean_object* v_res_909_; 
v_pu_boxed_908_ = lean_unbox(v_pu_903_);
v_res_909_ = l_Lean_Compiler_LCNF_Param_mapFVarM___redArg(v_pu_boxed_908_, v_inst_904_, v_inst_905_, v_f_906_, v_param_907_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM(lean_object* v_m_910_, uint8_t v_pu_911_, lean_object* v_inst_912_, lean_object* v_inst_913_, lean_object* v_f_914_, lean_object* v_param_915_){
_start:
{
lean_object* v___x_916_; 
v___x_916_ = l_Lean_Compiler_LCNF_Param_mapFVarM___redArg(v_pu_911_, v_inst_912_, v_inst_913_, v_f_914_, v_param_915_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_mapFVarM___boxed(lean_object* v_m_917_, lean_object* v_pu_918_, lean_object* v_inst_919_, lean_object* v_inst_920_, lean_object* v_f_921_, lean_object* v_param_922_){
_start:
{
uint8_t v_pu_boxed_923_; lean_object* v_res_924_; 
v_pu_boxed_923_ = lean_unbox(v_pu_918_);
v_res_924_ = l_Lean_Compiler_LCNF_Param_mapFVarM(v_m_917_, v_pu_boxed_923_, v_inst_919_, v_inst_920_, v_f_921_, v_param_922_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___redArg(lean_object* v_inst_925_, lean_object* v_f_926_, lean_object* v_param_927_){
_start:
{
lean_object* v_type_928_; lean_object* v___x_929_; 
v_type_928_ = lean_ctor_get(v_param_927_, 2);
lean_inc_ref(v_type_928_);
lean_dec_ref(v_param_927_);
v___x_929_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_925_, v_f_926_, v_type_928_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM(lean_object* v_m_930_, uint8_t v_pu_931_, lean_object* v_inst_932_, lean_object* v_f_933_, lean_object* v_param_934_){
_start:
{
lean_object* v___x_935_; 
v___x_935_ = l_Lean_Compiler_LCNF_Param_forFVarM___redArg(v_inst_932_, v_f_933_, v_param_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___boxed(lean_object* v_m_936_, lean_object* v_pu_937_, lean_object* v_inst_938_, lean_object* v_f_939_, lean_object* v_param_940_){
_start:
{
uint8_t v_pu_boxed_941_; lean_object* v_res_942_; 
v_pu_boxed_941_ = lean_unbox(v_pu_937_);
v_res_942_ = l_Lean_Compiler_LCNF_Param_forFVarM(v_m_936_, v_pu_boxed_941_, v_inst_938_, v_f_939_, v_param_940_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__0(uint8_t v_pu_943_, lean_object* v_m_944_, lean_object* v_inst_945_, lean_object* v_inst_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v___x_949_; 
v___x_949_ = l_Lean_Compiler_LCNF_Param_mapFVarM___redArg(v_pu_943_, v_inst_945_, v_inst_946_, v___y_947_, v___y_948_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__0___boxed(lean_object* v_pu_950_, lean_object* v_m_951_, lean_object* v_inst_952_, lean_object* v_inst_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
uint8_t v_pu_boxed_956_; lean_object* v_res_957_; 
v_pu_boxed_956_ = lean_unbox(v_pu_950_);
v_res_957_ = l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__0(v_pu_boxed_956_, v_m_951_, v_inst_952_, v_inst_953_, v___y_954_, v___y_955_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__1(lean_object* v_m_958_, lean_object* v_inst_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
lean_object* v___x_962_; 
v___x_962_ = l_Lean_Compiler_LCNF_Param_forFVarM___redArg(v_inst_959_, v___y_960_, v___y_961_);
return v___x_962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam(uint8_t v_pu_964_){
_start:
{
lean_object* v___x_965_; lean_object* v___f_966_; lean_object* v___f_967_; lean_object* v___x_968_; 
v___x_965_ = lean_box(v_pu_964_);
v___f_966_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarParam___lam__0___boxed), 6, 1);
lean_closure_set(v___f_966_, 0, v___x_965_);
v___f_967_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarParam___closed__0));
v___x_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_968_, 0, v___f_966_);
lean_ctor_set(v___x_968_, 1, v___f_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarParam___boxed(lean_object* v_pu_969_){
_start:
{
uint8_t v_pu_boxed_970_; lean_object* v_res_971_; 
v_pu_boxed_970_ = lean_unbox(v_pu_969_);
v_res_971_ = l_Lean_Compiler_LCNF_instTraverseFVarParam(v_pu_boxed_970_);
return v_res_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__0(lean_object* v_k_972_, lean_object* v_decl_973_, lean_object* v_toPure_974_, lean_object* v_decl_975_, lean_object* v_c_976_, lean_object* v_____do__lift_977_){
_start:
{
size_t v___x_978_; size_t v___x_979_; uint8_t v___x_980_; 
v___x_978_ = lean_ptr_addr(v_k_972_);
v___x_979_ = lean_ptr_addr(v_____do__lift_977_);
v___x_980_ = lean_usize_dec_eq(v___x_978_, v___x_979_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; lean_object* v___x_982_; 
lean_dec_ref(v_c_976_);
v___x_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_981_, 0, v_decl_973_);
lean_ctor_set(v___x_981_, 1, v_____do__lift_977_);
v___x_982_ = lean_apply_2(v_toPure_974_, lean_box(0), v___x_981_);
return v___x_982_;
}
else
{
size_t v___x_983_; size_t v___x_984_; uint8_t v___x_985_; 
v___x_983_ = lean_ptr_addr(v_decl_975_);
v___x_984_ = lean_ptr_addr(v_decl_973_);
v___x_985_ = lean_usize_dec_eq(v___x_983_, v___x_984_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; lean_object* v___x_987_; 
lean_dec_ref(v_c_976_);
v___x_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_986_, 0, v_decl_973_);
lean_ctor_set(v___x_986_, 1, v_____do__lift_977_);
v___x_987_ = lean_apply_2(v_toPure_974_, lean_box(0), v___x_986_);
return v___x_987_;
}
else
{
lean_object* v___x_988_; 
lean_dec_ref(v_____do__lift_977_);
lean_dec_ref(v_decl_973_);
v___x_988_ = lean_apply_2(v_toPure_974_, lean_box(0), v_c_976_);
return v___x_988_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__0___boxed(lean_object* v_k_989_, lean_object* v_decl_990_, lean_object* v_toPure_991_, lean_object* v_decl_992_, lean_object* v_c_993_, lean_object* v_____do__lift_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__0(v_k_989_, v_decl_990_, v_toPure_991_, v_decl_992_, v_c_993_, v_____do__lift_994_);
lean_dec_ref(v_decl_992_);
lean_dec_ref(v_k_989_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__35(lean_object* v_results_996_, lean_object* v_fn_997_, lean_object* v_____do__lift_998_, lean_object* v_toPure_999_, lean_object* v_____do__lift_1000_){
_start:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1001_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v___x_1001_, 0, v_results_996_);
lean_ctor_set(v___x_1001_, 1, v_fn_997_);
lean_ctor_set(v___x_1001_, 2, v_____do__lift_998_);
lean_ctor_set(v___x_1001_, 3, v_____do__lift_1000_);
v___x_1002_ = lean_apply_2(v_toPure_999_, lean_box(0), v___x_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__17(lean_object* v_fvarId_1003_, lean_object* v_____do__lift_1004_, lean_object* v_i_1005_, lean_object* v_____do__lift_1006_, lean_object* v_toPure_1007_, lean_object* v_y_1008_, lean_object* v_k_1009_, lean_object* v_c_1010_, lean_object* v_____do__lift_1011_){
_start:
{
size_t v___x_1012_; size_t v___x_1013_; uint8_t v___x_1014_; 
v___x_1012_ = lean_ptr_addr(v_fvarId_1003_);
v___x_1013_ = lean_ptr_addr(v_____do__lift_1004_);
v___x_1014_ = lean_usize_dec_eq(v___x_1012_, v___x_1013_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
lean_dec_ref(v_c_1010_);
v___x_1015_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v___x_1015_, 0, v_____do__lift_1004_);
lean_ctor_set(v___x_1015_, 1, v_i_1005_);
lean_ctor_set(v___x_1015_, 2, v_____do__lift_1006_);
lean_ctor_set(v___x_1015_, 3, v_____do__lift_1011_);
v___x_1016_ = lean_apply_2(v_toPure_1007_, lean_box(0), v___x_1015_);
return v___x_1016_;
}
else
{
uint8_t v___x_1017_; 
v___x_1017_ = lean_nat_dec_eq(v_i_1005_, v_i_1005_);
if (v___x_1017_ == 0)
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
lean_dec_ref(v_c_1010_);
v___x_1018_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v___x_1018_, 0, v_____do__lift_1004_);
lean_ctor_set(v___x_1018_, 1, v_i_1005_);
lean_ctor_set(v___x_1018_, 2, v_____do__lift_1006_);
lean_ctor_set(v___x_1018_, 3, v_____do__lift_1011_);
v___x_1019_ = lean_apply_2(v_toPure_1007_, lean_box(0), v___x_1018_);
return v___x_1019_;
}
else
{
size_t v___x_1020_; size_t v___x_1021_; uint8_t v___x_1022_; 
v___x_1020_ = lean_ptr_addr(v_y_1008_);
v___x_1021_ = lean_ptr_addr(v_____do__lift_1006_);
v___x_1022_ = lean_usize_dec_eq(v___x_1020_, v___x_1021_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
lean_dec_ref(v_c_1010_);
v___x_1023_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v___x_1023_, 0, v_____do__lift_1004_);
lean_ctor_set(v___x_1023_, 1, v_i_1005_);
lean_ctor_set(v___x_1023_, 2, v_____do__lift_1006_);
lean_ctor_set(v___x_1023_, 3, v_____do__lift_1011_);
v___x_1024_ = lean_apply_2(v_toPure_1007_, lean_box(0), v___x_1023_);
return v___x_1024_;
}
else
{
size_t v___x_1025_; size_t v___x_1026_; uint8_t v___x_1027_; 
v___x_1025_ = lean_ptr_addr(v_k_1009_);
v___x_1026_ = lean_ptr_addr(v_____do__lift_1011_);
v___x_1027_ = lean_usize_dec_eq(v___x_1025_, v___x_1026_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
lean_dec_ref(v_c_1010_);
v___x_1028_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v___x_1028_, 0, v_____do__lift_1004_);
lean_ctor_set(v___x_1028_, 1, v_i_1005_);
lean_ctor_set(v___x_1028_, 2, v_____do__lift_1006_);
lean_ctor_set(v___x_1028_, 3, v_____do__lift_1011_);
v___x_1029_ = lean_apply_2(v_toPure_1007_, lean_box(0), v___x_1028_);
return v___x_1029_;
}
else
{
lean_object* v___x_1030_; 
lean_dec_ref(v_____do__lift_1011_);
lean_dec(v_____do__lift_1006_);
lean_dec(v_i_1005_);
lean_dec(v_____do__lift_1004_);
v___x_1030_ = lean_apply_2(v_toPure_1007_, lean_box(0), v_c_1010_);
return v___x_1030_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__17___boxed(lean_object* v_fvarId_1031_, lean_object* v_____do__lift_1032_, lean_object* v_i_1033_, lean_object* v_____do__lift_1034_, lean_object* v_toPure_1035_, lean_object* v_y_1036_, lean_object* v_k_1037_, lean_object* v_c_1038_, lean_object* v_____do__lift_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__17(v_fvarId_1031_, v_____do__lift_1032_, v_i_1033_, v_____do__lift_1034_, v_toPure_1035_, v_y_1036_, v_k_1037_, v_c_1038_, v_____do__lift_1039_);
lean_dec_ref(v_k_1037_);
lean_dec(v_y_1036_);
lean_dec(v_fvarId_1031_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__15(lean_object* v_fvarId_1041_, lean_object* v_toPure_1042_, lean_object* v_c_1043_, lean_object* v_____do__lift_1044_){
_start:
{
uint8_t v___x_1045_; 
v___x_1045_ = l_Lean_instBEqFVarId_beq(v_fvarId_1041_, v_____do__lift_1044_);
if (v___x_1045_ == 0)
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
lean_dec_ref(v_c_1043_);
v___x_1046_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1046_, 0, v_____do__lift_1044_);
v___x_1047_ = lean_apply_2(v_toPure_1042_, lean_box(0), v___x_1046_);
return v___x_1047_;
}
else
{
lean_object* v___x_1048_; 
lean_dec(v_____do__lift_1044_);
v___x_1048_ = lean_apply_2(v_toPure_1042_, lean_box(0), v_c_1043_);
return v___x_1048_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__15___boxed(lean_object* v_fvarId_1049_, lean_object* v_toPure_1050_, lean_object* v_c_1051_, lean_object* v_____do__lift_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__15(v_fvarId_1049_, v_toPure_1050_, v_c_1051_, v_____do__lift_1052_);
lean_dec(v_fvarId_1049_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__27(lean_object* v_fvarId_1054_, lean_object* v_____do__lift_1055_, lean_object* v_cidx_1056_, lean_object* v_toPure_1057_, lean_object* v_k_1058_, lean_object* v_c_1059_, lean_object* v_____do__lift_1060_){
_start:
{
size_t v___x_1061_; size_t v___x_1062_; uint8_t v___x_1063_; 
v___x_1061_ = lean_ptr_addr(v_fvarId_1054_);
v___x_1062_ = lean_ptr_addr(v_____do__lift_1055_);
v___x_1063_ = lean_usize_dec_eq(v___x_1061_, v___x_1062_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
lean_dec_ref(v_c_1059_);
v___x_1064_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1064_, 0, v_____do__lift_1055_);
lean_ctor_set(v___x_1064_, 1, v_cidx_1056_);
lean_ctor_set(v___x_1064_, 2, v_____do__lift_1060_);
v___x_1065_ = lean_apply_2(v_toPure_1057_, lean_box(0), v___x_1064_);
return v___x_1065_;
}
else
{
uint8_t v___x_1066_; 
v___x_1066_ = lean_nat_dec_eq(v_cidx_1056_, v_cidx_1056_);
if (v___x_1066_ == 0)
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
lean_dec_ref(v_c_1059_);
v___x_1067_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1067_, 0, v_____do__lift_1055_);
lean_ctor_set(v___x_1067_, 1, v_cidx_1056_);
lean_ctor_set(v___x_1067_, 2, v_____do__lift_1060_);
v___x_1068_ = lean_apply_2(v_toPure_1057_, lean_box(0), v___x_1067_);
return v___x_1068_;
}
else
{
size_t v___x_1069_; size_t v___x_1070_; uint8_t v___x_1071_; 
v___x_1069_ = lean_ptr_addr(v_k_1058_);
v___x_1070_ = lean_ptr_addr(v_____do__lift_1060_);
v___x_1071_ = lean_usize_dec_eq(v___x_1069_, v___x_1070_);
if (v___x_1071_ == 0)
{
lean_object* v___x_1072_; lean_object* v___x_1073_; 
lean_dec_ref(v_c_1059_);
v___x_1072_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1072_, 0, v_____do__lift_1055_);
lean_ctor_set(v___x_1072_, 1, v_cidx_1056_);
lean_ctor_set(v___x_1072_, 2, v_____do__lift_1060_);
v___x_1073_ = lean_apply_2(v_toPure_1057_, lean_box(0), v___x_1072_);
return v___x_1073_;
}
else
{
lean_object* v___x_1074_; 
lean_dec_ref(v_____do__lift_1060_);
lean_dec(v_cidx_1056_);
lean_dec(v_____do__lift_1055_);
v___x_1074_ = lean_apply_2(v_toPure_1057_, lean_box(0), v_c_1059_);
return v___x_1074_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__27___boxed(lean_object* v_fvarId_1075_, lean_object* v_____do__lift_1076_, lean_object* v_cidx_1077_, lean_object* v_toPure_1078_, lean_object* v_k_1079_, lean_object* v_c_1080_, lean_object* v_____do__lift_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__27(v_fvarId_1075_, v_____do__lift_1076_, v_cidx_1077_, v_toPure_1078_, v_k_1079_, v_c_1080_, v_____do__lift_1081_);
lean_dec_ref(v_k_1079_);
lean_dec(v_fvarId_1075_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__37(lean_object* v_toPure_1083_, lean_object* v_____do__lift_1084_){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v___x_1085_, 0, v_____do__lift_1084_);
v___x_1086_ = lean_apply_2(v_toPure_1083_, lean_box(0), v___x_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__29(lean_object* v_fvarId_1087_, lean_object* v_____do__lift_1088_, lean_object* v_n_1089_, uint8_t v_check_1090_, uint8_t v_persistent_1091_, lean_object* v_toPure_1092_, lean_object* v_k_1093_, lean_object* v_c_1094_, lean_object* v_____do__lift_1095_){
_start:
{
size_t v___x_1096_; size_t v___x_1097_; uint8_t v___x_1098_; 
v___x_1096_ = lean_ptr_addr(v_fvarId_1087_);
v___x_1097_ = lean_ptr_addr(v_____do__lift_1088_);
v___x_1098_ = lean_usize_dec_eq(v___x_1096_, v___x_1097_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
lean_dec_ref(v_c_1094_);
v___x_1099_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_1099_, 0, v_____do__lift_1088_);
lean_ctor_set(v___x_1099_, 1, v_n_1089_);
lean_ctor_set(v___x_1099_, 2, v_____do__lift_1095_);
lean_ctor_set_uint8(v___x_1099_, sizeof(void*)*3, v_check_1090_);
lean_ctor_set_uint8(v___x_1099_, sizeof(void*)*3 + 1, v_persistent_1091_);
v___x_1100_ = lean_apply_2(v_toPure_1092_, lean_box(0), v___x_1099_);
return v___x_1100_;
}
else
{
uint8_t v___x_1101_; 
v___x_1101_ = lean_nat_dec_eq(v_n_1089_, v_n_1089_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
lean_dec_ref(v_c_1094_);
v___x_1102_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_1102_, 0, v_____do__lift_1088_);
lean_ctor_set(v___x_1102_, 1, v_n_1089_);
lean_ctor_set(v___x_1102_, 2, v_____do__lift_1095_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*3, v_check_1090_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*3 + 1, v_persistent_1091_);
v___x_1103_ = lean_apply_2(v_toPure_1092_, lean_box(0), v___x_1102_);
return v___x_1103_;
}
else
{
size_t v___x_1104_; size_t v___x_1105_; uint8_t v___x_1106_; 
v___x_1104_ = lean_ptr_addr(v_k_1093_);
v___x_1105_ = lean_ptr_addr(v_____do__lift_1095_);
v___x_1106_ = lean_usize_dec_eq(v___x_1104_, v___x_1105_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
lean_dec_ref(v_c_1094_);
v___x_1107_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_1107_, 0, v_____do__lift_1088_);
lean_ctor_set(v___x_1107_, 1, v_n_1089_);
lean_ctor_set(v___x_1107_, 2, v_____do__lift_1095_);
lean_ctor_set_uint8(v___x_1107_, sizeof(void*)*3, v_check_1090_);
lean_ctor_set_uint8(v___x_1107_, sizeof(void*)*3 + 1, v_persistent_1091_);
v___x_1108_ = lean_apply_2(v_toPure_1092_, lean_box(0), v___x_1107_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; 
lean_dec_ref(v_____do__lift_1095_);
lean_dec(v_n_1089_);
lean_dec(v_____do__lift_1088_);
v___x_1109_ = lean_apply_2(v_toPure_1092_, lean_box(0), v_c_1094_);
return v___x_1109_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__29___boxed(lean_object* v_fvarId_1110_, lean_object* v_____do__lift_1111_, lean_object* v_n_1112_, lean_object* v_check_1113_, lean_object* v_persistent_1114_, lean_object* v_toPure_1115_, lean_object* v_k_1116_, lean_object* v_c_1117_, lean_object* v_____do__lift_1118_){
_start:
{
uint8_t v_check_2079__boxed_1119_; uint8_t v_persistent_2080__boxed_1120_; lean_object* v_res_1121_; 
v_check_2079__boxed_1119_ = lean_unbox(v_check_1113_);
v_persistent_2080__boxed_1120_ = lean_unbox(v_persistent_1114_);
v_res_1121_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__29(v_fvarId_1110_, v_____do__lift_1111_, v_n_1112_, v_check_2079__boxed_1119_, v_persistent_2080__boxed_1120_, v_toPure_1115_, v_k_1116_, v_c_1117_, v_____do__lift_1118_);
lean_dec_ref(v_k_1116_);
lean_dec(v_fvarId_1110_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__23(lean_object* v_fvarId_1122_, lean_object* v_____do__lift_1123_, lean_object* v_i_1124_, lean_object* v_offset_1125_, lean_object* v_____do__lift_1126_, lean_object* v_____do__lift_1127_, lean_object* v_toPure_1128_, lean_object* v_y_1129_, lean_object* v_ty_1130_, lean_object* v_k_1131_, lean_object* v_c_1132_, lean_object* v_____do__lift_1133_){
_start:
{
size_t v___x_1134_; size_t v___x_1135_; uint8_t v___x_1136_; 
v___x_1134_ = lean_ptr_addr(v_fvarId_1122_);
v___x_1135_ = lean_ptr_addr(v_____do__lift_1123_);
v___x_1136_ = lean_usize_dec_eq(v___x_1134_, v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
lean_dec_ref(v_c_1132_);
v___x_1137_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1137_, 0, v_____do__lift_1123_);
lean_ctor_set(v___x_1137_, 1, v_i_1124_);
lean_ctor_set(v___x_1137_, 2, v_offset_1125_);
lean_ctor_set(v___x_1137_, 3, v_____do__lift_1126_);
lean_ctor_set(v___x_1137_, 4, v_____do__lift_1127_);
lean_ctor_set(v___x_1137_, 5, v_____do__lift_1133_);
v___x_1138_ = lean_apply_2(v_toPure_1128_, lean_box(0), v___x_1137_);
return v___x_1138_;
}
else
{
uint8_t v___x_1139_; 
v___x_1139_ = lean_nat_dec_eq(v_i_1124_, v_i_1124_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1140_; lean_object* v___x_1141_; 
lean_dec_ref(v_c_1132_);
v___x_1140_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1140_, 0, v_____do__lift_1123_);
lean_ctor_set(v___x_1140_, 1, v_i_1124_);
lean_ctor_set(v___x_1140_, 2, v_offset_1125_);
lean_ctor_set(v___x_1140_, 3, v_____do__lift_1126_);
lean_ctor_set(v___x_1140_, 4, v_____do__lift_1127_);
lean_ctor_set(v___x_1140_, 5, v_____do__lift_1133_);
v___x_1141_ = lean_apply_2(v_toPure_1128_, lean_box(0), v___x_1140_);
return v___x_1141_;
}
else
{
uint8_t v___x_1142_; 
v___x_1142_ = lean_nat_dec_eq(v_offset_1125_, v_offset_1125_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
lean_dec_ref(v_c_1132_);
v___x_1143_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1143_, 0, v_____do__lift_1123_);
lean_ctor_set(v___x_1143_, 1, v_i_1124_);
lean_ctor_set(v___x_1143_, 2, v_offset_1125_);
lean_ctor_set(v___x_1143_, 3, v_____do__lift_1126_);
lean_ctor_set(v___x_1143_, 4, v_____do__lift_1127_);
lean_ctor_set(v___x_1143_, 5, v_____do__lift_1133_);
v___x_1144_ = lean_apply_2(v_toPure_1128_, lean_box(0), v___x_1143_);
return v___x_1144_;
}
else
{
size_t v___x_1145_; size_t v___x_1146_; uint8_t v___x_1147_; 
v___x_1145_ = lean_ptr_addr(v_y_1129_);
v___x_1146_ = lean_ptr_addr(v_____do__lift_1126_);
v___x_1147_ = lean_usize_dec_eq(v___x_1145_, v___x_1146_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
lean_dec_ref(v_c_1132_);
v___x_1148_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1148_, 0, v_____do__lift_1123_);
lean_ctor_set(v___x_1148_, 1, v_i_1124_);
lean_ctor_set(v___x_1148_, 2, v_offset_1125_);
lean_ctor_set(v___x_1148_, 3, v_____do__lift_1126_);
lean_ctor_set(v___x_1148_, 4, v_____do__lift_1127_);
lean_ctor_set(v___x_1148_, 5, v_____do__lift_1133_);
v___x_1149_ = lean_apply_2(v_toPure_1128_, lean_box(0), v___x_1148_);
return v___x_1149_;
}
else
{
size_t v___x_1150_; size_t v___x_1151_; uint8_t v___x_1152_; 
v___x_1150_ = lean_ptr_addr(v_ty_1130_);
v___x_1151_ = lean_ptr_addr(v_____do__lift_1127_);
v___x_1152_ = lean_usize_dec_eq(v___x_1150_, v___x_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
lean_dec_ref(v_c_1132_);
v___x_1153_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1153_, 0, v_____do__lift_1123_);
lean_ctor_set(v___x_1153_, 1, v_i_1124_);
lean_ctor_set(v___x_1153_, 2, v_offset_1125_);
lean_ctor_set(v___x_1153_, 3, v_____do__lift_1126_);
lean_ctor_set(v___x_1153_, 4, v_____do__lift_1127_);
lean_ctor_set(v___x_1153_, 5, v_____do__lift_1133_);
v___x_1154_ = lean_apply_2(v_toPure_1128_, lean_box(0), v___x_1153_);
return v___x_1154_;
}
else
{
size_t v___x_1155_; size_t v___x_1156_; uint8_t v___x_1157_; 
v___x_1155_ = lean_ptr_addr(v_k_1131_);
v___x_1156_ = lean_ptr_addr(v_____do__lift_1133_);
v___x_1157_ = lean_usize_dec_eq(v___x_1155_, v___x_1156_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
lean_dec_ref(v_c_1132_);
v___x_1158_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v___x_1158_, 0, v_____do__lift_1123_);
lean_ctor_set(v___x_1158_, 1, v_i_1124_);
lean_ctor_set(v___x_1158_, 2, v_offset_1125_);
lean_ctor_set(v___x_1158_, 3, v_____do__lift_1126_);
lean_ctor_set(v___x_1158_, 4, v_____do__lift_1127_);
lean_ctor_set(v___x_1158_, 5, v_____do__lift_1133_);
v___x_1159_ = lean_apply_2(v_toPure_1128_, lean_box(0), v___x_1158_);
return v___x_1159_;
}
else
{
lean_object* v___x_1160_; 
lean_dec_ref(v_____do__lift_1133_);
lean_dec_ref(v_____do__lift_1127_);
lean_dec(v_____do__lift_1126_);
lean_dec(v_offset_1125_);
lean_dec(v_i_1124_);
lean_dec(v_____do__lift_1123_);
v___x_1160_ = lean_apply_2(v_toPure_1128_, lean_box(0), v_c_1132_);
return v___x_1160_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__23___boxed(lean_object* v_fvarId_1161_, lean_object* v_____do__lift_1162_, lean_object* v_i_1163_, lean_object* v_offset_1164_, lean_object* v_____do__lift_1165_, lean_object* v_____do__lift_1166_, lean_object* v_toPure_1167_, lean_object* v_y_1168_, lean_object* v_ty_1169_, lean_object* v_k_1170_, lean_object* v_c_1171_, lean_object* v_____do__lift_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__23(v_fvarId_1161_, v_____do__lift_1162_, v_i_1163_, v_offset_1164_, v_____do__lift_1165_, v_____do__lift_1166_, v_toPure_1167_, v_y_1168_, v_ty_1169_, v_k_1170_, v_c_1171_, v_____do__lift_1172_);
lean_dec_ref(v_k_1170_);
lean_dec_ref(v_ty_1169_);
lean_dec(v_y_1168_);
lean_dec(v_fvarId_1161_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__4(uint8_t v_pu_1174_, lean_object* v_decl_1175_, lean_object* v_____do__lift_1176_, lean_object* v_params_1177_, lean_object* v_inst_1178_, lean_object* v_toBind_1179_, lean_object* v___f_1180_, lean_object* v_____do__lift_1181_){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1182_ = lean_box(v_pu_1174_);
v___x_1183_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed), 10, 5);
lean_closure_set(v___x_1183_, 0, v___x_1182_);
lean_closure_set(v___x_1183_, 1, v_decl_1175_);
lean_closure_set(v___x_1183_, 2, v_____do__lift_1176_);
lean_closure_set(v___x_1183_, 3, v_params_1177_);
lean_closure_set(v___x_1183_, 4, v_____do__lift_1181_);
v___x_1184_ = lean_apply_2(v_inst_1178_, lean_box(0), v___x_1183_);
v___x_1185_ = lean_apply_4(v_toBind_1179_, lean_box(0), lean_box(0), v___x_1184_, v___f_1180_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__4___boxed(lean_object* v_pu_1186_, lean_object* v_decl_1187_, lean_object* v_____do__lift_1188_, lean_object* v_params_1189_, lean_object* v_inst_1190_, lean_object* v_toBind_1191_, lean_object* v___f_1192_, lean_object* v_____do__lift_1193_){
_start:
{
uint8_t v_pu_boxed_1194_; lean_object* v_res_1195_; 
v_pu_boxed_1194_ = lean_unbox(v_pu_1186_);
v_res_1195_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__4(v_pu_boxed_1194_, v_decl_1187_, v_____do__lift_1188_, v_params_1189_, v_inst_1190_, v_toBind_1191_, v___f_1192_, v_____do__lift_1193_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__12(lean_object* v_fvarId_1196_, lean_object* v_____do__lift_1197_, lean_object* v_toPure_1198_, lean_object* v_args_1199_, lean_object* v_c_1200_, lean_object* v_____do__lift_1201_){
_start:
{
uint8_t v___x_1202_; 
v___x_1202_ = l_Lean_instBEqFVarId_beq(v_fvarId_1196_, v_____do__lift_1197_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1203_; lean_object* v___x_1204_; 
lean_dec_ref(v_c_1200_);
v___x_1203_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1203_, 0, v_____do__lift_1197_);
lean_ctor_set(v___x_1203_, 1, v_____do__lift_1201_);
v___x_1204_ = lean_apply_2(v_toPure_1198_, lean_box(0), v___x_1203_);
return v___x_1204_;
}
else
{
size_t v___x_1205_; size_t v___x_1206_; uint8_t v___x_1207_; 
v___x_1205_ = lean_ptr_addr(v_args_1199_);
v___x_1206_ = lean_ptr_addr(v_____do__lift_1201_);
v___x_1207_ = lean_usize_dec_eq(v___x_1205_, v___x_1206_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
lean_dec_ref(v_c_1200_);
v___x_1208_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1208_, 0, v_____do__lift_1197_);
lean_ctor_set(v___x_1208_, 1, v_____do__lift_1201_);
v___x_1209_ = lean_apply_2(v_toPure_1198_, lean_box(0), v___x_1208_);
return v___x_1209_;
}
else
{
lean_object* v___x_1210_; 
lean_dec_ref(v_____do__lift_1201_);
lean_dec(v_____do__lift_1197_);
v___x_1210_ = lean_apply_2(v_toPure_1198_, lean_box(0), v_c_1200_);
return v___x_1210_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__12___boxed(lean_object* v_fvarId_1211_, lean_object* v_____do__lift_1212_, lean_object* v_toPure_1213_, lean_object* v_args_1214_, lean_object* v_c_1215_, lean_object* v_____do__lift_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__12(v_fvarId_1211_, v_____do__lift_1212_, v_toPure_1213_, v_args_1214_, v_c_1215_, v_____do__lift_1216_);
lean_dec_ref(v_args_1214_);
lean_dec(v_fvarId_1211_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__9(lean_object* v_fvarId_1218_, lean_object* v_toPure_1219_, lean_object* v_args_1220_, lean_object* v_c_1221_, uint8_t v_pu_1222_, lean_object* v_inst_1223_, lean_object* v_inst_1224_, lean_object* v_f_1225_, lean_object* v_toBind_1226_, lean_object* v_____do__lift_1227_){
_start:
{
lean_object* v___f_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; size_t v_sz_1231_; size_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
lean_inc_ref(v_args_1220_);
v___f_1228_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__12___boxed), 6, 5);
lean_closure_set(v___f_1228_, 0, v_fvarId_1218_);
lean_closure_set(v___f_1228_, 1, v_____do__lift_1227_);
lean_closure_set(v___f_1228_, 2, v_toPure_1219_);
lean_closure_set(v___f_1228_, 3, v_args_1220_);
lean_closure_set(v___f_1228_, 4, v_c_1221_);
v___x_1229_ = lean_box(v_pu_1222_);
lean_inc_ref(v_inst_1224_);
v___x_1230_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Arg_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_1230_, 0, lean_box(0));
lean_closure_set(v___x_1230_, 1, v___x_1229_);
lean_closure_set(v___x_1230_, 2, v_inst_1223_);
lean_closure_set(v___x_1230_, 3, v_inst_1224_);
lean_closure_set(v___x_1230_, 4, v_f_1225_);
v_sz_1231_ = lean_array_size(v_args_1220_);
v___x_1232_ = ((size_t)0ULL);
v___x_1233_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1224_, v___x_1230_, v_sz_1231_, v___x_1232_, v_args_1220_);
v___x_1234_ = lean_apply_4(v_toBind_1226_, lean_box(0), lean_box(0), v___x_1233_, v___f_1228_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__9___boxed(lean_object* v_fvarId_1235_, lean_object* v_toPure_1236_, lean_object* v_args_1237_, lean_object* v_c_1238_, lean_object* v_pu_1239_, lean_object* v_inst_1240_, lean_object* v_inst_1241_, lean_object* v_f_1242_, lean_object* v_toBind_1243_, lean_object* v_____do__lift_1244_){
_start:
{
uint8_t v_pu_boxed_1245_; lean_object* v_res_1246_; 
v_pu_boxed_1245_ = lean_unbox(v_pu_1239_);
v_res_1246_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__9(v_fvarId_1235_, v_toPure_1236_, v_args_1237_, v_c_1238_, v_pu_boxed_1245_, v_inst_1240_, v_inst_1241_, v_f_1242_, v_toBind_1243_, v_____do__lift_1244_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__11(lean_object* v_typeName_1247_, lean_object* v_____do__lift_1248_, lean_object* v_____do__lift_1249_, lean_object* v_toPure_1250_, lean_object* v_alts_1251_, lean_object* v_resultType_1252_, lean_object* v_discr_1253_, lean_object* v_c_1254_, lean_object* v_____do__lift_1255_){
_start:
{
size_t v___x_1260_; size_t v___x_1261_; uint8_t v___x_1262_; 
v___x_1260_ = lean_ptr_addr(v_alts_1251_);
v___x_1261_ = lean_ptr_addr(v_____do__lift_1255_);
v___x_1262_ = lean_usize_dec_eq(v___x_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
lean_dec_ref(v_c_1254_);
goto v___jp_1256_;
}
else
{
size_t v___x_1263_; size_t v___x_1264_; uint8_t v___x_1265_; 
v___x_1263_ = lean_ptr_addr(v_resultType_1252_);
v___x_1264_ = lean_ptr_addr(v_____do__lift_1248_);
v___x_1265_ = lean_usize_dec_eq(v___x_1263_, v___x_1264_);
if (v___x_1265_ == 0)
{
lean_dec_ref(v_c_1254_);
goto v___jp_1256_;
}
else
{
uint8_t v___x_1266_; 
v___x_1266_ = l_Lean_instBEqFVarId_beq(v_discr_1253_, v_____do__lift_1249_);
if (v___x_1266_ == 0)
{
lean_dec_ref(v_c_1254_);
goto v___jp_1256_;
}
else
{
lean_object* v___x_1267_; 
lean_dec_ref(v_____do__lift_1255_);
lean_dec(v_____do__lift_1249_);
lean_dec_ref(v_____do__lift_1248_);
lean_dec(v_typeName_1247_);
v___x_1267_ = lean_apply_2(v_toPure_1250_, lean_box(0), v_c_1254_);
return v___x_1267_;
}
}
}
v___jp_1256_:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1257_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1257_, 0, v_typeName_1247_);
lean_ctor_set(v___x_1257_, 1, v_____do__lift_1248_);
lean_ctor_set(v___x_1257_, 2, v_____do__lift_1249_);
lean_ctor_set(v___x_1257_, 3, v_____do__lift_1255_);
v___x_1258_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1257_);
v___x_1259_ = lean_apply_2(v_toPure_1250_, lean_box(0), v___x_1258_);
return v___x_1259_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__11___boxed(lean_object* v_typeName_1268_, lean_object* v_____do__lift_1269_, lean_object* v_____do__lift_1270_, lean_object* v_toPure_1271_, lean_object* v_alts_1272_, lean_object* v_resultType_1273_, lean_object* v_discr_1274_, lean_object* v_c_1275_, lean_object* v_____do__lift_1276_){
_start:
{
lean_object* v_res_1277_; 
v_res_1277_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__11(v_typeName_1268_, v_____do__lift_1269_, v_____do__lift_1270_, v_toPure_1271_, v_alts_1272_, v_resultType_1273_, v_discr_1274_, v_c_1275_, v_____do__lift_1276_);
lean_dec(v_discr_1274_);
lean_dec_ref(v_resultType_1273_);
lean_dec_ref(v_alts_1272_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__13(lean_object* v_typeName_1278_, lean_object* v_____do__lift_1279_, lean_object* v_toPure_1280_, lean_object* v_alts_1281_, lean_object* v_resultType_1282_, lean_object* v_discr_1283_, lean_object* v_c_1284_, lean_object* v_inst_1285_, lean_object* v___f_1286_, lean_object* v_toBind_1287_, lean_object* v_____do__lift_1288_){
_start:
{
lean_object* v___f_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
lean_inc_ref(v_alts_1281_);
v___f_1289_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__11___boxed), 9, 8);
lean_closure_set(v___f_1289_, 0, v_typeName_1278_);
lean_closure_set(v___f_1289_, 1, v_____do__lift_1279_);
lean_closure_set(v___f_1289_, 2, v_____do__lift_1288_);
lean_closure_set(v___f_1289_, 3, v_toPure_1280_);
lean_closure_set(v___f_1289_, 4, v_alts_1281_);
lean_closure_set(v___f_1289_, 5, v_resultType_1282_);
lean_closure_set(v___f_1289_, 6, v_discr_1283_);
lean_closure_set(v___f_1289_, 7, v_c_1284_);
v___x_1290_ = lean_unsigned_to_nat(0u);
v___x_1291_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go(lean_box(0), lean_box(0), v_inst_1285_, v___f_1286_, v___x_1290_, v_alts_1281_);
v___x_1292_ = lean_apply_4(v_toBind_1287_, lean_box(0), lean_box(0), v___x_1291_, v___f_1289_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__14(lean_object* v_typeName_1293_, lean_object* v_toPure_1294_, lean_object* v_alts_1295_, lean_object* v_resultType_1296_, lean_object* v_discr_1297_, lean_object* v_c_1298_, lean_object* v_inst_1299_, lean_object* v___f_1300_, lean_object* v_toBind_1301_, lean_object* v_f_1302_, lean_object* v_____do__lift_1303_){
_start:
{
lean_object* v___f_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
lean_inc(v_toBind_1301_);
lean_inc(v_discr_1297_);
v___f_1304_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__13), 11, 10);
lean_closure_set(v___f_1304_, 0, v_typeName_1293_);
lean_closure_set(v___f_1304_, 1, v_____do__lift_1303_);
lean_closure_set(v___f_1304_, 2, v_toPure_1294_);
lean_closure_set(v___f_1304_, 3, v_alts_1295_);
lean_closure_set(v___f_1304_, 4, v_resultType_1296_);
lean_closure_set(v___f_1304_, 5, v_discr_1297_);
lean_closure_set(v___f_1304_, 6, v_c_1298_);
lean_closure_set(v___f_1304_, 7, v_inst_1299_);
lean_closure_set(v___f_1304_, 8, v___f_1300_);
lean_closure_set(v___f_1304_, 9, v_toBind_1301_);
v___x_1305_ = lean_apply_1(v_f_1302_, v_discr_1297_);
v___x_1306_ = lean_apply_4(v_toBind_1301_, lean_box(0), lean_box(0), v___x_1305_, v___f_1304_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__31(lean_object* v_fvarId_1307_, lean_object* v_____do__lift_1308_, lean_object* v_n_1309_, uint8_t v_check_1310_, uint8_t v_persistent_1311_, lean_object* v_objs_x3f_1312_, lean_object* v_toPure_1313_, lean_object* v_k_1314_, lean_object* v_c_1315_, lean_object* v_____do__lift_1316_){
_start:
{
size_t v___x_1317_; size_t v___x_1318_; uint8_t v___x_1319_; 
v___x_1317_ = lean_ptr_addr(v_fvarId_1307_);
v___x_1318_ = lean_ptr_addr(v_____do__lift_1308_);
v___x_1319_ = lean_usize_dec_eq(v___x_1317_, v___x_1318_);
if (v___x_1319_ == 0)
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
lean_dec_ref(v_c_1315_);
v___x_1320_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_1320_, 0, v_____do__lift_1308_);
lean_ctor_set(v___x_1320_, 1, v_n_1309_);
lean_ctor_set(v___x_1320_, 2, v_objs_x3f_1312_);
lean_ctor_set(v___x_1320_, 3, v_____do__lift_1316_);
lean_ctor_set_uint8(v___x_1320_, sizeof(void*)*4, v_check_1310_);
lean_ctor_set_uint8(v___x_1320_, sizeof(void*)*4 + 1, v_persistent_1311_);
v___x_1321_ = lean_apply_2(v_toPure_1313_, lean_box(0), v___x_1320_);
return v___x_1321_;
}
else
{
uint8_t v___x_1322_; 
v___x_1322_ = lean_nat_dec_eq(v_n_1309_, v_n_1309_);
if (v___x_1322_ == 0)
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
lean_dec_ref(v_c_1315_);
v___x_1323_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_1323_, 0, v_____do__lift_1308_);
lean_ctor_set(v___x_1323_, 1, v_n_1309_);
lean_ctor_set(v___x_1323_, 2, v_objs_x3f_1312_);
lean_ctor_set(v___x_1323_, 3, v_____do__lift_1316_);
lean_ctor_set_uint8(v___x_1323_, sizeof(void*)*4, v_check_1310_);
lean_ctor_set_uint8(v___x_1323_, sizeof(void*)*4 + 1, v_persistent_1311_);
v___x_1324_ = lean_apply_2(v_toPure_1313_, lean_box(0), v___x_1323_);
return v___x_1324_;
}
else
{
size_t v___x_1325_; size_t v___x_1326_; uint8_t v___x_1327_; 
v___x_1325_ = lean_ptr_addr(v_objs_x3f_1312_);
v___x_1326_ = lean_ptr_addr(v_objs_x3f_1312_);
v___x_1327_ = lean_usize_dec_eq(v___x_1325_, v___x_1326_);
if (v___x_1327_ == 0)
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
lean_dec_ref(v_c_1315_);
v___x_1328_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_1328_, 0, v_____do__lift_1308_);
lean_ctor_set(v___x_1328_, 1, v_n_1309_);
lean_ctor_set(v___x_1328_, 2, v_objs_x3f_1312_);
lean_ctor_set(v___x_1328_, 3, v_____do__lift_1316_);
lean_ctor_set_uint8(v___x_1328_, sizeof(void*)*4, v_check_1310_);
lean_ctor_set_uint8(v___x_1328_, sizeof(void*)*4 + 1, v_persistent_1311_);
v___x_1329_ = lean_apply_2(v_toPure_1313_, lean_box(0), v___x_1328_);
return v___x_1329_;
}
else
{
size_t v___x_1330_; size_t v___x_1331_; uint8_t v___x_1332_; 
v___x_1330_ = lean_ptr_addr(v_k_1314_);
v___x_1331_ = lean_ptr_addr(v_____do__lift_1316_);
v___x_1332_ = lean_usize_dec_eq(v___x_1330_, v___x_1331_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
lean_dec_ref(v_c_1315_);
v___x_1333_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_1333_, 0, v_____do__lift_1308_);
lean_ctor_set(v___x_1333_, 1, v_n_1309_);
lean_ctor_set(v___x_1333_, 2, v_objs_x3f_1312_);
lean_ctor_set(v___x_1333_, 3, v_____do__lift_1316_);
lean_ctor_set_uint8(v___x_1333_, sizeof(void*)*4, v_check_1310_);
lean_ctor_set_uint8(v___x_1333_, sizeof(void*)*4 + 1, v_persistent_1311_);
v___x_1334_ = lean_apply_2(v_toPure_1313_, lean_box(0), v___x_1333_);
return v___x_1334_;
}
else
{
lean_object* v___x_1335_; 
lean_dec_ref(v_____do__lift_1316_);
lean_dec(v_objs_x3f_1312_);
lean_dec(v_n_1309_);
lean_dec(v_____do__lift_1308_);
v___x_1335_ = lean_apply_2(v_toPure_1313_, lean_box(0), v_c_1315_);
return v___x_1335_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__31___boxed(lean_object* v_fvarId_1336_, lean_object* v_____do__lift_1337_, lean_object* v_n_1338_, lean_object* v_check_1339_, lean_object* v_persistent_1340_, lean_object* v_objs_x3f_1341_, lean_object* v_toPure_1342_, lean_object* v_k_1343_, lean_object* v_c_1344_, lean_object* v_____do__lift_1345_){
_start:
{
uint8_t v_check_2381__boxed_1346_; uint8_t v_persistent_2382__boxed_1347_; lean_object* v_res_1348_; 
v_check_2381__boxed_1346_ = lean_unbox(v_check_1339_);
v_persistent_2382__boxed_1347_ = lean_unbox(v_persistent_1340_);
v_res_1348_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__31(v_fvarId_1336_, v_____do__lift_1337_, v_n_1338_, v_check_2381__boxed_1346_, v_persistent_2382__boxed_1347_, v_objs_x3f_1341_, v_toPure_1342_, v_k_1343_, v_c_1344_, v_____do__lift_1345_);
lean_dec_ref(v_k_1343_);
lean_dec(v_fvarId_1336_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__7(lean_object* v_k_1349_, lean_object* v_decl_1350_, lean_object* v_toPure_1351_, lean_object* v_decl_1352_, lean_object* v_c_1353_, lean_object* v_____do__lift_1354_){
_start:
{
size_t v___x_1355_; size_t v___x_1356_; uint8_t v___x_1357_; 
v___x_1355_ = lean_ptr_addr(v_k_1349_);
v___x_1356_ = lean_ptr_addr(v_____do__lift_1354_);
v___x_1357_ = lean_usize_dec_eq(v___x_1355_, v___x_1356_);
if (v___x_1357_ == 0)
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
lean_dec_ref(v_c_1353_);
v___x_1358_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1358_, 0, v_decl_1350_);
lean_ctor_set(v___x_1358_, 1, v_____do__lift_1354_);
v___x_1359_ = lean_apply_2(v_toPure_1351_, lean_box(0), v___x_1358_);
return v___x_1359_;
}
else
{
size_t v___x_1360_; size_t v___x_1361_; uint8_t v___x_1362_; 
v___x_1360_ = lean_ptr_addr(v_decl_1352_);
v___x_1361_ = lean_ptr_addr(v_decl_1350_);
v___x_1362_ = lean_usize_dec_eq(v___x_1360_, v___x_1361_);
if (v___x_1362_ == 0)
{
lean_object* v___x_1363_; lean_object* v___x_1364_; 
lean_dec_ref(v_c_1353_);
v___x_1363_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1363_, 0, v_decl_1350_);
lean_ctor_set(v___x_1363_, 1, v_____do__lift_1354_);
v___x_1364_ = lean_apply_2(v_toPure_1351_, lean_box(0), v___x_1363_);
return v___x_1364_;
}
else
{
lean_object* v___x_1365_; 
lean_dec_ref(v_____do__lift_1354_);
lean_dec_ref(v_decl_1350_);
v___x_1365_ = lean_apply_2(v_toPure_1351_, lean_box(0), v_c_1353_);
return v___x_1365_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__7___boxed(lean_object* v_k_1366_, lean_object* v_decl_1367_, lean_object* v_toPure_1368_, lean_object* v_decl_1369_, lean_object* v_c_1370_, lean_object* v_____do__lift_1371_){
_start:
{
lean_object* v_res_1372_; 
v_res_1372_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__7(v_k_1366_, v_decl_1367_, v_toPure_1368_, v_decl_1369_, v_c_1370_, v_____do__lift_1371_);
lean_dec_ref(v_decl_1369_);
lean_dec_ref(v_k_1366_);
return v_res_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__2(lean_object* v_k_1373_, lean_object* v_decl_1374_, lean_object* v_toPure_1375_, lean_object* v_decl_1376_, lean_object* v_c_1377_, lean_object* v_____do__lift_1378_){
_start:
{
size_t v___x_1379_; size_t v___x_1380_; uint8_t v___x_1381_; 
v___x_1379_ = lean_ptr_addr(v_k_1373_);
v___x_1380_ = lean_ptr_addr(v_____do__lift_1378_);
v___x_1381_ = lean_usize_dec_eq(v___x_1379_, v___x_1380_);
if (v___x_1381_ == 0)
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
lean_dec_ref(v_c_1377_);
v___x_1382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1382_, 0, v_decl_1374_);
lean_ctor_set(v___x_1382_, 1, v_____do__lift_1378_);
v___x_1383_ = lean_apply_2(v_toPure_1375_, lean_box(0), v___x_1382_);
return v___x_1383_;
}
else
{
size_t v___x_1384_; size_t v___x_1385_; uint8_t v___x_1386_; 
v___x_1384_ = lean_ptr_addr(v_decl_1376_);
v___x_1385_ = lean_ptr_addr(v_decl_1374_);
v___x_1386_ = lean_usize_dec_eq(v___x_1384_, v___x_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
lean_dec_ref(v_c_1377_);
v___x_1387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1387_, 0, v_decl_1374_);
lean_ctor_set(v___x_1387_, 1, v_____do__lift_1378_);
v___x_1388_ = lean_apply_2(v_toPure_1375_, lean_box(0), v___x_1387_);
return v___x_1388_;
}
else
{
lean_object* v___x_1389_; 
lean_dec_ref(v_____do__lift_1378_);
lean_dec_ref(v_decl_1374_);
v___x_1389_ = lean_apply_2(v_toPure_1375_, lean_box(0), v_c_1377_);
return v___x_1389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__2___boxed(lean_object* v_k_1390_, lean_object* v_decl_1391_, lean_object* v_toPure_1392_, lean_object* v_decl_1393_, lean_object* v_c_1394_, lean_object* v_____do__lift_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__2(v_k_1390_, v_decl_1391_, v_toPure_1392_, v_decl_1393_, v_c_1394_, v_____do__lift_1395_);
lean_dec_ref(v_decl_1393_);
lean_dec_ref(v_k_1390_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__20(lean_object* v_fvarId_1397_, lean_object* v_____do__lift_1398_, lean_object* v_i_1399_, lean_object* v_____do__lift_1400_, lean_object* v_toPure_1401_, lean_object* v_y_1402_, lean_object* v_k_1403_, lean_object* v_c_1404_, lean_object* v_____do__lift_1405_){
_start:
{
size_t v___x_1406_; size_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1406_ = lean_ptr_addr(v_fvarId_1397_);
v___x_1407_ = lean_ptr_addr(v_____do__lift_1398_);
v___x_1408_ = lean_usize_dec_eq(v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
lean_dec_ref(v_c_1404_);
v___x_1409_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1409_, 0, v_____do__lift_1398_);
lean_ctor_set(v___x_1409_, 1, v_i_1399_);
lean_ctor_set(v___x_1409_, 2, v_____do__lift_1400_);
lean_ctor_set(v___x_1409_, 3, v_____do__lift_1405_);
v___x_1410_ = lean_apply_2(v_toPure_1401_, lean_box(0), v___x_1409_);
return v___x_1410_;
}
else
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_nat_dec_eq(v_i_1399_, v_i_1399_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
lean_dec_ref(v_c_1404_);
v___x_1412_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1412_, 0, v_____do__lift_1398_);
lean_ctor_set(v___x_1412_, 1, v_i_1399_);
lean_ctor_set(v___x_1412_, 2, v_____do__lift_1400_);
lean_ctor_set(v___x_1412_, 3, v_____do__lift_1405_);
v___x_1413_ = lean_apply_2(v_toPure_1401_, lean_box(0), v___x_1412_);
return v___x_1413_;
}
else
{
size_t v___x_1414_; size_t v___x_1415_; uint8_t v___x_1416_; 
v___x_1414_ = lean_ptr_addr(v_y_1402_);
v___x_1415_ = lean_ptr_addr(v_____do__lift_1400_);
v___x_1416_ = lean_usize_dec_eq(v___x_1414_, v___x_1415_);
if (v___x_1416_ == 0)
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
lean_dec_ref(v_c_1404_);
v___x_1417_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1417_, 0, v_____do__lift_1398_);
lean_ctor_set(v___x_1417_, 1, v_i_1399_);
lean_ctor_set(v___x_1417_, 2, v_____do__lift_1400_);
lean_ctor_set(v___x_1417_, 3, v_____do__lift_1405_);
v___x_1418_ = lean_apply_2(v_toPure_1401_, lean_box(0), v___x_1417_);
return v___x_1418_;
}
else
{
size_t v___x_1419_; size_t v___x_1420_; uint8_t v___x_1421_; 
v___x_1419_ = lean_ptr_addr(v_k_1403_);
v___x_1420_ = lean_ptr_addr(v_____do__lift_1405_);
v___x_1421_ = lean_usize_dec_eq(v___x_1419_, v___x_1420_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; lean_object* v___x_1423_; 
lean_dec_ref(v_c_1404_);
v___x_1422_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v___x_1422_, 0, v_____do__lift_1398_);
lean_ctor_set(v___x_1422_, 1, v_i_1399_);
lean_ctor_set(v___x_1422_, 2, v_____do__lift_1400_);
lean_ctor_set(v___x_1422_, 3, v_____do__lift_1405_);
v___x_1423_ = lean_apply_2(v_toPure_1401_, lean_box(0), v___x_1422_);
return v___x_1423_;
}
else
{
lean_object* v___x_1424_; 
lean_dec_ref(v_____do__lift_1405_);
lean_dec(v_____do__lift_1400_);
lean_dec(v_i_1399_);
lean_dec(v_____do__lift_1398_);
v___x_1424_ = lean_apply_2(v_toPure_1401_, lean_box(0), v_c_1404_);
return v___x_1424_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__20___boxed(lean_object* v_fvarId_1425_, lean_object* v_____do__lift_1426_, lean_object* v_i_1427_, lean_object* v_____do__lift_1428_, lean_object* v_toPure_1429_, lean_object* v_y_1430_, lean_object* v_k_1431_, lean_object* v_c_1432_, lean_object* v_____do__lift_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__20(v_fvarId_1425_, v_____do__lift_1426_, v_i_1427_, v_____do__lift_1428_, v_toPure_1429_, v_y_1430_, v_k_1431_, v_c_1432_, v_____do__lift_1433_);
lean_dec_ref(v_k_1431_);
lean_dec(v_y_1430_);
lean_dec(v_fvarId_1425_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__33(lean_object* v_fvarId_1435_, lean_object* v_____do__lift_1436_, lean_object* v_toPure_1437_, lean_object* v_k_1438_, lean_object* v_c_1439_, lean_object* v_____do__lift_1440_){
_start:
{
size_t v___x_1441_; size_t v___x_1442_; uint8_t v___x_1443_; 
v___x_1441_ = lean_ptr_addr(v_fvarId_1435_);
v___x_1442_ = lean_ptr_addr(v_____do__lift_1436_);
v___x_1443_ = lean_usize_dec_eq(v___x_1441_, v___x_1442_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
lean_dec_ref(v_c_1439_);
v___x_1444_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1444_, 0, v_____do__lift_1436_);
lean_ctor_set(v___x_1444_, 1, v_____do__lift_1440_);
v___x_1445_ = lean_apply_2(v_toPure_1437_, lean_box(0), v___x_1444_);
return v___x_1445_;
}
else
{
size_t v___x_1446_; size_t v___x_1447_; uint8_t v___x_1448_; 
v___x_1446_ = lean_ptr_addr(v_k_1438_);
v___x_1447_ = lean_ptr_addr(v_____do__lift_1440_);
v___x_1448_ = lean_usize_dec_eq(v___x_1446_, v___x_1447_);
if (v___x_1448_ == 0)
{
lean_object* v___x_1449_; lean_object* v___x_1450_; 
lean_dec_ref(v_c_1439_);
v___x_1449_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1449_, 0, v_____do__lift_1436_);
lean_ctor_set(v___x_1449_, 1, v_____do__lift_1440_);
v___x_1450_ = lean_apply_2(v_toPure_1437_, lean_box(0), v___x_1449_);
return v___x_1450_;
}
else
{
lean_object* v___x_1451_; 
lean_dec_ref(v_____do__lift_1440_);
lean_dec(v_____do__lift_1436_);
v___x_1451_ = lean_apply_2(v_toPure_1437_, lean_box(0), v_c_1439_);
return v___x_1451_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__33___boxed(lean_object* v_fvarId_1452_, lean_object* v_____do__lift_1453_, lean_object* v_toPure_1454_, lean_object* v_k_1455_, lean_object* v_c_1456_, lean_object* v_____do__lift_1457_){
_start:
{
lean_object* v_res_1458_; 
v_res_1458_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__33(v_fvarId_1452_, v_____do__lift_1453_, v_toPure_1454_, v_k_1455_, v_c_1456_, v_____do__lift_1457_);
lean_dec_ref(v_k_1455_);
lean_dec(v_fvarId_1452_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__16(lean_object* v_type_1459_, lean_object* v_toPure_1460_, lean_object* v_c_1461_, lean_object* v_____do__lift_1462_){
_start:
{
size_t v___x_1463_; size_t v___x_1464_; uint8_t v___x_1465_; 
v___x_1463_ = lean_ptr_addr(v_type_1459_);
v___x_1464_ = lean_ptr_addr(v_____do__lift_1462_);
v___x_1465_ = lean_usize_dec_eq(v___x_1463_, v___x_1464_);
if (v___x_1465_ == 0)
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
lean_dec_ref(v_c_1461_);
v___x_1466_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1466_, 0, v_____do__lift_1462_);
v___x_1467_ = lean_apply_2(v_toPure_1460_, lean_box(0), v___x_1466_);
return v___x_1467_;
}
else
{
lean_object* v___x_1468_; 
lean_dec_ref(v_____do__lift_1462_);
v___x_1468_ = lean_apply_2(v_toPure_1460_, lean_box(0), v_c_1461_);
return v___x_1468_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__16___boxed(lean_object* v_type_1469_, lean_object* v_toPure_1470_, lean_object* v_c_1471_, lean_object* v_____do__lift_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__16(v_type_1469_, v_toPure_1470_, v_c_1471_, v_____do__lift_1472_);
lean_dec_ref(v_type_1469_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__1(lean_object* v_k_1474_, lean_object* v_toPure_1475_, lean_object* v_decl_1476_, lean_object* v_c_1477_, uint8_t v_pu_1478_, lean_object* v_inst_1479_, lean_object* v_inst_1480_, lean_object* v_f_1481_, lean_object* v_toBind_1482_, lean_object* v_decl_1483_){
_start:
{
lean_object* v___f_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
lean_inc_ref(v_k_1474_);
v___f_1484_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1484_, 0, v_k_1474_);
lean_closure_set(v___f_1484_, 1, v_decl_1483_);
lean_closure_set(v___f_1484_, 2, v_toPure_1475_);
lean_closure_set(v___f_1484_, 3, v_decl_1476_);
lean_closure_set(v___f_1484_, 4, v_c_1477_);
v___x_1485_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1478_, v_inst_1479_, v_inst_1480_, v_f_1481_, v_k_1474_);
v___x_1486_ = lean_apply_4(v_toBind_1482_, lean_box(0), lean_box(0), v___x_1485_, v___f_1484_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__1___boxed(lean_object* v_k_1487_, lean_object* v_toPure_1488_, lean_object* v_decl_1489_, lean_object* v_c_1490_, lean_object* v_pu_1491_, lean_object* v_inst_1492_, lean_object* v_inst_1493_, lean_object* v_f_1494_, lean_object* v_toBind_1495_, lean_object* v_decl_1496_){
_start:
{
uint8_t v_pu_boxed_1497_; lean_object* v_res_1498_; 
v_pu_boxed_1497_ = lean_unbox(v_pu_1491_);
v_res_1498_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__1(v_k_1487_, v_toPure_1488_, v_decl_1489_, v_c_1490_, v_pu_boxed_1497_, v_inst_1492_, v_inst_1493_, v_f_1494_, v_toBind_1495_, v_decl_1496_);
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__3(lean_object* v_k_1499_, lean_object* v_toPure_1500_, lean_object* v_decl_1501_, lean_object* v_c_1502_, uint8_t v_pu_1503_, lean_object* v_inst_1504_, lean_object* v_inst_1505_, lean_object* v_f_1506_, lean_object* v_toBind_1507_, lean_object* v_decl_1508_){
_start:
{
lean_object* v___f_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
lean_inc_ref(v_k_1499_);
v___f_1509_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_1509_, 0, v_k_1499_);
lean_closure_set(v___f_1509_, 1, v_decl_1508_);
lean_closure_set(v___f_1509_, 2, v_toPure_1500_);
lean_closure_set(v___f_1509_, 3, v_decl_1501_);
lean_closure_set(v___f_1509_, 4, v_c_1502_);
v___x_1510_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1503_, v_inst_1504_, v_inst_1505_, v_f_1506_, v_k_1499_);
v___x_1511_ = lean_apply_4(v_toBind_1507_, lean_box(0), lean_box(0), v___x_1510_, v___f_1509_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__3___boxed(lean_object* v_k_1512_, lean_object* v_toPure_1513_, lean_object* v_decl_1514_, lean_object* v_c_1515_, lean_object* v_pu_1516_, lean_object* v_inst_1517_, lean_object* v_inst_1518_, lean_object* v_f_1519_, lean_object* v_toBind_1520_, lean_object* v_decl_1521_){
_start:
{
uint8_t v_pu_boxed_1522_; lean_object* v_res_1523_; 
v_pu_boxed_1522_ = lean_unbox(v_pu_1516_);
v_res_1523_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__3(v_k_1512_, v_toPure_1513_, v_decl_1514_, v_c_1515_, v_pu_boxed_1522_, v_inst_1517_, v_inst_1518_, v_f_1519_, v_toBind_1520_, v_decl_1521_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__5(uint8_t v_pu_1524_, lean_object* v_decl_1525_, lean_object* v_params_1526_, lean_object* v_inst_1527_, lean_object* v_toBind_1528_, lean_object* v___f_1529_, lean_object* v_inst_1530_, lean_object* v_f_1531_, lean_object* v_value_1532_, lean_object* v_____do__lift_1533_){
_start:
{
lean_object* v___x_1534_; lean_object* v___f_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1534_ = lean_box(v_pu_1524_);
lean_inc(v_toBind_1528_);
lean_inc(v_inst_1527_);
v___f_1535_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__4___boxed), 8, 7);
lean_closure_set(v___f_1535_, 0, v___x_1534_);
lean_closure_set(v___f_1535_, 1, v_decl_1525_);
lean_closure_set(v___f_1535_, 2, v_____do__lift_1533_);
lean_closure_set(v___f_1535_, 3, v_params_1526_);
lean_closure_set(v___f_1535_, 4, v_inst_1527_);
lean_closure_set(v___f_1535_, 5, v_toBind_1528_);
lean_closure_set(v___f_1535_, 6, v___f_1529_);
v___x_1536_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1524_, v_inst_1527_, v_inst_1530_, v_f_1531_, v_value_1532_);
v___x_1537_ = lean_apply_4(v_toBind_1528_, lean_box(0), lean_box(0), v___x_1536_, v___f_1535_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__5___boxed(lean_object* v_pu_1538_, lean_object* v_decl_1539_, lean_object* v_params_1540_, lean_object* v_inst_1541_, lean_object* v_toBind_1542_, lean_object* v___f_1543_, lean_object* v_inst_1544_, lean_object* v_f_1545_, lean_object* v_value_1546_, lean_object* v_____do__lift_1547_){
_start:
{
uint8_t v_pu_boxed_1548_; lean_object* v_res_1549_; 
v_pu_boxed_1548_ = lean_unbox(v_pu_1538_);
v_res_1549_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__5(v_pu_boxed_1548_, v_decl_1539_, v_params_1540_, v_inst_1541_, v_toBind_1542_, v___f_1543_, v_inst_1544_, v_f_1545_, v_value_1546_, v_____do__lift_1547_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__6(uint8_t v_pu_1550_, lean_object* v_decl_1551_, lean_object* v_inst_1552_, lean_object* v_toBind_1553_, lean_object* v___f_1554_, lean_object* v_inst_1555_, lean_object* v_f_1556_, lean_object* v_value_1557_, lean_object* v_type_1558_, lean_object* v_params_1559_){
_start:
{
lean_object* v___x_1560_; lean_object* v___f_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1560_ = lean_box(v_pu_1550_);
lean_inc(v_f_1556_);
lean_inc_ref(v_inst_1555_);
lean_inc(v_toBind_1553_);
v___f_1561_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__5___boxed), 10, 9);
lean_closure_set(v___f_1561_, 0, v___x_1560_);
lean_closure_set(v___f_1561_, 1, v_decl_1551_);
lean_closure_set(v___f_1561_, 2, v_params_1559_);
lean_closure_set(v___f_1561_, 3, v_inst_1552_);
lean_closure_set(v___f_1561_, 4, v_toBind_1553_);
lean_closure_set(v___f_1561_, 5, v___f_1554_);
lean_closure_set(v___f_1561_, 6, v_inst_1555_);
lean_closure_set(v___f_1561_, 7, v_f_1556_);
lean_closure_set(v___f_1561_, 8, v_value_1557_);
v___x_1562_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_1555_, v_f_1556_, v_type_1558_);
v___x_1563_ = lean_apply_4(v_toBind_1553_, lean_box(0), lean_box(0), v___x_1562_, v___f_1561_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__6___boxed(lean_object* v_pu_1564_, lean_object* v_decl_1565_, lean_object* v_inst_1566_, lean_object* v_toBind_1567_, lean_object* v___f_1568_, lean_object* v_inst_1569_, lean_object* v_f_1570_, lean_object* v_value_1571_, lean_object* v_type_1572_, lean_object* v_params_1573_){
_start:
{
uint8_t v_pu_boxed_1574_; lean_object* v_res_1575_; 
v_pu_boxed_1574_ = lean_unbox(v_pu_1564_);
v_res_1575_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__6(v_pu_boxed_1574_, v_decl_1565_, v_inst_1566_, v_toBind_1567_, v___f_1568_, v_inst_1569_, v_f_1570_, v_value_1571_, v_type_1572_, v_params_1573_);
return v_res_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__8(lean_object* v_k_1576_, lean_object* v_toPure_1577_, lean_object* v_decl_1578_, lean_object* v_c_1579_, uint8_t v_pu_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_f_1583_, lean_object* v_toBind_1584_, lean_object* v_decl_1585_){
_start:
{
lean_object* v___f_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
lean_inc_ref(v_k_1576_);
v___f_1586_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_1586_, 0, v_k_1576_);
lean_closure_set(v___f_1586_, 1, v_decl_1585_);
lean_closure_set(v___f_1586_, 2, v_toPure_1577_);
lean_closure_set(v___f_1586_, 3, v_decl_1578_);
lean_closure_set(v___f_1586_, 4, v_c_1579_);
v___x_1587_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1580_, v_inst_1581_, v_inst_1582_, v_f_1583_, v_k_1576_);
v___x_1588_ = lean_apply_4(v_toBind_1584_, lean_box(0), lean_box(0), v___x_1587_, v___f_1586_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__8___boxed(lean_object* v_k_1589_, lean_object* v_toPure_1590_, lean_object* v_decl_1591_, lean_object* v_c_1592_, lean_object* v_pu_1593_, lean_object* v_inst_1594_, lean_object* v_inst_1595_, lean_object* v_f_1596_, lean_object* v_toBind_1597_, lean_object* v_decl_1598_){
_start:
{
uint8_t v_pu_boxed_1599_; lean_object* v_res_1600_; 
v_pu_boxed_1599_ = lean_unbox(v_pu_1593_);
v_res_1600_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__8(v_k_1589_, v_toPure_1590_, v_decl_1591_, v_c_1592_, v_pu_boxed_1599_, v_inst_1594_, v_inst_1595_, v_f_1596_, v_toBind_1597_, v_decl_1598_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__10___boxed(lean_object* v_pu_1601_, lean_object* v_inst_1602_, lean_object* v_inst_1603_, lean_object* v_f_1604_, lean_object* v_x_1605_){
_start:
{
uint8_t v_pu_boxed_1606_; lean_object* v_res_1607_; 
v_pu_boxed_1606_ = lean_unbox(v_pu_1601_);
v_res_1607_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__10(v_pu_boxed_1606_, v_inst_1602_, v_inst_1603_, v_f_1604_, v_x_1605_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__18(lean_object* v_fvarId_1608_, lean_object* v_____do__lift_1609_, lean_object* v_i_1610_, lean_object* v_toPure_1611_, lean_object* v_y_1612_, lean_object* v_k_1613_, lean_object* v_c_1614_, uint8_t v_pu_1615_, lean_object* v_inst_1616_, lean_object* v_inst_1617_, lean_object* v_f_1618_, lean_object* v_toBind_1619_, lean_object* v_____do__lift_1620_){
_start:
{
lean_object* v___f_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
lean_inc_ref(v_k_1613_);
v___f_1621_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__17___boxed), 9, 8);
lean_closure_set(v___f_1621_, 0, v_fvarId_1608_);
lean_closure_set(v___f_1621_, 1, v_____do__lift_1609_);
lean_closure_set(v___f_1621_, 2, v_i_1610_);
lean_closure_set(v___f_1621_, 3, v_____do__lift_1620_);
lean_closure_set(v___f_1621_, 4, v_toPure_1611_);
lean_closure_set(v___f_1621_, 5, v_y_1612_);
lean_closure_set(v___f_1621_, 6, v_k_1613_);
lean_closure_set(v___f_1621_, 7, v_c_1614_);
v___x_1622_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1615_, v_inst_1616_, v_inst_1617_, v_f_1618_, v_k_1613_);
v___x_1623_ = lean_apply_4(v_toBind_1619_, lean_box(0), lean_box(0), v___x_1622_, v___f_1621_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__18___boxed(lean_object* v_fvarId_1624_, lean_object* v_____do__lift_1625_, lean_object* v_i_1626_, lean_object* v_toPure_1627_, lean_object* v_y_1628_, lean_object* v_k_1629_, lean_object* v_c_1630_, lean_object* v_pu_1631_, lean_object* v_inst_1632_, lean_object* v_inst_1633_, lean_object* v_f_1634_, lean_object* v_toBind_1635_, lean_object* v_____do__lift_1636_){
_start:
{
uint8_t v_pu_boxed_1637_; lean_object* v_res_1638_; 
v_pu_boxed_1637_ = lean_unbox(v_pu_1631_);
v_res_1638_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__18(v_fvarId_1624_, v_____do__lift_1625_, v_i_1626_, v_toPure_1627_, v_y_1628_, v_k_1629_, v_c_1630_, v_pu_boxed_1637_, v_inst_1632_, v_inst_1633_, v_f_1634_, v_toBind_1635_, v_____do__lift_1636_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__19(lean_object* v_fvarId_1639_, lean_object* v_i_1640_, lean_object* v_toPure_1641_, lean_object* v_y_1642_, lean_object* v_k_1643_, lean_object* v_c_1644_, uint8_t v_pu_1645_, lean_object* v_inst_1646_, lean_object* v_inst_1647_, lean_object* v_f_1648_, lean_object* v_toBind_1649_, lean_object* v_____do__lift_1650_){
_start:
{
lean_object* v___x_1651_; lean_object* v___f_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1651_ = lean_box(v_pu_1645_);
lean_inc(v_toBind_1649_);
lean_inc(v_f_1648_);
lean_inc_ref(v_inst_1647_);
lean_inc(v_y_1642_);
v___f_1652_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__18___boxed), 13, 12);
lean_closure_set(v___f_1652_, 0, v_fvarId_1639_);
lean_closure_set(v___f_1652_, 1, v_____do__lift_1650_);
lean_closure_set(v___f_1652_, 2, v_i_1640_);
lean_closure_set(v___f_1652_, 3, v_toPure_1641_);
lean_closure_set(v___f_1652_, 4, v_y_1642_);
lean_closure_set(v___f_1652_, 5, v_k_1643_);
lean_closure_set(v___f_1652_, 6, v_c_1644_);
lean_closure_set(v___f_1652_, 7, v___x_1651_);
lean_closure_set(v___f_1652_, 8, v_inst_1646_);
lean_closure_set(v___f_1652_, 9, v_inst_1647_);
lean_closure_set(v___f_1652_, 10, v_f_1648_);
lean_closure_set(v___f_1652_, 11, v_toBind_1649_);
v___x_1653_ = l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(v_pu_1645_, v_inst_1647_, v_f_1648_, v_y_1642_);
v___x_1654_ = lean_apply_4(v_toBind_1649_, lean_box(0), lean_box(0), v___x_1653_, v___f_1652_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__19___boxed(lean_object* v_fvarId_1655_, lean_object* v_i_1656_, lean_object* v_toPure_1657_, lean_object* v_y_1658_, lean_object* v_k_1659_, lean_object* v_c_1660_, lean_object* v_pu_1661_, lean_object* v_inst_1662_, lean_object* v_inst_1663_, lean_object* v_f_1664_, lean_object* v_toBind_1665_, lean_object* v_____do__lift_1666_){
_start:
{
uint8_t v_pu_boxed_1667_; lean_object* v_res_1668_; 
v_pu_boxed_1667_ = lean_unbox(v_pu_1661_);
v_res_1668_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__19(v_fvarId_1655_, v_i_1656_, v_toPure_1657_, v_y_1658_, v_k_1659_, v_c_1660_, v_pu_boxed_1667_, v_inst_1662_, v_inst_1663_, v_f_1664_, v_toBind_1665_, v_____do__lift_1666_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__21(lean_object* v_fvarId_1669_, lean_object* v_____do__lift_1670_, lean_object* v_i_1671_, lean_object* v_toPure_1672_, lean_object* v_y_1673_, lean_object* v_k_1674_, lean_object* v_c_1675_, uint8_t v_pu_1676_, lean_object* v_inst_1677_, lean_object* v_inst_1678_, lean_object* v_f_1679_, lean_object* v_toBind_1680_, lean_object* v_____do__lift_1681_){
_start:
{
lean_object* v___f_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
lean_inc_ref(v_k_1674_);
v___f_1682_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__20___boxed), 9, 8);
lean_closure_set(v___f_1682_, 0, v_fvarId_1669_);
lean_closure_set(v___f_1682_, 1, v_____do__lift_1670_);
lean_closure_set(v___f_1682_, 2, v_i_1671_);
lean_closure_set(v___f_1682_, 3, v_____do__lift_1681_);
lean_closure_set(v___f_1682_, 4, v_toPure_1672_);
lean_closure_set(v___f_1682_, 5, v_y_1673_);
lean_closure_set(v___f_1682_, 6, v_k_1674_);
lean_closure_set(v___f_1682_, 7, v_c_1675_);
v___x_1683_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1676_, v_inst_1677_, v_inst_1678_, v_f_1679_, v_k_1674_);
v___x_1684_ = lean_apply_4(v_toBind_1680_, lean_box(0), lean_box(0), v___x_1683_, v___f_1682_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__21___boxed(lean_object* v_fvarId_1685_, lean_object* v_____do__lift_1686_, lean_object* v_i_1687_, lean_object* v_toPure_1688_, lean_object* v_y_1689_, lean_object* v_k_1690_, lean_object* v_c_1691_, lean_object* v_pu_1692_, lean_object* v_inst_1693_, lean_object* v_inst_1694_, lean_object* v_f_1695_, lean_object* v_toBind_1696_, lean_object* v_____do__lift_1697_){
_start:
{
uint8_t v_pu_boxed_1698_; lean_object* v_res_1699_; 
v_pu_boxed_1698_ = lean_unbox(v_pu_1692_);
v_res_1699_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__21(v_fvarId_1685_, v_____do__lift_1686_, v_i_1687_, v_toPure_1688_, v_y_1689_, v_k_1690_, v_c_1691_, v_pu_boxed_1698_, v_inst_1693_, v_inst_1694_, v_f_1695_, v_toBind_1696_, v_____do__lift_1697_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__22(lean_object* v_fvarId_1700_, lean_object* v_i_1701_, lean_object* v_toPure_1702_, lean_object* v_y_1703_, lean_object* v_k_1704_, lean_object* v_c_1705_, uint8_t v_pu_1706_, lean_object* v_inst_1707_, lean_object* v_inst_1708_, lean_object* v_f_1709_, lean_object* v_toBind_1710_, lean_object* v_____do__lift_1711_){
_start:
{
lean_object* v___x_1712_; lean_object* v___f_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1712_ = lean_box(v_pu_1706_);
lean_inc(v_toBind_1710_);
lean_inc(v_f_1709_);
lean_inc(v_y_1703_);
v___f_1713_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__21___boxed), 13, 12);
lean_closure_set(v___f_1713_, 0, v_fvarId_1700_);
lean_closure_set(v___f_1713_, 1, v_____do__lift_1711_);
lean_closure_set(v___f_1713_, 2, v_i_1701_);
lean_closure_set(v___f_1713_, 3, v_toPure_1702_);
lean_closure_set(v___f_1713_, 4, v_y_1703_);
lean_closure_set(v___f_1713_, 5, v_k_1704_);
lean_closure_set(v___f_1713_, 6, v_c_1705_);
lean_closure_set(v___f_1713_, 7, v___x_1712_);
lean_closure_set(v___f_1713_, 8, v_inst_1707_);
lean_closure_set(v___f_1713_, 9, v_inst_1708_);
lean_closure_set(v___f_1713_, 10, v_f_1709_);
lean_closure_set(v___f_1713_, 11, v_toBind_1710_);
v___x_1714_ = lean_apply_1(v_f_1709_, v_y_1703_);
v___x_1715_ = lean_apply_4(v_toBind_1710_, lean_box(0), lean_box(0), v___x_1714_, v___f_1713_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__22___boxed(lean_object* v_fvarId_1716_, lean_object* v_i_1717_, lean_object* v_toPure_1718_, lean_object* v_y_1719_, lean_object* v_k_1720_, lean_object* v_c_1721_, lean_object* v_pu_1722_, lean_object* v_inst_1723_, lean_object* v_inst_1724_, lean_object* v_f_1725_, lean_object* v_toBind_1726_, lean_object* v_____do__lift_1727_){
_start:
{
uint8_t v_pu_boxed_1728_; lean_object* v_res_1729_; 
v_pu_boxed_1728_ = lean_unbox(v_pu_1722_);
v_res_1729_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__22(v_fvarId_1716_, v_i_1717_, v_toPure_1718_, v_y_1719_, v_k_1720_, v_c_1721_, v_pu_boxed_1728_, v_inst_1723_, v_inst_1724_, v_f_1725_, v_toBind_1726_, v_____do__lift_1727_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__24(lean_object* v_fvarId_1730_, lean_object* v_____do__lift_1731_, lean_object* v_i_1732_, lean_object* v_offset_1733_, lean_object* v_____do__lift_1734_, lean_object* v_toPure_1735_, lean_object* v_y_1736_, lean_object* v_ty_1737_, lean_object* v_k_1738_, lean_object* v_c_1739_, uint8_t v_pu_1740_, lean_object* v_inst_1741_, lean_object* v_inst_1742_, lean_object* v_f_1743_, lean_object* v_toBind_1744_, lean_object* v_____do__lift_1745_){
_start:
{
lean_object* v___f_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
lean_inc_ref(v_k_1738_);
v___f_1746_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__23___boxed), 12, 11);
lean_closure_set(v___f_1746_, 0, v_fvarId_1730_);
lean_closure_set(v___f_1746_, 1, v_____do__lift_1731_);
lean_closure_set(v___f_1746_, 2, v_i_1732_);
lean_closure_set(v___f_1746_, 3, v_offset_1733_);
lean_closure_set(v___f_1746_, 4, v_____do__lift_1734_);
lean_closure_set(v___f_1746_, 5, v_____do__lift_1745_);
lean_closure_set(v___f_1746_, 6, v_toPure_1735_);
lean_closure_set(v___f_1746_, 7, v_y_1736_);
lean_closure_set(v___f_1746_, 8, v_ty_1737_);
lean_closure_set(v___f_1746_, 9, v_k_1738_);
lean_closure_set(v___f_1746_, 10, v_c_1739_);
v___x_1747_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1740_, v_inst_1741_, v_inst_1742_, v_f_1743_, v_k_1738_);
v___x_1748_ = lean_apply_4(v_toBind_1744_, lean_box(0), lean_box(0), v___x_1747_, v___f_1746_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__24___boxed(lean_object* v_fvarId_1749_, lean_object* v_____do__lift_1750_, lean_object* v_i_1751_, lean_object* v_offset_1752_, lean_object* v_____do__lift_1753_, lean_object* v_toPure_1754_, lean_object* v_y_1755_, lean_object* v_ty_1756_, lean_object* v_k_1757_, lean_object* v_c_1758_, lean_object* v_pu_1759_, lean_object* v_inst_1760_, lean_object* v_inst_1761_, lean_object* v_f_1762_, lean_object* v_toBind_1763_, lean_object* v_____do__lift_1764_){
_start:
{
uint8_t v_pu_boxed_1765_; lean_object* v_res_1766_; 
v_pu_boxed_1765_ = lean_unbox(v_pu_1759_);
v_res_1766_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__24(v_fvarId_1749_, v_____do__lift_1750_, v_i_1751_, v_offset_1752_, v_____do__lift_1753_, v_toPure_1754_, v_y_1755_, v_ty_1756_, v_k_1757_, v_c_1758_, v_pu_boxed_1765_, v_inst_1760_, v_inst_1761_, v_f_1762_, v_toBind_1763_, v_____do__lift_1764_);
return v_res_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__25(lean_object* v_fvarId_1767_, lean_object* v_____do__lift_1768_, lean_object* v_i_1769_, lean_object* v_offset_1770_, lean_object* v_toPure_1771_, lean_object* v_y_1772_, lean_object* v_ty_1773_, lean_object* v_k_1774_, lean_object* v_c_1775_, uint8_t v_pu_1776_, lean_object* v_inst_1777_, lean_object* v_inst_1778_, lean_object* v_f_1779_, lean_object* v_toBind_1780_, lean_object* v_____do__lift_1781_){
_start:
{
lean_object* v___x_1782_; lean_object* v___f_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; 
v___x_1782_ = lean_box(v_pu_1776_);
lean_inc(v_toBind_1780_);
lean_inc(v_f_1779_);
lean_inc_ref(v_inst_1778_);
lean_inc_ref(v_ty_1773_);
v___f_1783_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__24___boxed), 16, 15);
lean_closure_set(v___f_1783_, 0, v_fvarId_1767_);
lean_closure_set(v___f_1783_, 1, v_____do__lift_1768_);
lean_closure_set(v___f_1783_, 2, v_i_1769_);
lean_closure_set(v___f_1783_, 3, v_offset_1770_);
lean_closure_set(v___f_1783_, 4, v_____do__lift_1781_);
lean_closure_set(v___f_1783_, 5, v_toPure_1771_);
lean_closure_set(v___f_1783_, 6, v_y_1772_);
lean_closure_set(v___f_1783_, 7, v_ty_1773_);
lean_closure_set(v___f_1783_, 8, v_k_1774_);
lean_closure_set(v___f_1783_, 9, v_c_1775_);
lean_closure_set(v___f_1783_, 10, v___x_1782_);
lean_closure_set(v___f_1783_, 11, v_inst_1777_);
lean_closure_set(v___f_1783_, 12, v_inst_1778_);
lean_closure_set(v___f_1783_, 13, v_f_1779_);
lean_closure_set(v___f_1783_, 14, v_toBind_1780_);
v___x_1784_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_1778_, v_f_1779_, v_ty_1773_);
v___x_1785_ = lean_apply_4(v_toBind_1780_, lean_box(0), lean_box(0), v___x_1784_, v___f_1783_);
return v___x_1785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__25___boxed(lean_object* v_fvarId_1786_, lean_object* v_____do__lift_1787_, lean_object* v_i_1788_, lean_object* v_offset_1789_, lean_object* v_toPure_1790_, lean_object* v_y_1791_, lean_object* v_ty_1792_, lean_object* v_k_1793_, lean_object* v_c_1794_, lean_object* v_pu_1795_, lean_object* v_inst_1796_, lean_object* v_inst_1797_, lean_object* v_f_1798_, lean_object* v_toBind_1799_, lean_object* v_____do__lift_1800_){
_start:
{
uint8_t v_pu_boxed_1801_; lean_object* v_res_1802_; 
v_pu_boxed_1801_ = lean_unbox(v_pu_1795_);
v_res_1802_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__25(v_fvarId_1786_, v_____do__lift_1787_, v_i_1788_, v_offset_1789_, v_toPure_1790_, v_y_1791_, v_ty_1792_, v_k_1793_, v_c_1794_, v_pu_boxed_1801_, v_inst_1796_, v_inst_1797_, v_f_1798_, v_toBind_1799_, v_____do__lift_1800_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__26(lean_object* v_fvarId_1803_, lean_object* v_i_1804_, lean_object* v_offset_1805_, lean_object* v_toPure_1806_, lean_object* v_y_1807_, lean_object* v_ty_1808_, lean_object* v_k_1809_, lean_object* v_c_1810_, uint8_t v_pu_1811_, lean_object* v_inst_1812_, lean_object* v_inst_1813_, lean_object* v_f_1814_, lean_object* v_toBind_1815_, lean_object* v_____do__lift_1816_){
_start:
{
lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1817_ = lean_box(v_pu_1811_);
lean_inc(v_toBind_1815_);
lean_inc(v_f_1814_);
lean_inc(v_y_1807_);
v___f_1818_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__25___boxed), 15, 14);
lean_closure_set(v___f_1818_, 0, v_fvarId_1803_);
lean_closure_set(v___f_1818_, 1, v_____do__lift_1816_);
lean_closure_set(v___f_1818_, 2, v_i_1804_);
lean_closure_set(v___f_1818_, 3, v_offset_1805_);
lean_closure_set(v___f_1818_, 4, v_toPure_1806_);
lean_closure_set(v___f_1818_, 5, v_y_1807_);
lean_closure_set(v___f_1818_, 6, v_ty_1808_);
lean_closure_set(v___f_1818_, 7, v_k_1809_);
lean_closure_set(v___f_1818_, 8, v_c_1810_);
lean_closure_set(v___f_1818_, 9, v___x_1817_);
lean_closure_set(v___f_1818_, 10, v_inst_1812_);
lean_closure_set(v___f_1818_, 11, v_inst_1813_);
lean_closure_set(v___f_1818_, 12, v_f_1814_);
lean_closure_set(v___f_1818_, 13, v_toBind_1815_);
v___x_1819_ = lean_apply_1(v_f_1814_, v_y_1807_);
v___x_1820_ = lean_apply_4(v_toBind_1815_, lean_box(0), lean_box(0), v___x_1819_, v___f_1818_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__26___boxed(lean_object* v_fvarId_1821_, lean_object* v_i_1822_, lean_object* v_offset_1823_, lean_object* v_toPure_1824_, lean_object* v_y_1825_, lean_object* v_ty_1826_, lean_object* v_k_1827_, lean_object* v_c_1828_, lean_object* v_pu_1829_, lean_object* v_inst_1830_, lean_object* v_inst_1831_, lean_object* v_f_1832_, lean_object* v_toBind_1833_, lean_object* v_____do__lift_1834_){
_start:
{
uint8_t v_pu_boxed_1835_; lean_object* v_res_1836_; 
v_pu_boxed_1835_ = lean_unbox(v_pu_1829_);
v_res_1836_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__26(v_fvarId_1821_, v_i_1822_, v_offset_1823_, v_toPure_1824_, v_y_1825_, v_ty_1826_, v_k_1827_, v_c_1828_, v_pu_boxed_1835_, v_inst_1830_, v_inst_1831_, v_f_1832_, v_toBind_1833_, v_____do__lift_1834_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__28(lean_object* v_fvarId_1837_, lean_object* v_cidx_1838_, lean_object* v_toPure_1839_, lean_object* v_k_1840_, lean_object* v_c_1841_, uint8_t v_pu_1842_, lean_object* v_inst_1843_, lean_object* v_inst_1844_, lean_object* v_f_1845_, lean_object* v_toBind_1846_, lean_object* v_____do__lift_1847_){
_start:
{
lean_object* v___f_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
lean_inc_ref(v_k_1840_);
v___f_1848_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__27___boxed), 7, 6);
lean_closure_set(v___f_1848_, 0, v_fvarId_1837_);
lean_closure_set(v___f_1848_, 1, v_____do__lift_1847_);
lean_closure_set(v___f_1848_, 2, v_cidx_1838_);
lean_closure_set(v___f_1848_, 3, v_toPure_1839_);
lean_closure_set(v___f_1848_, 4, v_k_1840_);
lean_closure_set(v___f_1848_, 5, v_c_1841_);
v___x_1849_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1842_, v_inst_1843_, v_inst_1844_, v_f_1845_, v_k_1840_);
v___x_1850_ = lean_apply_4(v_toBind_1846_, lean_box(0), lean_box(0), v___x_1849_, v___f_1848_);
return v___x_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__28___boxed(lean_object* v_fvarId_1851_, lean_object* v_cidx_1852_, lean_object* v_toPure_1853_, lean_object* v_k_1854_, lean_object* v_c_1855_, lean_object* v_pu_1856_, lean_object* v_inst_1857_, lean_object* v_inst_1858_, lean_object* v_f_1859_, lean_object* v_toBind_1860_, lean_object* v_____do__lift_1861_){
_start:
{
uint8_t v_pu_boxed_1862_; lean_object* v_res_1863_; 
v_pu_boxed_1862_ = lean_unbox(v_pu_1856_);
v_res_1863_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__28(v_fvarId_1851_, v_cidx_1852_, v_toPure_1853_, v_k_1854_, v_c_1855_, v_pu_boxed_1862_, v_inst_1857_, v_inst_1858_, v_f_1859_, v_toBind_1860_, v_____do__lift_1861_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__30(lean_object* v_fvarId_1864_, lean_object* v_n_1865_, uint8_t v_check_1866_, uint8_t v_persistent_1867_, lean_object* v_toPure_1868_, lean_object* v_k_1869_, lean_object* v_c_1870_, uint8_t v_pu_1871_, lean_object* v_inst_1872_, lean_object* v_inst_1873_, lean_object* v_f_1874_, lean_object* v_toBind_1875_, lean_object* v_____do__lift_1876_){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___f_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1877_ = lean_box(v_check_1866_);
v___x_1878_ = lean_box(v_persistent_1867_);
lean_inc_ref(v_k_1869_);
v___f_1879_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__29___boxed), 9, 8);
lean_closure_set(v___f_1879_, 0, v_fvarId_1864_);
lean_closure_set(v___f_1879_, 1, v_____do__lift_1876_);
lean_closure_set(v___f_1879_, 2, v_n_1865_);
lean_closure_set(v___f_1879_, 3, v___x_1877_);
lean_closure_set(v___f_1879_, 4, v___x_1878_);
lean_closure_set(v___f_1879_, 5, v_toPure_1868_);
lean_closure_set(v___f_1879_, 6, v_k_1869_);
lean_closure_set(v___f_1879_, 7, v_c_1870_);
v___x_1880_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1871_, v_inst_1872_, v_inst_1873_, v_f_1874_, v_k_1869_);
v___x_1881_ = lean_apply_4(v_toBind_1875_, lean_box(0), lean_box(0), v___x_1880_, v___f_1879_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__30___boxed(lean_object* v_fvarId_1882_, lean_object* v_n_1883_, lean_object* v_check_1884_, lean_object* v_persistent_1885_, lean_object* v_toPure_1886_, lean_object* v_k_1887_, lean_object* v_c_1888_, lean_object* v_pu_1889_, lean_object* v_inst_1890_, lean_object* v_inst_1891_, lean_object* v_f_1892_, lean_object* v_toBind_1893_, lean_object* v_____do__lift_1894_){
_start:
{
uint8_t v_check_2724__boxed_1895_; uint8_t v_persistent_2725__boxed_1896_; uint8_t v_pu_boxed_1897_; lean_object* v_res_1898_; 
v_check_2724__boxed_1895_ = lean_unbox(v_check_1884_);
v_persistent_2725__boxed_1896_ = lean_unbox(v_persistent_1885_);
v_pu_boxed_1897_ = lean_unbox(v_pu_1889_);
v_res_1898_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__30(v_fvarId_1882_, v_n_1883_, v_check_2724__boxed_1895_, v_persistent_2725__boxed_1896_, v_toPure_1886_, v_k_1887_, v_c_1888_, v_pu_boxed_1897_, v_inst_1890_, v_inst_1891_, v_f_1892_, v_toBind_1893_, v_____do__lift_1894_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__32(lean_object* v_fvarId_1899_, lean_object* v_n_1900_, uint8_t v_check_1901_, uint8_t v_persistent_1902_, lean_object* v_objs_x3f_1903_, lean_object* v_toPure_1904_, lean_object* v_k_1905_, lean_object* v_c_1906_, uint8_t v_pu_1907_, lean_object* v_inst_1908_, lean_object* v_inst_1909_, lean_object* v_f_1910_, lean_object* v_toBind_1911_, lean_object* v_____do__lift_1912_){
_start:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___f_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1913_ = lean_box(v_check_1901_);
v___x_1914_ = lean_box(v_persistent_1902_);
lean_inc_ref(v_k_1905_);
v___f_1915_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__31___boxed), 10, 9);
lean_closure_set(v___f_1915_, 0, v_fvarId_1899_);
lean_closure_set(v___f_1915_, 1, v_____do__lift_1912_);
lean_closure_set(v___f_1915_, 2, v_n_1900_);
lean_closure_set(v___f_1915_, 3, v___x_1913_);
lean_closure_set(v___f_1915_, 4, v___x_1914_);
lean_closure_set(v___f_1915_, 5, v_objs_x3f_1903_);
lean_closure_set(v___f_1915_, 6, v_toPure_1904_);
lean_closure_set(v___f_1915_, 7, v_k_1905_);
lean_closure_set(v___f_1915_, 8, v_c_1906_);
v___x_1916_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1907_, v_inst_1908_, v_inst_1909_, v_f_1910_, v_k_1905_);
v___x_1917_ = lean_apply_4(v_toBind_1911_, lean_box(0), lean_box(0), v___x_1916_, v___f_1915_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__32___boxed(lean_object* v_fvarId_1918_, lean_object* v_n_1919_, lean_object* v_check_1920_, lean_object* v_persistent_1921_, lean_object* v_objs_x3f_1922_, lean_object* v_toPure_1923_, lean_object* v_k_1924_, lean_object* v_c_1925_, lean_object* v_pu_1926_, lean_object* v_inst_1927_, lean_object* v_inst_1928_, lean_object* v_f_1929_, lean_object* v_toBind_1930_, lean_object* v_____do__lift_1931_){
_start:
{
uint8_t v_check_2735__boxed_1932_; uint8_t v_persistent_2736__boxed_1933_; uint8_t v_pu_boxed_1934_; lean_object* v_res_1935_; 
v_check_2735__boxed_1932_ = lean_unbox(v_check_1920_);
v_persistent_2736__boxed_1933_ = lean_unbox(v_persistent_1921_);
v_pu_boxed_1934_ = lean_unbox(v_pu_1926_);
v_res_1935_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__32(v_fvarId_1918_, v_n_1919_, v_check_2735__boxed_1932_, v_persistent_2736__boxed_1933_, v_objs_x3f_1922_, v_toPure_1923_, v_k_1924_, v_c_1925_, v_pu_boxed_1934_, v_inst_1927_, v_inst_1928_, v_f_1929_, v_toBind_1930_, v_____do__lift_1931_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__34(lean_object* v_fvarId_1936_, lean_object* v_toPure_1937_, lean_object* v_k_1938_, lean_object* v_c_1939_, uint8_t v_pu_1940_, lean_object* v_inst_1941_, lean_object* v_inst_1942_, lean_object* v_f_1943_, lean_object* v_toBind_1944_, lean_object* v_____do__lift_1945_){
_start:
{
lean_object* v___f_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
lean_inc_ref(v_k_1938_);
v___f_1946_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__33___boxed), 6, 5);
lean_closure_set(v___f_1946_, 0, v_fvarId_1936_);
lean_closure_set(v___f_1946_, 1, v_____do__lift_1945_);
lean_closure_set(v___f_1946_, 2, v_toPure_1937_);
lean_closure_set(v___f_1946_, 3, v_k_1938_);
lean_closure_set(v___f_1946_, 4, v_c_1939_);
v___x_1947_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1940_, v_inst_1941_, v_inst_1942_, v_f_1943_, v_k_1938_);
v___x_1948_ = lean_apply_4(v_toBind_1944_, lean_box(0), lean_box(0), v___x_1947_, v___f_1946_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__34___boxed(lean_object* v_fvarId_1949_, lean_object* v_toPure_1950_, lean_object* v_k_1951_, lean_object* v_c_1952_, lean_object* v_pu_1953_, lean_object* v_inst_1954_, lean_object* v_inst_1955_, lean_object* v_f_1956_, lean_object* v_toBind_1957_, lean_object* v_____do__lift_1958_){
_start:
{
uint8_t v_pu_boxed_1959_; lean_object* v_res_1960_; 
v_pu_boxed_1959_ = lean_unbox(v_pu_1953_);
v_res_1960_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__34(v_fvarId_1949_, v_toPure_1950_, v_k_1951_, v_c_1952_, v_pu_boxed_1959_, v_inst_1954_, v_inst_1955_, v_f_1956_, v_toBind_1957_, v_____do__lift_1958_);
return v_res_1960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__36(lean_object* v_results_1961_, lean_object* v_fn_1962_, lean_object* v_toPure_1963_, uint8_t v_pu_1964_, lean_object* v_inst_1965_, lean_object* v_inst_1966_, lean_object* v_f_1967_, lean_object* v_k_1968_, lean_object* v_toBind_1969_, lean_object* v_____do__lift_1970_){
_start:
{
lean_object* v___f_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___f_1971_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__35), 5, 4);
lean_closure_set(v___f_1971_, 0, v_results_1961_);
lean_closure_set(v___f_1971_, 1, v_fn_1962_);
lean_closure_set(v___f_1971_, 2, v_____do__lift_1970_);
lean_closure_set(v___f_1971_, 3, v_toPure_1963_);
v___x_1972_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_1964_, v_inst_1965_, v_inst_1966_, v_f_1967_, v_k_1968_);
v___x_1973_ = lean_apply_4(v_toBind_1969_, lean_box(0), lean_box(0), v___x_1972_, v___f_1971_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__36___boxed(lean_object* v_results_1974_, lean_object* v_fn_1975_, lean_object* v_toPure_1976_, lean_object* v_pu_1977_, lean_object* v_inst_1978_, lean_object* v_inst_1979_, lean_object* v_f_1980_, lean_object* v_k_1981_, lean_object* v_toBind_1982_, lean_object* v_____do__lift_1983_){
_start:
{
uint8_t v_pu_boxed_1984_; lean_object* v_res_1985_; 
v_pu_boxed_1984_ = lean_unbox(v_pu_1977_);
v_res_1985_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__36(v_results_1974_, v_fn_1975_, v_toPure_1976_, v_pu_boxed_1984_, v_inst_1978_, v_inst_1979_, v_f_1980_, v_k_1981_, v_toBind_1982_, v_____do__lift_1983_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(uint8_t v_pu_1986_, lean_object* v_inst_1987_, lean_object* v_inst_1988_, lean_object* v_f_1989_, lean_object* v_c_1990_){
_start:
{
switch(lean_ptr_tag(v_c_1990_))
{
case 0:
{
lean_object* v_toApplicative_1991_; lean_object* v_toBind_1992_; lean_object* v_toPure_1993_; lean_object* v_decl_1994_; lean_object* v_k_1995_; lean_object* v___x_1996_; lean_object* v___f_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; 
v_toApplicative_1991_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_1992_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_1992_, 2);
v_toPure_1993_ = lean_ctor_get(v_toApplicative_1991_, 1);
v_decl_1994_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_ref_n(v_decl_1994_, 2);
v_k_1995_ = lean_ctor_get(v_c_1990_, 1);
lean_inc_ref(v_k_1995_);
v___x_1996_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
lean_inc_ref(v_inst_1988_);
lean_inc(v_inst_1987_);
lean_inc(v_toPure_1993_);
v___f_1997_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__1___boxed), 10, 9);
lean_closure_set(v___f_1997_, 0, v_k_1995_);
lean_closure_set(v___f_1997_, 1, v_toPure_1993_);
lean_closure_set(v___f_1997_, 2, v_decl_1994_);
lean_closure_set(v___f_1997_, 3, v_c_1990_);
lean_closure_set(v___f_1997_, 4, v___x_1996_);
lean_closure_set(v___f_1997_, 5, v_inst_1987_);
lean_closure_set(v___f_1997_, 6, v_inst_1988_);
lean_closure_set(v___f_1997_, 7, v_f_1989_);
lean_closure_set(v___f_1997_, 8, v_toBind_1992_);
v___x_1998_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg(v_pu_1986_, v_inst_1987_, v_inst_1988_, v_f_1989_, v_decl_1994_);
v___x_1999_ = lean_apply_4(v_toBind_1992_, lean_box(0), lean_box(0), v___x_1998_, v___f_1997_);
return v___x_1999_;
}
case 1:
{
lean_object* v_toApplicative_2000_; lean_object* v_decl_2001_; lean_object* v_toBind_2002_; lean_object* v_toPure_2003_; lean_object* v_k_2004_; lean_object* v_params_2005_; lean_object* v_type_2006_; lean_object* v_value_2007_; lean_object* v___x_2008_; lean_object* v___f_2009_; lean_object* v___x_2010_; lean_object* v___f_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; size_t v_sz_2014_; size_t v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v_toApplicative_2000_ = lean_ctor_get(v_inst_1988_, 0);
v_decl_2001_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_ref_n(v_decl_2001_, 2);
v_toBind_2002_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2002_, 3);
v_toPure_2003_ = lean_ctor_get(v_toApplicative_2000_, 1);
v_k_2004_ = lean_ctor_get(v_c_1990_, 1);
lean_inc_ref(v_k_2004_);
v_params_2005_ = lean_ctor_get(v_decl_2001_, 2);
lean_inc_ref(v_params_2005_);
v_type_2006_ = lean_ctor_get(v_decl_2001_, 3);
lean_inc_ref(v_type_2006_);
v_value_2007_ = lean_ctor_get(v_decl_2001_, 4);
lean_inc_ref(v_value_2007_);
v___x_2008_ = lean_box(v_pu_1986_);
lean_inc_n(v_f_1989_, 2);
lean_inc_ref_n(v_inst_1988_, 3);
lean_inc_n(v_inst_1987_, 2);
lean_inc(v_toPure_2003_);
v___f_2009_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__3___boxed), 10, 9);
lean_closure_set(v___f_2009_, 0, v_k_2004_);
lean_closure_set(v___f_2009_, 1, v_toPure_2003_);
lean_closure_set(v___f_2009_, 2, v_decl_2001_);
lean_closure_set(v___f_2009_, 3, v_c_1990_);
lean_closure_set(v___f_2009_, 4, v___x_2008_);
lean_closure_set(v___f_2009_, 5, v_inst_1987_);
lean_closure_set(v___f_2009_, 6, v_inst_1988_);
lean_closure_set(v___f_2009_, 7, v_f_1989_);
lean_closure_set(v___f_2009_, 8, v_toBind_2002_);
v___x_2010_ = lean_box(v_pu_1986_);
v___f_2011_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__6___boxed), 10, 9);
lean_closure_set(v___f_2011_, 0, v___x_2010_);
lean_closure_set(v___f_2011_, 1, v_decl_2001_);
lean_closure_set(v___f_2011_, 2, v_inst_1987_);
lean_closure_set(v___f_2011_, 3, v_toBind_2002_);
lean_closure_set(v___f_2011_, 4, v___f_2009_);
lean_closure_set(v___f_2011_, 5, v_inst_1988_);
lean_closure_set(v___f_2011_, 6, v_f_1989_);
lean_closure_set(v___f_2011_, 7, v_value_2007_);
lean_closure_set(v___f_2011_, 8, v_type_2006_);
v___x_2012_ = lean_box(v_pu_1986_);
v___x_2013_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Param_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_2013_, 0, lean_box(0));
lean_closure_set(v___x_2013_, 1, v___x_2012_);
lean_closure_set(v___x_2013_, 2, v_inst_1987_);
lean_closure_set(v___x_2013_, 3, v_inst_1988_);
lean_closure_set(v___x_2013_, 4, v_f_1989_);
v_sz_2014_ = lean_array_size(v_params_2005_);
v___x_2015_ = ((size_t)0ULL);
v___x_2016_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1988_, v___x_2013_, v_sz_2014_, v___x_2015_, v_params_2005_);
v___x_2017_ = lean_apply_4(v_toBind_2002_, lean_box(0), lean_box(0), v___x_2016_, v___f_2011_);
return v___x_2017_;
}
case 2:
{
lean_object* v_toApplicative_2018_; lean_object* v_decl_2019_; lean_object* v_toBind_2020_; lean_object* v_toPure_2021_; lean_object* v_k_2022_; lean_object* v_params_2023_; lean_object* v_type_2024_; lean_object* v_value_2025_; lean_object* v___x_2026_; lean_object* v___f_2027_; lean_object* v___x_2028_; lean_object* v___f_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; size_t v_sz_2032_; size_t v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v_toApplicative_2018_ = lean_ctor_get(v_inst_1988_, 0);
v_decl_2019_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_ref_n(v_decl_2019_, 2);
v_toBind_2020_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2020_, 3);
v_toPure_2021_ = lean_ctor_get(v_toApplicative_2018_, 1);
v_k_2022_ = lean_ctor_get(v_c_1990_, 1);
lean_inc_ref(v_k_2022_);
v_params_2023_ = lean_ctor_get(v_decl_2019_, 2);
lean_inc_ref(v_params_2023_);
v_type_2024_ = lean_ctor_get(v_decl_2019_, 3);
lean_inc_ref(v_type_2024_);
v_value_2025_ = lean_ctor_get(v_decl_2019_, 4);
lean_inc_ref(v_value_2025_);
v___x_2026_ = lean_box(v_pu_1986_);
lean_inc_n(v_f_1989_, 2);
lean_inc_ref_n(v_inst_1988_, 3);
lean_inc_n(v_inst_1987_, 2);
lean_inc(v_toPure_2021_);
v___f_2027_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__8___boxed), 10, 9);
lean_closure_set(v___f_2027_, 0, v_k_2022_);
lean_closure_set(v___f_2027_, 1, v_toPure_2021_);
lean_closure_set(v___f_2027_, 2, v_decl_2019_);
lean_closure_set(v___f_2027_, 3, v_c_1990_);
lean_closure_set(v___f_2027_, 4, v___x_2026_);
lean_closure_set(v___f_2027_, 5, v_inst_1987_);
lean_closure_set(v___f_2027_, 6, v_inst_1988_);
lean_closure_set(v___f_2027_, 7, v_f_1989_);
lean_closure_set(v___f_2027_, 8, v_toBind_2020_);
v___x_2028_ = lean_box(v_pu_1986_);
v___f_2029_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__6___boxed), 10, 9);
lean_closure_set(v___f_2029_, 0, v___x_2028_);
lean_closure_set(v___f_2029_, 1, v_decl_2019_);
lean_closure_set(v___f_2029_, 2, v_inst_1987_);
lean_closure_set(v___f_2029_, 3, v_toBind_2020_);
lean_closure_set(v___f_2029_, 4, v___f_2027_);
lean_closure_set(v___f_2029_, 5, v_inst_1988_);
lean_closure_set(v___f_2029_, 6, v_f_1989_);
lean_closure_set(v___f_2029_, 7, v_value_2025_);
lean_closure_set(v___f_2029_, 8, v_type_2024_);
v___x_2030_ = lean_box(v_pu_1986_);
v___x_2031_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Param_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_2031_, 0, lean_box(0));
lean_closure_set(v___x_2031_, 1, v___x_2030_);
lean_closure_set(v___x_2031_, 2, v_inst_1987_);
lean_closure_set(v___x_2031_, 3, v_inst_1988_);
lean_closure_set(v___x_2031_, 4, v_f_1989_);
v_sz_2032_ = lean_array_size(v_params_2023_);
v___x_2033_ = ((size_t)0ULL);
v___x_2034_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1988_, v___x_2031_, v_sz_2032_, v___x_2033_, v_params_2023_);
v___x_2035_ = lean_apply_4(v_toBind_2020_, lean_box(0), lean_box(0), v___x_2034_, v___f_2029_);
return v___x_2035_;
}
case 3:
{
lean_object* v_toApplicative_2036_; lean_object* v_toBind_2037_; lean_object* v_toPure_2038_; lean_object* v_fvarId_2039_; lean_object* v_args_2040_; lean_object* v___x_2041_; lean_object* v___f_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v_toApplicative_2036_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2037_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2037_, 2);
v_toPure_2038_ = lean_ctor_get(v_toApplicative_2036_, 1);
lean_inc(v_toPure_2038_);
v_fvarId_2039_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2039_, 2);
v_args_2040_ = lean_ctor_get(v_c_1990_, 1);
lean_inc_ref(v_args_2040_);
v___x_2041_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2042_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__9___boxed), 10, 9);
lean_closure_set(v___f_2042_, 0, v_fvarId_2039_);
lean_closure_set(v___f_2042_, 1, v_toPure_2038_);
lean_closure_set(v___f_2042_, 2, v_args_2040_);
lean_closure_set(v___f_2042_, 3, v_c_1990_);
lean_closure_set(v___f_2042_, 4, v___x_2041_);
lean_closure_set(v___f_2042_, 5, v_inst_1987_);
lean_closure_set(v___f_2042_, 6, v_inst_1988_);
lean_closure_set(v___f_2042_, 7, v_f_1989_);
lean_closure_set(v___f_2042_, 8, v_toBind_2037_);
v___x_2043_ = lean_apply_1(v_f_1989_, v_fvarId_2039_);
v___x_2044_ = lean_apply_4(v_toBind_2037_, lean_box(0), lean_box(0), v___x_2043_, v___f_2042_);
return v___x_2044_;
}
case 4:
{
lean_object* v_toApplicative_2045_; lean_object* v_cases_2046_; lean_object* v_toBind_2047_; lean_object* v_toPure_2048_; lean_object* v_typeName_2049_; lean_object* v_resultType_2050_; lean_object* v_discr_2051_; lean_object* v_alts_2052_; lean_object* v___x_2053_; lean_object* v___f_2054_; lean_object* v___f_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; 
v_toApplicative_2045_ = lean_ctor_get(v_inst_1988_, 0);
v_cases_2046_ = lean_ctor_get(v_c_1990_, 0);
v_toBind_2047_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2047_, 2);
v_toPure_2048_ = lean_ctor_get(v_toApplicative_2045_, 1);
v_typeName_2049_ = lean_ctor_get(v_cases_2046_, 0);
lean_inc(v_typeName_2049_);
v_resultType_2050_ = lean_ctor_get(v_cases_2046_, 1);
lean_inc_ref_n(v_resultType_2050_, 2);
v_discr_2051_ = lean_ctor_get(v_cases_2046_, 2);
lean_inc(v_discr_2051_);
v_alts_2052_ = lean_ctor_get(v_cases_2046_, 3);
lean_inc_ref(v_alts_2052_);
v___x_2053_ = lean_box(v_pu_1986_);
lean_inc_n(v_f_1989_, 2);
lean_inc_ref_n(v_inst_1988_, 2);
v___f_2054_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__10___boxed), 5, 4);
lean_closure_set(v___f_2054_, 0, v___x_2053_);
lean_closure_set(v___f_2054_, 1, v_inst_1987_);
lean_closure_set(v___f_2054_, 2, v_inst_1988_);
lean_closure_set(v___f_2054_, 3, v_f_1989_);
lean_inc(v_toPure_2048_);
v___f_2055_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__14), 11, 10);
lean_closure_set(v___f_2055_, 0, v_typeName_2049_);
lean_closure_set(v___f_2055_, 1, v_toPure_2048_);
lean_closure_set(v___f_2055_, 2, v_alts_2052_);
lean_closure_set(v___f_2055_, 3, v_resultType_2050_);
lean_closure_set(v___f_2055_, 4, v_discr_2051_);
lean_closure_set(v___f_2055_, 5, v_c_1990_);
lean_closure_set(v___f_2055_, 6, v_inst_1988_);
lean_closure_set(v___f_2055_, 7, v___f_2054_);
lean_closure_set(v___f_2055_, 8, v_toBind_2047_);
lean_closure_set(v___f_2055_, 9, v_f_1989_);
v___x_2056_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_1988_, v_f_1989_, v_resultType_2050_);
v___x_2057_ = lean_apply_4(v_toBind_2047_, lean_box(0), lean_box(0), v___x_2056_, v___f_2055_);
return v___x_2057_;
}
case 5:
{
lean_object* v_toApplicative_2058_; lean_object* v_toBind_2059_; lean_object* v_toPure_2060_; lean_object* v_fvarId_2061_; lean_object* v___f_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v_toApplicative_2058_ = lean_ctor_get(v_inst_1988_, 0);
lean_inc_ref(v_toApplicative_2058_);
lean_dec(v_inst_1987_);
v_toBind_2059_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc(v_toBind_2059_);
lean_dec_ref(v_inst_1988_);
v_toPure_2060_ = lean_ctor_get(v_toApplicative_2058_, 1);
lean_inc(v_toPure_2060_);
lean_dec_ref(v_toApplicative_2058_);
v_fvarId_2061_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2061_, 2);
v___f_2062_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__15___boxed), 4, 3);
lean_closure_set(v___f_2062_, 0, v_fvarId_2061_);
lean_closure_set(v___f_2062_, 1, v_toPure_2060_);
lean_closure_set(v___f_2062_, 2, v_c_1990_);
v___x_2063_ = lean_apply_1(v_f_1989_, v_fvarId_2061_);
v___x_2064_ = lean_apply_4(v_toBind_2059_, lean_box(0), lean_box(0), v___x_2063_, v___f_2062_);
return v___x_2064_;
}
case 6:
{
lean_object* v_toApplicative_2065_; lean_object* v_toBind_2066_; lean_object* v_toPure_2067_; lean_object* v_type_2068_; lean_object* v___f_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; 
v_toApplicative_2065_ = lean_ctor_get(v_inst_1988_, 0);
lean_dec(v_inst_1987_);
v_toBind_2066_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc(v_toBind_2066_);
v_toPure_2067_ = lean_ctor_get(v_toApplicative_2065_, 1);
v_type_2068_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_ref_n(v_type_2068_, 2);
lean_inc(v_toPure_2067_);
v___f_2069_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__16___boxed), 4, 3);
lean_closure_set(v___f_2069_, 0, v_type_2068_);
lean_closure_set(v___f_2069_, 1, v_toPure_2067_);
lean_closure_set(v___f_2069_, 2, v_c_1990_);
v___x_2070_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_1988_, v_f_1989_, v_type_2068_);
v___x_2071_ = lean_apply_4(v_toBind_2066_, lean_box(0), lean_box(0), v___x_2070_, v___f_2069_);
return v___x_2071_;
}
case 7:
{
lean_object* v_toApplicative_2072_; lean_object* v_toBind_2073_; lean_object* v_toPure_2074_; lean_object* v_fvarId_2075_; lean_object* v_i_2076_; lean_object* v_y_2077_; lean_object* v_k_2078_; lean_object* v___x_2079_; lean_object* v___f_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
v_toApplicative_2072_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2073_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2073_, 2);
v_toPure_2074_ = lean_ctor_get(v_toApplicative_2072_, 1);
lean_inc(v_toPure_2074_);
v_fvarId_2075_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2075_, 2);
v_i_2076_ = lean_ctor_get(v_c_1990_, 1);
lean_inc(v_i_2076_);
v_y_2077_ = lean_ctor_get(v_c_1990_, 2);
lean_inc(v_y_2077_);
v_k_2078_ = lean_ctor_get(v_c_1990_, 3);
lean_inc_ref(v_k_2078_);
v___x_2079_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2080_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__19___boxed), 12, 11);
lean_closure_set(v___f_2080_, 0, v_fvarId_2075_);
lean_closure_set(v___f_2080_, 1, v_i_2076_);
lean_closure_set(v___f_2080_, 2, v_toPure_2074_);
lean_closure_set(v___f_2080_, 3, v_y_2077_);
lean_closure_set(v___f_2080_, 4, v_k_2078_);
lean_closure_set(v___f_2080_, 5, v_c_1990_);
lean_closure_set(v___f_2080_, 6, v___x_2079_);
lean_closure_set(v___f_2080_, 7, v_inst_1987_);
lean_closure_set(v___f_2080_, 8, v_inst_1988_);
lean_closure_set(v___f_2080_, 9, v_f_1989_);
lean_closure_set(v___f_2080_, 10, v_toBind_2073_);
v___x_2081_ = lean_apply_1(v_f_1989_, v_fvarId_2075_);
v___x_2082_ = lean_apply_4(v_toBind_2073_, lean_box(0), lean_box(0), v___x_2081_, v___f_2080_);
return v___x_2082_;
}
case 8:
{
lean_object* v_toApplicative_2083_; lean_object* v_toBind_2084_; lean_object* v_toPure_2085_; lean_object* v_fvarId_2086_; lean_object* v_i_2087_; lean_object* v_y_2088_; lean_object* v_k_2089_; lean_object* v___x_2090_; lean_object* v___f_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
v_toApplicative_2083_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2084_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2084_, 2);
v_toPure_2085_ = lean_ctor_get(v_toApplicative_2083_, 1);
lean_inc(v_toPure_2085_);
v_fvarId_2086_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2086_, 2);
v_i_2087_ = lean_ctor_get(v_c_1990_, 1);
lean_inc(v_i_2087_);
v_y_2088_ = lean_ctor_get(v_c_1990_, 2);
lean_inc(v_y_2088_);
v_k_2089_ = lean_ctor_get(v_c_1990_, 3);
lean_inc_ref(v_k_2089_);
v___x_2090_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2091_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__22___boxed), 12, 11);
lean_closure_set(v___f_2091_, 0, v_fvarId_2086_);
lean_closure_set(v___f_2091_, 1, v_i_2087_);
lean_closure_set(v___f_2091_, 2, v_toPure_2085_);
lean_closure_set(v___f_2091_, 3, v_y_2088_);
lean_closure_set(v___f_2091_, 4, v_k_2089_);
lean_closure_set(v___f_2091_, 5, v_c_1990_);
lean_closure_set(v___f_2091_, 6, v___x_2090_);
lean_closure_set(v___f_2091_, 7, v_inst_1987_);
lean_closure_set(v___f_2091_, 8, v_inst_1988_);
lean_closure_set(v___f_2091_, 9, v_f_1989_);
lean_closure_set(v___f_2091_, 10, v_toBind_2084_);
v___x_2092_ = lean_apply_1(v_f_1989_, v_fvarId_2086_);
v___x_2093_ = lean_apply_4(v_toBind_2084_, lean_box(0), lean_box(0), v___x_2092_, v___f_2091_);
return v___x_2093_;
}
case 9:
{
lean_object* v_toApplicative_2094_; lean_object* v_toBind_2095_; lean_object* v_toPure_2096_; lean_object* v_fvarId_2097_; lean_object* v_i_2098_; lean_object* v_offset_2099_; lean_object* v_y_2100_; lean_object* v_ty_2101_; lean_object* v_k_2102_; lean_object* v___x_2103_; lean_object* v___f_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v_toApplicative_2094_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2095_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2095_, 2);
v_toPure_2096_ = lean_ctor_get(v_toApplicative_2094_, 1);
lean_inc(v_toPure_2096_);
v_fvarId_2097_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2097_, 2);
v_i_2098_ = lean_ctor_get(v_c_1990_, 1);
lean_inc(v_i_2098_);
v_offset_2099_ = lean_ctor_get(v_c_1990_, 2);
lean_inc(v_offset_2099_);
v_y_2100_ = lean_ctor_get(v_c_1990_, 3);
lean_inc(v_y_2100_);
v_ty_2101_ = lean_ctor_get(v_c_1990_, 4);
lean_inc_ref(v_ty_2101_);
v_k_2102_ = lean_ctor_get(v_c_1990_, 5);
lean_inc_ref(v_k_2102_);
v___x_2103_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2104_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__26___boxed), 14, 13);
lean_closure_set(v___f_2104_, 0, v_fvarId_2097_);
lean_closure_set(v___f_2104_, 1, v_i_2098_);
lean_closure_set(v___f_2104_, 2, v_offset_2099_);
lean_closure_set(v___f_2104_, 3, v_toPure_2096_);
lean_closure_set(v___f_2104_, 4, v_y_2100_);
lean_closure_set(v___f_2104_, 5, v_ty_2101_);
lean_closure_set(v___f_2104_, 6, v_k_2102_);
lean_closure_set(v___f_2104_, 7, v_c_1990_);
lean_closure_set(v___f_2104_, 8, v___x_2103_);
lean_closure_set(v___f_2104_, 9, v_inst_1987_);
lean_closure_set(v___f_2104_, 10, v_inst_1988_);
lean_closure_set(v___f_2104_, 11, v_f_1989_);
lean_closure_set(v___f_2104_, 12, v_toBind_2095_);
v___x_2105_ = lean_apply_1(v_f_1989_, v_fvarId_2097_);
v___x_2106_ = lean_apply_4(v_toBind_2095_, lean_box(0), lean_box(0), v___x_2105_, v___f_2104_);
return v___x_2106_;
}
case 10:
{
lean_object* v_toApplicative_2107_; lean_object* v_toBind_2108_; lean_object* v_toPure_2109_; lean_object* v_fvarId_2110_; lean_object* v_cidx_2111_; lean_object* v_k_2112_; lean_object* v___x_2113_; lean_object* v___f_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v_toApplicative_2107_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2108_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2108_, 2);
v_toPure_2109_ = lean_ctor_get(v_toApplicative_2107_, 1);
lean_inc(v_toPure_2109_);
v_fvarId_2110_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2110_, 2);
v_cidx_2111_ = lean_ctor_get(v_c_1990_, 1);
lean_inc(v_cidx_2111_);
v_k_2112_ = lean_ctor_get(v_c_1990_, 2);
lean_inc_ref(v_k_2112_);
v___x_2113_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2114_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__28___boxed), 11, 10);
lean_closure_set(v___f_2114_, 0, v_fvarId_2110_);
lean_closure_set(v___f_2114_, 1, v_cidx_2111_);
lean_closure_set(v___f_2114_, 2, v_toPure_2109_);
lean_closure_set(v___f_2114_, 3, v_k_2112_);
lean_closure_set(v___f_2114_, 4, v_c_1990_);
lean_closure_set(v___f_2114_, 5, v___x_2113_);
lean_closure_set(v___f_2114_, 6, v_inst_1987_);
lean_closure_set(v___f_2114_, 7, v_inst_1988_);
lean_closure_set(v___f_2114_, 8, v_f_1989_);
lean_closure_set(v___f_2114_, 9, v_toBind_2108_);
v___x_2115_ = lean_apply_1(v_f_1989_, v_fvarId_2110_);
v___x_2116_ = lean_apply_4(v_toBind_2108_, lean_box(0), lean_box(0), v___x_2115_, v___f_2114_);
return v___x_2116_;
}
case 11:
{
lean_object* v_toApplicative_2117_; lean_object* v_toBind_2118_; lean_object* v_toPure_2119_; lean_object* v_fvarId_2120_; lean_object* v_n_2121_; uint8_t v_check_2122_; uint8_t v_persistent_2123_; lean_object* v_k_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___f_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; 
v_toApplicative_2117_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2118_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2118_, 2);
v_toPure_2119_ = lean_ctor_get(v_toApplicative_2117_, 1);
lean_inc(v_toPure_2119_);
v_fvarId_2120_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2120_, 2);
v_n_2121_ = lean_ctor_get(v_c_1990_, 1);
lean_inc(v_n_2121_);
v_check_2122_ = lean_ctor_get_uint8(v_c_1990_, sizeof(void*)*3);
v_persistent_2123_ = lean_ctor_get_uint8(v_c_1990_, sizeof(void*)*3 + 1);
v_k_2124_ = lean_ctor_get(v_c_1990_, 2);
lean_inc_ref(v_k_2124_);
v___x_2125_ = lean_box(v_check_2122_);
v___x_2126_ = lean_box(v_persistent_2123_);
v___x_2127_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2128_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__30___boxed), 13, 12);
lean_closure_set(v___f_2128_, 0, v_fvarId_2120_);
lean_closure_set(v___f_2128_, 1, v_n_2121_);
lean_closure_set(v___f_2128_, 2, v___x_2125_);
lean_closure_set(v___f_2128_, 3, v___x_2126_);
lean_closure_set(v___f_2128_, 4, v_toPure_2119_);
lean_closure_set(v___f_2128_, 5, v_k_2124_);
lean_closure_set(v___f_2128_, 6, v_c_1990_);
lean_closure_set(v___f_2128_, 7, v___x_2127_);
lean_closure_set(v___f_2128_, 8, v_inst_1987_);
lean_closure_set(v___f_2128_, 9, v_inst_1988_);
lean_closure_set(v___f_2128_, 10, v_f_1989_);
lean_closure_set(v___f_2128_, 11, v_toBind_2118_);
v___x_2129_ = lean_apply_1(v_f_1989_, v_fvarId_2120_);
v___x_2130_ = lean_apply_4(v_toBind_2118_, lean_box(0), lean_box(0), v___x_2129_, v___f_2128_);
return v___x_2130_;
}
case 12:
{
lean_object* v_toApplicative_2131_; lean_object* v_toBind_2132_; lean_object* v_toPure_2133_; lean_object* v_fvarId_2134_; lean_object* v_n_2135_; uint8_t v_check_2136_; uint8_t v_persistent_2137_; lean_object* v_objs_x3f_2138_; lean_object* v_k_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___f_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
v_toApplicative_2131_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2132_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2132_, 2);
v_toPure_2133_ = lean_ctor_get(v_toApplicative_2131_, 1);
lean_inc(v_toPure_2133_);
v_fvarId_2134_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2134_, 2);
v_n_2135_ = lean_ctor_get(v_c_1990_, 1);
lean_inc(v_n_2135_);
v_check_2136_ = lean_ctor_get_uint8(v_c_1990_, sizeof(void*)*4);
v_persistent_2137_ = lean_ctor_get_uint8(v_c_1990_, sizeof(void*)*4 + 1);
v_objs_x3f_2138_ = lean_ctor_get(v_c_1990_, 2);
lean_inc(v_objs_x3f_2138_);
v_k_2139_ = lean_ctor_get(v_c_1990_, 3);
lean_inc_ref(v_k_2139_);
v___x_2140_ = lean_box(v_check_2136_);
v___x_2141_ = lean_box(v_persistent_2137_);
v___x_2142_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2143_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__32___boxed), 14, 13);
lean_closure_set(v___f_2143_, 0, v_fvarId_2134_);
lean_closure_set(v___f_2143_, 1, v_n_2135_);
lean_closure_set(v___f_2143_, 2, v___x_2140_);
lean_closure_set(v___f_2143_, 3, v___x_2141_);
lean_closure_set(v___f_2143_, 4, v_objs_x3f_2138_);
lean_closure_set(v___f_2143_, 5, v_toPure_2133_);
lean_closure_set(v___f_2143_, 6, v_k_2139_);
lean_closure_set(v___f_2143_, 7, v_c_1990_);
lean_closure_set(v___f_2143_, 8, v___x_2142_);
lean_closure_set(v___f_2143_, 9, v_inst_1987_);
lean_closure_set(v___f_2143_, 10, v_inst_1988_);
lean_closure_set(v___f_2143_, 11, v_f_1989_);
lean_closure_set(v___f_2143_, 12, v_toBind_2132_);
v___x_2144_ = lean_apply_1(v_f_1989_, v_fvarId_2134_);
v___x_2145_ = lean_apply_4(v_toBind_2132_, lean_box(0), lean_box(0), v___x_2144_, v___f_2143_);
return v___x_2145_;
}
case 13:
{
lean_object* v_toApplicative_2146_; lean_object* v_toBind_2147_; lean_object* v_toPure_2148_; lean_object* v_fvarId_2149_; lean_object* v_k_2150_; lean_object* v___x_2151_; lean_object* v___f_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; 
v_toApplicative_2146_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2147_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2147_, 2);
v_toPure_2148_ = lean_ctor_get(v_toApplicative_2146_, 1);
lean_inc(v_toPure_2148_);
v_fvarId_2149_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_n(v_fvarId_2149_, 2);
v_k_2150_ = lean_ctor_get(v_c_1990_, 1);
lean_inc_ref(v_k_2150_);
v___x_2151_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
v___f_2152_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__34___boxed), 10, 9);
lean_closure_set(v___f_2152_, 0, v_fvarId_2149_);
lean_closure_set(v___f_2152_, 1, v_toPure_2148_);
lean_closure_set(v___f_2152_, 2, v_k_2150_);
lean_closure_set(v___f_2152_, 3, v_c_1990_);
lean_closure_set(v___f_2152_, 4, v___x_2151_);
lean_closure_set(v___f_2152_, 5, v_inst_1987_);
lean_closure_set(v___f_2152_, 6, v_inst_1988_);
lean_closure_set(v___f_2152_, 7, v_f_1989_);
lean_closure_set(v___f_2152_, 8, v_toBind_2147_);
v___x_2153_ = lean_apply_1(v_f_1989_, v_fvarId_2149_);
v___x_2154_ = lean_apply_4(v_toBind_2147_, lean_box(0), lean_box(0), v___x_2153_, v___f_2152_);
return v___x_2154_;
}
case 14:
{
lean_object* v_toApplicative_2155_; lean_object* v_toBind_2156_; lean_object* v_toPure_2157_; lean_object* v_results_2158_; lean_object* v_fn_2159_; lean_object* v_args_2160_; lean_object* v_k_2161_; lean_object* v___x_2162_; lean_object* v___f_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; size_t v_sz_2166_; size_t v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; 
v_toApplicative_2155_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2156_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc_n(v_toBind_2156_, 2);
v_toPure_2157_ = lean_ctor_get(v_toApplicative_2155_, 1);
v_results_2158_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_ref(v_results_2158_);
v_fn_2159_ = lean_ctor_get(v_c_1990_, 1);
lean_inc(v_fn_2159_);
v_args_2160_ = lean_ctor_get(v_c_1990_, 2);
lean_inc_ref(v_args_2160_);
v_k_2161_ = lean_ctor_get(v_c_1990_, 3);
lean_inc_ref(v_k_2161_);
lean_dec_ref_known(v_c_1990_, 4);
v___x_2162_ = lean_box(v_pu_1986_);
lean_inc(v_f_1989_);
lean_inc_ref_n(v_inst_1988_, 2);
lean_inc(v_inst_1987_);
lean_inc(v_toPure_2157_);
v___f_2163_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__36___boxed), 10, 9);
lean_closure_set(v___f_2163_, 0, v_results_2158_);
lean_closure_set(v___f_2163_, 1, v_fn_2159_);
lean_closure_set(v___f_2163_, 2, v_toPure_2157_);
lean_closure_set(v___f_2163_, 3, v___x_2162_);
lean_closure_set(v___f_2163_, 4, v_inst_1987_);
lean_closure_set(v___f_2163_, 5, v_inst_1988_);
lean_closure_set(v___f_2163_, 6, v_f_1989_);
lean_closure_set(v___f_2163_, 7, v_k_2161_);
lean_closure_set(v___f_2163_, 8, v_toBind_2156_);
v___x_2164_ = lean_box(v_pu_1986_);
v___x_2165_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Arg_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_2165_, 0, lean_box(0));
lean_closure_set(v___x_2165_, 1, v___x_2164_);
lean_closure_set(v___x_2165_, 2, v_inst_1987_);
lean_closure_set(v___x_2165_, 3, v_inst_1988_);
lean_closure_set(v___x_2165_, 4, v_f_1989_);
v_sz_2166_ = lean_array_size(v_args_2160_);
v___x_2167_ = ((size_t)0ULL);
v___x_2168_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1988_, v___x_2165_, v_sz_2166_, v___x_2167_, v_args_2160_);
v___x_2169_ = lean_apply_4(v_toBind_2156_, lean_box(0), lean_box(0), v___x_2168_, v___f_2163_);
return v___x_2169_;
}
case 15:
{
lean_object* v_toApplicative_2170_; lean_object* v_toBind_2171_; lean_object* v_toPure_2172_; lean_object* v_args_2173_; lean_object* v___f_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; size_t v_sz_2177_; size_t v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v_toApplicative_2170_ = lean_ctor_get(v_inst_1988_, 0);
v_toBind_2171_ = lean_ctor_get(v_inst_1988_, 1);
lean_inc(v_toBind_2171_);
v_toPure_2172_ = lean_ctor_get(v_toApplicative_2170_, 1);
v_args_2173_ = lean_ctor_get(v_c_1990_, 0);
lean_inc_ref(v_args_2173_);
lean_dec_ref_known(v_c_1990_, 1);
lean_inc(v_toPure_2172_);
v___f_2174_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__37), 2, 1);
lean_closure_set(v___f_2174_, 0, v_toPure_2172_);
v___x_2175_ = lean_box(v_pu_1986_);
lean_inc_ref(v_inst_1988_);
v___x_2176_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Arg_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_2176_, 0, lean_box(0));
lean_closure_set(v___x_2176_, 1, v___x_2175_);
lean_closure_set(v___x_2176_, 2, v_inst_1987_);
lean_closure_set(v___x_2176_, 3, v_inst_1988_);
lean_closure_set(v___x_2176_, 4, v_f_1989_);
v_sz_2177_ = lean_array_size(v_args_2173_);
v___x_2178_ = ((size_t)0ULL);
v___x_2179_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1988_, v___x_2176_, v_sz_2177_, v___x_2178_, v_args_2173_);
v___x_2180_ = lean_apply_4(v_toBind_2171_, lean_box(0), lean_box(0), v___x_2179_, v___f_2174_);
return v___x_2180_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___boxed(lean_object* v_pu_2181_, lean_object* v_inst_2182_, lean_object* v_inst_2183_, lean_object* v_f_2184_, lean_object* v_c_2185_){
_start:
{
uint8_t v_pu_boxed_2186_; lean_object* v_res_2187_; 
v_pu_boxed_2186_ = lean_unbox(v_pu_2181_);
v_res_2187_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_boxed_2186_, v_inst_2182_, v_inst_2183_, v_f_2184_, v_c_2185_);
return v_res_2187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___lam__10(uint8_t v_pu_2188_, lean_object* v_inst_2189_, lean_object* v_inst_2190_, lean_object* v_f_2191_, lean_object* v_x_2192_){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2193_ = lean_box(v_pu_2188_);
lean_inc_ref(v_inst_2190_);
v___x_2194_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_mapFVarM___redArg___boxed), 5, 4);
lean_closure_set(v___x_2194_, 0, v___x_2193_);
lean_closure_set(v___x_2194_, 1, v_inst_2189_);
lean_closure_set(v___x_2194_, 2, v_inst_2190_);
lean_closure_set(v___x_2194_, 3, v_f_2191_);
v___x_2195_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___redArg(v_inst_2190_, v_x_2192_, v___x_2194_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM(lean_object* v_m_2196_, uint8_t v_pu_2197_, lean_object* v_inst_2198_, lean_object* v_inst_2199_, lean_object* v_f_2200_, lean_object* v_c_2201_){
_start:
{
lean_object* v___x_2202_; 
v___x_2202_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_2197_, v_inst_2198_, v_inst_2199_, v_f_2200_, v_c_2201_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_mapFVarM___boxed(lean_object* v_m_2203_, lean_object* v_pu_2204_, lean_object* v_inst_2205_, lean_object* v_inst_2206_, lean_object* v_f_2207_, lean_object* v_c_2208_){
_start:
{
uint8_t v_pu_boxed_2209_; lean_object* v_res_2210_; 
v_pu_boxed_2209_ = lean_unbox(v_pu_2204_);
v_res_2210_ = l_Lean_Compiler_LCNF_Code_mapFVarM(v_m_2203_, v_pu_boxed_2209_, v_inst_2205_, v_inst_2206_, v_f_2207_, v_c_2208_);
return v_res_2210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__1(lean_object* v_inst_2211_, lean_object* v_f_2212_, lean_object* v_type_2213_, lean_object* v_toBind_2214_, lean_object* v___f_2215_, lean_object* v_____r_2216_){
_start:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2217_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_2211_, v_f_2212_, v_type_2213_);
v___x_2218_ = lean_apply_4(v_toBind_2214_, lean_box(0), lean_box(0), v___x_2217_, v___f_2215_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__12(lean_object* v_inst_2219_, lean_object* v_f_2220_, lean_object* v_ty_2221_, lean_object* v_toBind_2222_, lean_object* v___f_2223_, lean_object* v_____r_2224_){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; 
v___x_2225_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_2219_, v_f_2220_, v_ty_2221_);
v___x_2226_ = lean_apply_4(v_toBind_2222_, lean_box(0), lean_box(0), v___x_2225_, v___f_2223_);
return v___x_2226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__4(lean_object* v_toApplicative_2227_, lean_object* v_args_2228_, lean_object* v_inst_2229_, lean_object* v___f_2230_, lean_object* v_____r_2231_){
_start:
{
lean_object* v_toPure_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; uint8_t v___x_2236_; 
v_toPure_2232_ = lean_ctor_get(v_toApplicative_2227_, 1);
lean_inc(v_toPure_2232_);
lean_dec_ref(v_toApplicative_2227_);
v___x_2233_ = lean_unsigned_to_nat(0u);
v___x_2234_ = lean_array_get_size(v_args_2228_);
v___x_2235_ = lean_box(0);
v___x_2236_ = lean_nat_dec_lt(v___x_2233_, v___x_2234_);
if (v___x_2236_ == 0)
{
lean_object* v___x_2237_; 
lean_dec(v___f_2230_);
lean_dec_ref(v_inst_2229_);
lean_dec_ref(v_args_2228_);
v___x_2237_ = lean_apply_2(v_toPure_2232_, lean_box(0), v___x_2235_);
return v___x_2237_;
}
else
{
size_t v___x_2238_; size_t v___x_2239_; lean_object* v___x_2240_; 
lean_dec(v_toPure_2232_);
v___x_2238_ = ((size_t)0ULL);
v___x_2239_ = lean_usize_of_nat(v___x_2234_);
v___x_2240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2229_, v___f_2230_, v_args_2228_, v___x_2238_, v___x_2239_, v___x_2235_);
return v___x_2240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__3(lean_object* v_inst_2241_, lean_object* v_f_2242_, lean_object* v_x_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v___x_2245_; 
v___x_2245_ = l_Lean_Compiler_LCNF_Param_forFVarM___redArg(v_inst_2241_, v_f_2242_, v___y_2244_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__10(lean_object* v_inst_2246_, lean_object* v_f_2247_, lean_object* v_y_2248_, lean_object* v_toBind_2249_, lean_object* v___f_2250_, lean_object* v_____r_2251_){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___x_2252_ = l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(v_inst_2246_, v_f_2247_, v_y_2248_);
v___x_2253_ = lean_apply_4(v_toBind_2249_, lean_box(0), lean_box(0), v___x_2252_, v___f_2250_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__11(lean_object* v_f_2254_, lean_object* v_y_2255_, lean_object* v_toBind_2256_, lean_object* v___f_2257_, lean_object* v_____r_2258_){
_start:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2259_ = lean_apply_1(v_f_2254_, v_y_2255_);
v___x_2260_ = lean_apply_4(v_toBind_2256_, lean_box(0), lean_box(0), v___x_2259_, v___f_2257_);
return v___x_2260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__7(lean_object* v_f_2261_, lean_object* v_discr_2262_, lean_object* v_toBind_2263_, lean_object* v___f_2264_, lean_object* v_____r_2265_){
_start:
{
lean_object* v___x_2266_; lean_object* v___x_2267_; 
v___x_2266_ = lean_apply_1(v_f_2261_, v_discr_2262_);
v___x_2267_ = lean_apply_4(v_toBind_2263_, lean_box(0), lean_box(0), v___x_2266_, v___f_2264_);
return v___x_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__6(lean_object* v_toApplicative_2268_, lean_object* v_alts_2269_, lean_object* v_inst_2270_, lean_object* v___f_2271_, lean_object* v_____r_2272_){
_start:
{
lean_object* v_toPure_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; uint8_t v___x_2277_; 
v_toPure_2273_ = lean_ctor_get(v_toApplicative_2268_, 1);
lean_inc(v_toPure_2273_);
lean_dec_ref(v_toApplicative_2268_);
v___x_2274_ = lean_unsigned_to_nat(0u);
v___x_2275_ = lean_array_get_size(v_alts_2269_);
v___x_2276_ = lean_box(0);
v___x_2277_ = lean_nat_dec_lt(v___x_2274_, v___x_2275_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; 
lean_dec(v___f_2271_);
lean_dec_ref(v_inst_2270_);
lean_dec_ref(v_alts_2269_);
v___x_2278_ = lean_apply_2(v_toPure_2273_, lean_box(0), v___x_2276_);
return v___x_2278_;
}
else
{
size_t v___x_2279_; size_t v___x_2280_; lean_object* v___x_2281_; 
lean_dec(v_toPure_2273_);
v___x_2279_ = ((size_t)0ULL);
v___x_2280_ = lean_usize_of_nat(v___x_2275_);
v___x_2281_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2270_, v___f_2271_, v_alts_2269_, v___x_2279_, v___x_2280_, v___x_2276_);
return v___x_2281_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__8(lean_object* v_inst_2282_, lean_object* v_f_2283_, lean_object* v_x_2284_, lean_object* v___y_2285_){
_start:
{
lean_object* v___x_2286_; 
v___x_2286_ = l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(v_inst_2282_, v_f_2283_, v___y_2285_);
return v___x_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__5(lean_object* v_inst_2287_, lean_object* v_f_2288_, lean_object* v_x_2289_, lean_object* v___y_2290_){
_start:
{
lean_object* v___x_2291_; lean_object* v___x_2292_; 
v___x_2291_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg), 3, 2);
lean_closure_set(v___x_2291_, 0, v_inst_2287_);
lean_closure_set(v___x_2291_, 1, v_f_2288_);
v___x_2292_ = l_Lean_Compiler_LCNF_Alt_forCodeM___redArg(v___y_2290_, v___x_2291_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__2(lean_object* v_inst_2293_, lean_object* v_f_2294_, lean_object* v_value_2295_, lean_object* v_toBind_2296_, lean_object* v___f_2297_, lean_object* v_____r_2298_){
_start:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___x_2299_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_2293_, v_f_2294_, v_value_2295_);
v___x_2300_ = lean_apply_4(v_toBind_2296_, lean_box(0), lean_box(0), v___x_2299_, v___f_2297_);
return v___x_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg(lean_object* v_inst_2301_, lean_object* v_f_2302_, lean_object* v_c_2303_){
_start:
{
switch(lean_ptr_tag(v_c_2303_))
{
case 0:
{
lean_object* v_toBind_2304_; lean_object* v_decl_2305_; lean_object* v_k_2306_; lean_object* v___f_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v_toBind_2304_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc(v_toBind_2304_);
v_decl_2305_ = lean_ctor_get(v_c_2303_, 0);
lean_inc_ref(v_decl_2305_);
v_k_2306_ = lean_ctor_get(v_c_2303_, 1);
lean_inc_ref(v_k_2306_);
lean_dec_ref_known(v_c_2303_, 2);
lean_inc(v_f_2302_);
lean_inc_ref(v_inst_2301_);
v___f_2307_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2307_, 0, v_inst_2301_);
lean_closure_set(v___f_2307_, 1, v_f_2302_);
lean_closure_set(v___f_2307_, 2, v_k_2306_);
v___x_2308_ = l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg(v_inst_2301_, v_f_2302_, v_decl_2305_);
v___x_2309_ = lean_apply_4(v_toBind_2304_, lean_box(0), lean_box(0), v___x_2308_, v___f_2307_);
return v___x_2309_;
}
case 3:
{
lean_object* v_toApplicative_2310_; lean_object* v_toBind_2311_; lean_object* v_fvarId_2312_; lean_object* v_args_2313_; lean_object* v___f_2314_; lean_object* v___f_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v_toApplicative_2310_ = lean_ctor_get(v_inst_2301_, 0);
lean_inc_ref(v_toApplicative_2310_);
v_toBind_2311_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc(v_toBind_2311_);
v_fvarId_2312_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2312_);
v_args_2313_ = lean_ctor_get(v_c_2303_, 1);
lean_inc_ref(v_args_2313_);
lean_dec_ref_known(v_c_2303_, 2);
lean_inc(v_f_2302_);
lean_inc_ref(v_inst_2301_);
v___f_2314_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__8), 4, 2);
lean_closure_set(v___f_2314_, 0, v_inst_2301_);
lean_closure_set(v___f_2314_, 1, v_f_2302_);
v___f_2315_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2315_, 0, v_toApplicative_2310_);
lean_closure_set(v___f_2315_, 1, v_args_2313_);
lean_closure_set(v___f_2315_, 2, v_inst_2301_);
lean_closure_set(v___f_2315_, 3, v___f_2314_);
v___x_2316_ = lean_apply_1(v_f_2302_, v_fvarId_2312_);
v___x_2317_ = lean_apply_4(v_toBind_2311_, lean_box(0), lean_box(0), v___x_2316_, v___f_2315_);
return v___x_2317_;
}
case 4:
{
lean_object* v_cases_2318_; lean_object* v_toApplicative_2319_; lean_object* v_toBind_2320_; lean_object* v_resultType_2321_; lean_object* v_discr_2322_; lean_object* v_alts_2323_; lean_object* v___f_2324_; lean_object* v___f_2325_; lean_object* v___f_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v_cases_2318_ = lean_ctor_get(v_c_2303_, 0);
lean_inc_ref(v_cases_2318_);
lean_dec_ref_known(v_c_2303_, 1);
v_toApplicative_2319_ = lean_ctor_get(v_inst_2301_, 0);
v_toBind_2320_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc_n(v_toBind_2320_, 2);
v_resultType_2321_ = lean_ctor_get(v_cases_2318_, 1);
lean_inc_ref(v_resultType_2321_);
v_discr_2322_ = lean_ctor_get(v_cases_2318_, 2);
lean_inc(v_discr_2322_);
v_alts_2323_ = lean_ctor_get(v_cases_2318_, 3);
lean_inc_ref(v_alts_2323_);
lean_dec_ref(v_cases_2318_);
lean_inc_n(v_f_2302_, 2);
lean_inc_ref_n(v_inst_2301_, 2);
v___f_2324_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__5), 4, 2);
lean_closure_set(v___f_2324_, 0, v_inst_2301_);
lean_closure_set(v___f_2324_, 1, v_f_2302_);
lean_inc_ref(v_toApplicative_2319_);
v___f_2325_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__6), 5, 4);
lean_closure_set(v___f_2325_, 0, v_toApplicative_2319_);
lean_closure_set(v___f_2325_, 1, v_alts_2323_);
lean_closure_set(v___f_2325_, 2, v_inst_2301_);
lean_closure_set(v___f_2325_, 3, v___f_2324_);
v___f_2326_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__7), 5, 4);
lean_closure_set(v___f_2326_, 0, v_f_2302_);
lean_closure_set(v___f_2326_, 1, v_discr_2322_);
lean_closure_set(v___f_2326_, 2, v_toBind_2320_);
lean_closure_set(v___f_2326_, 3, v___f_2325_);
v___x_2327_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_2301_, v_f_2302_, v_resultType_2321_);
v___x_2328_ = lean_apply_4(v_toBind_2320_, lean_box(0), lean_box(0), v___x_2327_, v___f_2326_);
return v___x_2328_;
}
case 5:
{
lean_object* v_fvarId_2329_; lean_object* v___x_2330_; 
lean_dec_ref(v_inst_2301_);
v_fvarId_2329_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2329_);
lean_dec_ref_known(v_c_2303_, 1);
v___x_2330_ = lean_apply_1(v_f_2302_, v_fvarId_2329_);
return v___x_2330_;
}
case 6:
{
lean_object* v_type_2331_; lean_object* v___x_2332_; 
v_type_2331_ = lean_ctor_get(v_c_2303_, 0);
lean_inc_ref(v_type_2331_);
lean_dec_ref_known(v_c_2303_, 1);
v___x_2332_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_2301_, v_f_2302_, v_type_2331_);
return v___x_2332_;
}
case 7:
{
lean_object* v_toBind_2333_; lean_object* v_fvarId_2334_; lean_object* v_y_2335_; lean_object* v_k_2336_; lean_object* v___f_2337_; lean_object* v___f_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; 
v_toBind_2333_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc_n(v_toBind_2333_, 2);
v_fvarId_2334_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2334_);
v_y_2335_ = lean_ctor_get(v_c_2303_, 2);
lean_inc(v_y_2335_);
v_k_2336_ = lean_ctor_get(v_c_2303_, 3);
lean_inc_ref(v_k_2336_);
lean_dec_ref_known(v_c_2303_, 4);
lean_inc_n(v_f_2302_, 2);
lean_inc_ref(v_inst_2301_);
v___f_2337_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2337_, 0, v_inst_2301_);
lean_closure_set(v___f_2337_, 1, v_f_2302_);
lean_closure_set(v___f_2337_, 2, v_k_2336_);
v___f_2338_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__10), 6, 5);
lean_closure_set(v___f_2338_, 0, v_inst_2301_);
lean_closure_set(v___f_2338_, 1, v_f_2302_);
lean_closure_set(v___f_2338_, 2, v_y_2335_);
lean_closure_set(v___f_2338_, 3, v_toBind_2333_);
lean_closure_set(v___f_2338_, 4, v___f_2337_);
v___x_2339_ = lean_apply_1(v_f_2302_, v_fvarId_2334_);
v___x_2340_ = lean_apply_4(v_toBind_2333_, lean_box(0), lean_box(0), v___x_2339_, v___f_2338_);
return v___x_2340_;
}
case 8:
{
lean_object* v_toBind_2341_; lean_object* v_fvarId_2342_; lean_object* v_y_2343_; lean_object* v_k_2344_; lean_object* v___f_2345_; lean_object* v___f_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; 
v_toBind_2341_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc_n(v_toBind_2341_, 2);
v_fvarId_2342_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2342_);
v_y_2343_ = lean_ctor_get(v_c_2303_, 2);
lean_inc(v_y_2343_);
v_k_2344_ = lean_ctor_get(v_c_2303_, 3);
lean_inc_ref(v_k_2344_);
lean_dec_ref_known(v_c_2303_, 4);
lean_inc_n(v_f_2302_, 2);
v___f_2345_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2345_, 0, v_inst_2301_);
lean_closure_set(v___f_2345_, 1, v_f_2302_);
lean_closure_set(v___f_2345_, 2, v_k_2344_);
v___f_2346_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__11), 5, 4);
lean_closure_set(v___f_2346_, 0, v_f_2302_);
lean_closure_set(v___f_2346_, 1, v_y_2343_);
lean_closure_set(v___f_2346_, 2, v_toBind_2341_);
lean_closure_set(v___f_2346_, 3, v___f_2345_);
v___x_2347_ = lean_apply_1(v_f_2302_, v_fvarId_2342_);
v___x_2348_ = lean_apply_4(v_toBind_2341_, lean_box(0), lean_box(0), v___x_2347_, v___f_2346_);
return v___x_2348_;
}
case 9:
{
lean_object* v_toBind_2349_; lean_object* v_fvarId_2350_; lean_object* v_y_2351_; lean_object* v_ty_2352_; lean_object* v_k_2353_; lean_object* v___f_2354_; lean_object* v___f_2355_; lean_object* v___f_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; 
v_toBind_2349_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc_n(v_toBind_2349_, 3);
v_fvarId_2350_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2350_);
v_y_2351_ = lean_ctor_get(v_c_2303_, 3);
lean_inc(v_y_2351_);
v_ty_2352_ = lean_ctor_get(v_c_2303_, 4);
lean_inc_ref(v_ty_2352_);
v_k_2353_ = lean_ctor_get(v_c_2303_, 5);
lean_inc_ref(v_k_2353_);
lean_dec_ref_known(v_c_2303_, 6);
lean_inc_n(v_f_2302_, 3);
lean_inc_ref(v_inst_2301_);
v___f_2354_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2354_, 0, v_inst_2301_);
lean_closure_set(v___f_2354_, 1, v_f_2302_);
lean_closure_set(v___f_2354_, 2, v_k_2353_);
v___f_2355_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__12), 6, 5);
lean_closure_set(v___f_2355_, 0, v_inst_2301_);
lean_closure_set(v___f_2355_, 1, v_f_2302_);
lean_closure_set(v___f_2355_, 2, v_ty_2352_);
lean_closure_set(v___f_2355_, 3, v_toBind_2349_);
lean_closure_set(v___f_2355_, 4, v___f_2354_);
v___f_2356_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__11), 5, 4);
lean_closure_set(v___f_2356_, 0, v_f_2302_);
lean_closure_set(v___f_2356_, 1, v_y_2351_);
lean_closure_set(v___f_2356_, 2, v_toBind_2349_);
lean_closure_set(v___f_2356_, 3, v___f_2355_);
v___x_2357_ = lean_apply_1(v_f_2302_, v_fvarId_2350_);
v___x_2358_ = lean_apply_4(v_toBind_2349_, lean_box(0), lean_box(0), v___x_2357_, v___f_2356_);
return v___x_2358_;
}
case 10:
{
lean_object* v_toBind_2359_; lean_object* v_fvarId_2360_; lean_object* v_k_2361_; lean_object* v___f_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
v_toBind_2359_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc(v_toBind_2359_);
v_fvarId_2360_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2360_);
v_k_2361_ = lean_ctor_get(v_c_2303_, 2);
lean_inc_ref(v_k_2361_);
lean_dec_ref_known(v_c_2303_, 3);
lean_inc(v_f_2302_);
v___f_2362_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2362_, 0, v_inst_2301_);
lean_closure_set(v___f_2362_, 1, v_f_2302_);
lean_closure_set(v___f_2362_, 2, v_k_2361_);
v___x_2363_ = lean_apply_1(v_f_2302_, v_fvarId_2360_);
v___x_2364_ = lean_apply_4(v_toBind_2359_, lean_box(0), lean_box(0), v___x_2363_, v___f_2362_);
return v___x_2364_;
}
case 11:
{
lean_object* v_toBind_2365_; lean_object* v_fvarId_2366_; lean_object* v_k_2367_; lean_object* v___f_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; 
v_toBind_2365_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc(v_toBind_2365_);
v_fvarId_2366_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2366_);
v_k_2367_ = lean_ctor_get(v_c_2303_, 2);
lean_inc_ref(v_k_2367_);
lean_dec_ref_known(v_c_2303_, 3);
lean_inc(v_f_2302_);
v___f_2368_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2368_, 0, v_inst_2301_);
lean_closure_set(v___f_2368_, 1, v_f_2302_);
lean_closure_set(v___f_2368_, 2, v_k_2367_);
v___x_2369_ = lean_apply_1(v_f_2302_, v_fvarId_2366_);
v___x_2370_ = lean_apply_4(v_toBind_2365_, lean_box(0), lean_box(0), v___x_2369_, v___f_2368_);
return v___x_2370_;
}
case 12:
{
lean_object* v_toBind_2371_; lean_object* v_fvarId_2372_; lean_object* v_k_2373_; lean_object* v___f_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; 
v_toBind_2371_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc(v_toBind_2371_);
v_fvarId_2372_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2372_);
v_k_2373_ = lean_ctor_get(v_c_2303_, 3);
lean_inc_ref(v_k_2373_);
lean_dec_ref_known(v_c_2303_, 4);
lean_inc(v_f_2302_);
v___f_2374_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2374_, 0, v_inst_2301_);
lean_closure_set(v___f_2374_, 1, v_f_2302_);
lean_closure_set(v___f_2374_, 2, v_k_2373_);
v___x_2375_ = lean_apply_1(v_f_2302_, v_fvarId_2372_);
v___x_2376_ = lean_apply_4(v_toBind_2371_, lean_box(0), lean_box(0), v___x_2375_, v___f_2374_);
return v___x_2376_;
}
case 13:
{
lean_object* v_toBind_2377_; lean_object* v_fvarId_2378_; lean_object* v_k_2379_; lean_object* v___f_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; 
v_toBind_2377_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc(v_toBind_2377_);
v_fvarId_2378_ = lean_ctor_get(v_c_2303_, 0);
lean_inc(v_fvarId_2378_);
v_k_2379_ = lean_ctor_get(v_c_2303_, 1);
lean_inc_ref(v_k_2379_);
lean_dec_ref_known(v_c_2303_, 2);
lean_inc(v_f_2302_);
v___f_2380_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2380_, 0, v_inst_2301_);
lean_closure_set(v___f_2380_, 1, v_f_2302_);
lean_closure_set(v___f_2380_, 2, v_k_2379_);
v___x_2381_ = lean_apply_1(v_f_2302_, v_fvarId_2378_);
v___x_2382_ = lean_apply_4(v_toBind_2377_, lean_box(0), lean_box(0), v___x_2381_, v___f_2380_);
return v___x_2382_;
}
case 14:
{
lean_object* v_toApplicative_2383_; lean_object* v_toBind_2384_; lean_object* v_args_2385_; lean_object* v_k_2386_; lean_object* v_toPure_2387_; lean_object* v___f_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; uint8_t v___x_2392_; 
v_toApplicative_2383_ = lean_ctor_get(v_inst_2301_, 0);
v_toBind_2384_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc(v_toBind_2384_);
v_args_2385_ = lean_ctor_get(v_c_2303_, 2);
lean_inc_ref(v_args_2385_);
v_k_2386_ = lean_ctor_get(v_c_2303_, 3);
lean_inc_ref(v_k_2386_);
lean_dec_ref_known(v_c_2303_, 4);
v_toPure_2387_ = lean_ctor_get(v_toApplicative_2383_, 1);
lean_inc(v_f_2302_);
lean_inc_ref(v_inst_2301_);
v___f_2388_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2388_, 0, v_inst_2301_);
lean_closure_set(v___f_2388_, 1, v_f_2302_);
lean_closure_set(v___f_2388_, 2, v_k_2386_);
v___x_2389_ = lean_unsigned_to_nat(0u);
v___x_2390_ = lean_array_get_size(v_args_2385_);
v___x_2391_ = lean_box(0);
v___x_2392_ = lean_nat_dec_lt(v___x_2389_, v___x_2390_);
if (v___x_2392_ == 0)
{
lean_object* v___x_2393_; lean_object* v___x_2394_; 
lean_inc(v_toPure_2387_);
lean_dec_ref(v_args_2385_);
lean_dec(v_f_2302_);
lean_dec_ref(v_inst_2301_);
v___x_2393_ = lean_apply_2(v_toPure_2387_, lean_box(0), v___x_2391_);
v___x_2394_ = lean_apply_4(v_toBind_2384_, lean_box(0), lean_box(0), v___x_2393_, v___f_2388_);
return v___x_2394_;
}
else
{
lean_object* v___f_2395_; size_t v___x_2396_; size_t v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
lean_inc_ref(v_inst_2301_);
v___f_2395_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__8), 4, 2);
lean_closure_set(v___f_2395_, 0, v_inst_2301_);
lean_closure_set(v___f_2395_, 1, v_f_2302_);
v___x_2396_ = ((size_t)0ULL);
v___x_2397_ = lean_usize_of_nat(v___x_2390_);
v___x_2398_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2301_, v___f_2395_, v_args_2385_, v___x_2396_, v___x_2397_, v___x_2391_);
v___x_2399_ = lean_apply_4(v_toBind_2384_, lean_box(0), lean_box(0), v___x_2398_, v___f_2388_);
return v___x_2399_;
}
}
case 15:
{
lean_object* v_toApplicative_2400_; lean_object* v_args_2401_; lean_object* v_toPure_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; uint8_t v___x_2406_; 
v_toApplicative_2400_ = lean_ctor_get(v_inst_2301_, 0);
v_args_2401_ = lean_ctor_get(v_c_2303_, 0);
lean_inc_ref(v_args_2401_);
lean_dec_ref_known(v_c_2303_, 1);
v_toPure_2402_ = lean_ctor_get(v_toApplicative_2400_, 1);
v___x_2403_ = lean_unsigned_to_nat(0u);
v___x_2404_ = lean_array_get_size(v_args_2401_);
v___x_2405_ = lean_box(0);
v___x_2406_ = lean_nat_dec_lt(v___x_2403_, v___x_2404_);
if (v___x_2406_ == 0)
{
lean_object* v___x_2407_; 
lean_inc(v_toPure_2402_);
lean_dec_ref(v_args_2401_);
lean_dec(v_f_2302_);
lean_dec_ref(v_inst_2301_);
v___x_2407_ = lean_apply_2(v_toPure_2402_, lean_box(0), v___x_2405_);
return v___x_2407_;
}
else
{
lean_object* v___f_2408_; size_t v___x_2409_; size_t v___x_2410_; lean_object* v___x_2411_; 
lean_inc_ref(v_inst_2301_);
v___f_2408_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__8), 4, 2);
lean_closure_set(v___f_2408_, 0, v_inst_2301_);
lean_closure_set(v___f_2408_, 1, v_f_2302_);
v___x_2409_ = ((size_t)0ULL);
v___x_2410_ = lean_usize_of_nat(v___x_2404_);
v___x_2411_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2301_, v___f_2408_, v_args_2401_, v___x_2409_, v___x_2410_, v___x_2405_);
return v___x_2411_;
}
}
default: 
{
lean_object* v_decl_2412_; lean_object* v_toApplicative_2413_; lean_object* v_toBind_2414_; lean_object* v_k_2415_; lean_object* v_params_2416_; lean_object* v_type_2417_; lean_object* v_value_2418_; lean_object* v_toPure_2419_; lean_object* v___f_2420_; lean_object* v___f_2421_; lean_object* v___f_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; uint8_t v___x_2426_; 
v_decl_2412_ = lean_ctor_get(v_c_2303_, 0);
lean_inc_ref(v_decl_2412_);
v_toApplicative_2413_ = lean_ctor_get(v_inst_2301_, 0);
v_toBind_2414_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc_n(v_toBind_2414_, 3);
v_k_2415_ = lean_ctor_get(v_c_2303_, 1);
lean_inc_ref(v_k_2415_);
lean_dec_ref(v_c_2303_);
v_params_2416_ = lean_ctor_get(v_decl_2412_, 2);
lean_inc_ref(v_params_2416_);
v_type_2417_ = lean_ctor_get(v_decl_2412_, 3);
lean_inc_ref(v_type_2417_);
v_value_2418_ = lean_ctor_get(v_decl_2412_, 4);
lean_inc_ref(v_value_2418_);
lean_dec_ref(v_decl_2412_);
v_toPure_2419_ = lean_ctor_get(v_toApplicative_2413_, 1);
lean_inc_n(v_f_2302_, 3);
lean_inc_ref_n(v_inst_2301_, 3);
v___f_2420_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2420_, 0, v_inst_2301_);
lean_closure_set(v___f_2420_, 1, v_f_2302_);
lean_closure_set(v___f_2420_, 2, v_k_2415_);
v___f_2421_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__2), 6, 5);
lean_closure_set(v___f_2421_, 0, v_inst_2301_);
lean_closure_set(v___f_2421_, 1, v_f_2302_);
lean_closure_set(v___f_2421_, 2, v_value_2418_);
lean_closure_set(v___f_2421_, 3, v_toBind_2414_);
lean_closure_set(v___f_2421_, 4, v___f_2420_);
v___f_2422_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__1), 6, 5);
lean_closure_set(v___f_2422_, 0, v_inst_2301_);
lean_closure_set(v___f_2422_, 1, v_f_2302_);
lean_closure_set(v___f_2422_, 2, v_type_2417_);
lean_closure_set(v___f_2422_, 3, v_toBind_2414_);
lean_closure_set(v___f_2422_, 4, v___f_2421_);
v___x_2423_ = lean_unsigned_to_nat(0u);
v___x_2424_ = lean_array_get_size(v_params_2416_);
v___x_2425_ = lean_box(0);
v___x_2426_ = lean_nat_dec_lt(v___x_2423_, v___x_2424_);
if (v___x_2426_ == 0)
{
lean_object* v___x_2427_; lean_object* v___x_2428_; 
lean_inc(v_toPure_2419_);
lean_dec_ref(v_params_2416_);
lean_dec(v_f_2302_);
lean_dec_ref(v_inst_2301_);
v___x_2427_ = lean_apply_2(v_toPure_2419_, lean_box(0), v___x_2425_);
v___x_2428_ = lean_apply_4(v_toBind_2414_, lean_box(0), lean_box(0), v___x_2427_, v___f_2422_);
return v___x_2428_;
}
else
{
lean_object* v___f_2429_; size_t v___x_2430_; size_t v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; 
lean_inc_ref(v_inst_2301_);
v___f_2429_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2429_, 0, v_inst_2301_);
lean_closure_set(v___f_2429_, 1, v_f_2302_);
v___x_2430_ = ((size_t)0ULL);
v___x_2431_ = lean_usize_of_nat(v___x_2424_);
v___x_2432_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2301_, v___f_2429_, v_params_2416_, v___x_2430_, v___x_2431_, v___x_2425_);
v___x_2433_ = lean_apply_4(v_toBind_2414_, lean_box(0), lean_box(0), v___x_2432_, v___f_2422_);
return v___x_2433_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___redArg___lam__0(lean_object* v_inst_2434_, lean_object* v_f_2435_, lean_object* v_k_2436_, lean_object* v_____r_2437_){
_start:
{
lean_object* v___x_2438_; 
v___x_2438_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_2434_, v_f_2435_, v_k_2436_);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM(lean_object* v_m_2439_, uint8_t v_pu_2440_, lean_object* v_inst_2441_, lean_object* v_f_2442_, lean_object* v_c_2443_){
_start:
{
lean_object* v___x_2444_; 
v___x_2444_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_2441_, v_f_2442_, v_c_2443_);
return v___x_2444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___boxed(lean_object* v_m_2445_, lean_object* v_pu_2446_, lean_object* v_inst_2447_, lean_object* v_f_2448_, lean_object* v_c_2449_){
_start:
{
uint8_t v_pu_boxed_2450_; lean_object* v_res_2451_; 
v_pu_boxed_2450_ = lean_unbox(v_pu_2446_);
v_res_2451_ = l_Lean_Compiler_LCNF_Code_forFVarM(v_m_2445_, v_pu_boxed_2450_, v_inst_2447_, v_f_2448_, v_c_2449_);
return v_res_2451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__0(uint8_t v_pu_2452_, lean_object* v_m_2453_, lean_object* v_inst_2454_, lean_object* v_inst_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_){
_start:
{
lean_object* v___x_2458_; 
v___x_2458_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_2452_, v_inst_2454_, v_inst_2455_, v___y_2456_, v___y_2457_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__0___boxed(lean_object* v_pu_2459_, lean_object* v_m_2460_, lean_object* v_inst_2461_, lean_object* v_inst_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_){
_start:
{
uint8_t v_pu_boxed_2465_; lean_object* v_res_2466_; 
v_pu_boxed_2465_ = lean_unbox(v_pu_2459_);
v_res_2466_ = l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__0(v_pu_boxed_2465_, v_m_2460_, v_inst_2461_, v_inst_2462_, v___y_2463_, v___y_2464_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__1(lean_object* v_m_2467_, lean_object* v_inst_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v___x_2471_; 
v___x_2471_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_2468_, v___y_2469_, v___y_2470_);
return v___x_2471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode(uint8_t v_pu_2473_){
_start:
{
lean_object* v___x_2474_; lean_object* v___f_2475_; lean_object* v___f_2476_; lean_object* v___x_2477_; 
v___x_2474_ = lean_box(v_pu_2473_);
v___f_2475_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCode___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2475_, 0, v___x_2474_);
v___f_2476_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarCode___closed__0));
v___x_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___f_2475_);
lean_ctor_set(v___x_2477_, 1, v___f_2476_);
return v___x_2477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCode___boxed(lean_object* v_pu_2478_){
_start:
{
uint8_t v_pu_boxed_2479_; lean_object* v_res_2480_; 
v_pu_boxed_2479_ = lean_unbox(v_pu_2478_);
v_res_2480_ = l_Lean_Compiler_LCNF_instTraverseFVarCode(v_pu_boxed_2479_);
return v_res_2480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__0(uint8_t v_pu_2481_, lean_object* v_decl_2482_, lean_object* v_____do__lift_2483_, lean_object* v_params_2484_, lean_object* v_inst_2485_, lean_object* v_____do__lift_2486_){
_start:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2487_ = lean_box(v_pu_2481_);
v___x_2488_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed), 10, 5);
lean_closure_set(v___x_2488_, 0, v___x_2487_);
lean_closure_set(v___x_2488_, 1, v_decl_2482_);
lean_closure_set(v___x_2488_, 2, v_____do__lift_2483_);
lean_closure_set(v___x_2488_, 3, v_params_2484_);
lean_closure_set(v___x_2488_, 4, v_____do__lift_2486_);
v___x_2489_ = lean_apply_2(v_inst_2485_, lean_box(0), v___x_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__0___boxed(lean_object* v_pu_2490_, lean_object* v_decl_2491_, lean_object* v_____do__lift_2492_, lean_object* v_params_2493_, lean_object* v_inst_2494_, lean_object* v_____do__lift_2495_){
_start:
{
uint8_t v_pu_boxed_2496_; lean_object* v_res_2497_; 
v_pu_boxed_2496_ = lean_unbox(v_pu_2490_);
v_res_2497_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__0(v_pu_boxed_2496_, v_decl_2491_, v_____do__lift_2492_, v_params_2493_, v_inst_2494_, v_____do__lift_2495_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__1(uint8_t v_pu_2498_, lean_object* v_decl_2499_, lean_object* v_params_2500_, lean_object* v_inst_2501_, lean_object* v_inst_2502_, lean_object* v_f_2503_, lean_object* v_value_2504_, lean_object* v_toBind_2505_, lean_object* v_____do__lift_2506_){
_start:
{
lean_object* v___x_2507_; lean_object* v___f_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2507_ = lean_box(v_pu_2498_);
lean_inc(v_inst_2501_);
v___f_2508_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2508_, 0, v___x_2507_);
lean_closure_set(v___f_2508_, 1, v_decl_2499_);
lean_closure_set(v___f_2508_, 2, v_____do__lift_2506_);
lean_closure_set(v___f_2508_, 3, v_params_2500_);
lean_closure_set(v___f_2508_, 4, v_inst_2501_);
v___x_2509_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_2498_, v_inst_2501_, v_inst_2502_, v_f_2503_, v_value_2504_);
v___x_2510_ = lean_apply_4(v_toBind_2505_, lean_box(0), lean_box(0), v___x_2509_, v___f_2508_);
return v___x_2510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__1___boxed(lean_object* v_pu_2511_, lean_object* v_decl_2512_, lean_object* v_params_2513_, lean_object* v_inst_2514_, lean_object* v_inst_2515_, lean_object* v_f_2516_, lean_object* v_value_2517_, lean_object* v_toBind_2518_, lean_object* v_____do__lift_2519_){
_start:
{
uint8_t v_pu_boxed_2520_; lean_object* v_res_2521_; 
v_pu_boxed_2520_ = lean_unbox(v_pu_2511_);
v_res_2521_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__1(v_pu_boxed_2520_, v_decl_2512_, v_params_2513_, v_inst_2514_, v_inst_2515_, v_f_2516_, v_value_2517_, v_toBind_2518_, v_____do__lift_2519_);
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__2(uint8_t v_pu_2522_, lean_object* v_decl_2523_, lean_object* v_inst_2524_, lean_object* v_inst_2525_, lean_object* v_f_2526_, lean_object* v_value_2527_, lean_object* v_toBind_2528_, lean_object* v_type_2529_, lean_object* v_params_2530_){
_start:
{
lean_object* v___x_2531_; lean_object* v___f_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2531_ = lean_box(v_pu_2522_);
lean_inc(v_toBind_2528_);
lean_inc(v_f_2526_);
lean_inc_ref(v_inst_2525_);
v___f_2532_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_2532_, 0, v___x_2531_);
lean_closure_set(v___f_2532_, 1, v_decl_2523_);
lean_closure_set(v___f_2532_, 2, v_params_2530_);
lean_closure_set(v___f_2532_, 3, v_inst_2524_);
lean_closure_set(v___f_2532_, 4, v_inst_2525_);
lean_closure_set(v___f_2532_, 5, v_f_2526_);
lean_closure_set(v___f_2532_, 6, v_value_2527_);
lean_closure_set(v___f_2532_, 7, v_toBind_2528_);
v___x_2533_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_2525_, v_f_2526_, v_type_2529_);
v___x_2534_ = lean_apply_4(v_toBind_2528_, lean_box(0), lean_box(0), v___x_2533_, v___f_2532_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__2___boxed(lean_object* v_pu_2535_, lean_object* v_decl_2536_, lean_object* v_inst_2537_, lean_object* v_inst_2538_, lean_object* v_f_2539_, lean_object* v_value_2540_, lean_object* v_toBind_2541_, lean_object* v_type_2542_, lean_object* v_params_2543_){
_start:
{
uint8_t v_pu_boxed_2544_; lean_object* v_res_2545_; 
v_pu_boxed_2544_ = lean_unbox(v_pu_2535_);
v_res_2545_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__2(v_pu_boxed_2544_, v_decl_2536_, v_inst_2537_, v_inst_2538_, v_f_2539_, v_value_2540_, v_toBind_2541_, v_type_2542_, v_params_2543_);
return v_res_2545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg(uint8_t v_pu_2546_, lean_object* v_inst_2547_, lean_object* v_inst_2548_, lean_object* v_f_2549_, lean_object* v_decl_2550_){
_start:
{
lean_object* v_toBind_2551_; lean_object* v_params_2552_; lean_object* v_type_2553_; lean_object* v_value_2554_; lean_object* v___x_2555_; lean_object* v___f_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; size_t v_sz_2559_; size_t v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; 
v_toBind_2551_ = lean_ctor_get(v_inst_2548_, 1);
lean_inc_n(v_toBind_2551_, 2);
v_params_2552_ = lean_ctor_get(v_decl_2550_, 2);
lean_inc_ref(v_params_2552_);
v_type_2553_ = lean_ctor_get(v_decl_2550_, 3);
lean_inc_ref(v_type_2553_);
v_value_2554_ = lean_ctor_get(v_decl_2550_, 4);
lean_inc_ref(v_value_2554_);
v___x_2555_ = lean_box(v_pu_2546_);
lean_inc(v_f_2549_);
lean_inc_ref_n(v_inst_2548_, 2);
lean_inc(v_inst_2547_);
v___f_2556_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2556_, 0, v___x_2555_);
lean_closure_set(v___f_2556_, 1, v_decl_2550_);
lean_closure_set(v___f_2556_, 2, v_inst_2547_);
lean_closure_set(v___f_2556_, 3, v_inst_2548_);
lean_closure_set(v___f_2556_, 4, v_f_2549_);
lean_closure_set(v___f_2556_, 5, v_value_2554_);
lean_closure_set(v___f_2556_, 6, v_toBind_2551_);
lean_closure_set(v___f_2556_, 7, v_type_2553_);
v___x_2557_ = lean_box(v_pu_2546_);
v___x_2558_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Param_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_2558_, 0, lean_box(0));
lean_closure_set(v___x_2558_, 1, v___x_2557_);
lean_closure_set(v___x_2558_, 2, v_inst_2547_);
lean_closure_set(v___x_2558_, 3, v_inst_2548_);
lean_closure_set(v___x_2558_, 4, v_f_2549_);
v_sz_2559_ = lean_array_size(v_params_2552_);
v___x_2560_ = ((size_t)0ULL);
v___x_2561_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2548_, v___x_2558_, v_sz_2559_, v___x_2560_, v_params_2552_);
v___x_2562_ = lean_apply_4(v_toBind_2551_, lean_box(0), lean_box(0), v___x_2561_, v___f_2556_);
return v___x_2562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg___boxed(lean_object* v_pu_2563_, lean_object* v_inst_2564_, lean_object* v_inst_2565_, lean_object* v_f_2566_, lean_object* v_decl_2567_){
_start:
{
uint8_t v_pu_boxed_2568_; lean_object* v_res_2569_; 
v_pu_boxed_2568_ = lean_unbox(v_pu_2563_);
v_res_2569_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg(v_pu_boxed_2568_, v_inst_2564_, v_inst_2565_, v_f_2566_, v_decl_2567_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM(lean_object* v_m_2570_, uint8_t v_pu_2571_, lean_object* v_inst_2572_, lean_object* v_inst_2573_, lean_object* v_f_2574_, lean_object* v_decl_2575_){
_start:
{
lean_object* v___x_2576_; 
v___x_2576_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg(v_pu_2571_, v_inst_2572_, v_inst_2573_, v_f_2574_, v_decl_2575_);
return v___x_2576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_mapFVarM___boxed(lean_object* v_m_2577_, lean_object* v_pu_2578_, lean_object* v_inst_2579_, lean_object* v_inst_2580_, lean_object* v_f_2581_, lean_object* v_decl_2582_){
_start:
{
uint8_t v_pu_boxed_2583_; lean_object* v_res_2584_; 
v_pu_boxed_2583_ = lean_unbox(v_pu_2578_);
v_res_2584_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM(v_m_2577_, v_pu_boxed_2583_, v_inst_2579_, v_inst_2580_, v_f_2581_, v_decl_2582_);
return v_res_2584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__0(lean_object* v_inst_2585_, lean_object* v_f_2586_, lean_object* v_value_2587_, lean_object* v_____r_2588_){
_start:
{
lean_object* v___x_2589_; 
v___x_2589_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_2585_, v_f_2586_, v_value_2587_);
return v___x_2589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__1(lean_object* v_inst_2590_, lean_object* v_f_2591_, lean_object* v_type_2592_, lean_object* v_toBind_2593_, lean_object* v___f_2594_, lean_object* v_____r_2595_){
_start:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2596_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_2590_, v_f_2591_, v_type_2592_);
v___x_2597_ = lean_apply_4(v_toBind_2593_, lean_box(0), lean_box(0), v___x_2596_, v___f_2594_);
return v___x_2597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__2(lean_object* v_inst_2598_, lean_object* v_f_2599_, lean_object* v_x_2600_, lean_object* v___y_2601_){
_start:
{
lean_object* v___x_2602_; 
v___x_2602_ = l_Lean_Compiler_LCNF_Param_forFVarM___redArg(v_inst_2598_, v_f_2599_, v___y_2601_);
return v___x_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg(lean_object* v_inst_2603_, lean_object* v_f_2604_, lean_object* v_decl_2605_){
_start:
{
lean_object* v_toApplicative_2606_; lean_object* v_toBind_2607_; lean_object* v_params_2608_; lean_object* v_type_2609_; lean_object* v_value_2610_; lean_object* v_toPure_2611_; lean_object* v___f_2612_; lean_object* v___f_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; uint8_t v___x_2617_; 
v_toApplicative_2606_ = lean_ctor_get(v_inst_2603_, 0);
v_toBind_2607_ = lean_ctor_get(v_inst_2603_, 1);
lean_inc_n(v_toBind_2607_, 2);
v_params_2608_ = lean_ctor_get(v_decl_2605_, 2);
lean_inc_ref(v_params_2608_);
v_type_2609_ = lean_ctor_get(v_decl_2605_, 3);
lean_inc_ref(v_type_2609_);
v_value_2610_ = lean_ctor_get(v_decl_2605_, 4);
lean_inc_ref(v_value_2610_);
lean_dec_ref(v_decl_2605_);
v_toPure_2611_ = lean_ctor_get(v_toApplicative_2606_, 1);
lean_inc_n(v_f_2604_, 2);
lean_inc_ref_n(v_inst_2603_, 2);
v___f_2612_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2612_, 0, v_inst_2603_);
lean_closure_set(v___f_2612_, 1, v_f_2604_);
lean_closure_set(v___f_2612_, 2, v_value_2610_);
v___f_2613_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__1), 6, 5);
lean_closure_set(v___f_2613_, 0, v_inst_2603_);
lean_closure_set(v___f_2613_, 1, v_f_2604_);
lean_closure_set(v___f_2613_, 2, v_type_2609_);
lean_closure_set(v___f_2613_, 3, v_toBind_2607_);
lean_closure_set(v___f_2613_, 4, v___f_2612_);
v___x_2614_ = lean_unsigned_to_nat(0u);
v___x_2615_ = lean_array_get_size(v_params_2608_);
v___x_2616_ = lean_box(0);
v___x_2617_ = lean_nat_dec_lt(v___x_2614_, v___x_2615_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; lean_object* v___x_2619_; 
lean_inc(v_toPure_2611_);
lean_dec_ref(v_params_2608_);
lean_dec(v_f_2604_);
lean_dec_ref(v_inst_2603_);
v___x_2618_ = lean_apply_2(v_toPure_2611_, lean_box(0), v___x_2616_);
v___x_2619_ = lean_apply_4(v_toBind_2607_, lean_box(0), lean_box(0), v___x_2618_, v___f_2613_);
return v___x_2619_;
}
else
{
lean_object* v___f_2620_; size_t v___x_2621_; size_t v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
lean_inc_ref(v_inst_2603_);
v___f_2620_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__2), 4, 2);
lean_closure_set(v___f_2620_, 0, v_inst_2603_);
lean_closure_set(v___f_2620_, 1, v_f_2604_);
v___x_2621_ = ((size_t)0ULL);
v___x_2622_ = lean_usize_of_nat(v___x_2615_);
v___x_2623_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2603_, v___f_2620_, v_params_2608_, v___x_2621_, v___x_2622_, v___x_2616_);
v___x_2624_ = lean_apply_4(v_toBind_2607_, lean_box(0), lean_box(0), v___x_2623_, v___f_2613_);
return v___x_2624_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM(lean_object* v_m_2625_, uint8_t v_pu_2626_, lean_object* v_inst_2627_, lean_object* v_f_2628_, lean_object* v_decl_2629_){
_start:
{
lean_object* v___x_2630_; 
v___x_2630_ = l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg(v_inst_2627_, v_f_2628_, v_decl_2629_);
return v___x_2630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___boxed(lean_object* v_m_2631_, lean_object* v_pu_2632_, lean_object* v_inst_2633_, lean_object* v_f_2634_, lean_object* v_decl_2635_){
_start:
{
uint8_t v_pu_boxed_2636_; lean_object* v_res_2637_; 
v_pu_boxed_2636_ = lean_unbox(v_pu_2632_);
v_res_2637_ = l_Lean_Compiler_LCNF_FunDecl_forFVarM(v_m_2631_, v_pu_boxed_2636_, v_inst_2633_, v_f_2634_, v_decl_2635_);
return v_res_2637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__0(uint8_t v_pu_2638_, lean_object* v_m_2639_, lean_object* v_inst_2640_, lean_object* v_inst_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_){
_start:
{
lean_object* v___x_2644_; 
v___x_2644_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg(v_pu_2638_, v_inst_2640_, v_inst_2641_, v___y_2642_, v___y_2643_);
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__0___boxed(lean_object* v_pu_2645_, lean_object* v_m_2646_, lean_object* v_inst_2647_, lean_object* v_inst_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
uint8_t v_pu_boxed_2651_; lean_object* v_res_2652_; 
v_pu_boxed_2651_ = lean_unbox(v_pu_2645_);
v_res_2652_ = l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__0(v_pu_boxed_2651_, v_m_2646_, v_inst_2647_, v_inst_2648_, v___y_2649_, v___y_2650_);
return v_res_2652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__1(lean_object* v_m_2653_, lean_object* v_inst_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_){
_start:
{
lean_object* v___x_2657_; 
v___x_2657_ = l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg(v_inst_2654_, v___y_2655_, v___y_2656_);
return v___x_2657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl(uint8_t v_pu_2659_){
_start:
{
lean_object* v___x_2660_; lean_object* v___f_2661_; lean_object* v___f_2662_; lean_object* v___x_2663_; 
v___x_2660_ = lean_box(v_pu_2659_);
v___f_2661_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2661_, 0, v___x_2660_);
v___f_2662_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___closed__0));
v___x_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___f_2661_);
lean_ctor_set(v___x_2663_, 1, v___f_2662_);
return v___x_2663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarFunDecl___boxed(lean_object* v_pu_2664_){
_start:
{
uint8_t v_pu_boxed_2665_; lean_object* v_res_2666_; 
v_pu_boxed_2665_ = lean_unbox(v_pu_2664_);
v_res_2666_ = l_Lean_Compiler_LCNF_instTraverseFVarFunDecl(v_pu_boxed_2665_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__0(lean_object* v_toPure_2667_, lean_object* v_____do__lift_2668_){
_start:
{
lean_object* v___x_2669_; lean_object* v___x_2670_; 
v___x_2669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2669_, 0, v_____do__lift_2668_);
v___x_2670_ = lean_apply_2(v_toPure_2667_, lean_box(0), v___x_2669_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__1(lean_object* v_toPure_2671_, lean_object* v_____do__lift_2672_){
_start:
{
lean_object* v___x_2673_; lean_object* v___x_2674_; 
v___x_2673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2673_, 0, v_____do__lift_2672_);
v___x_2674_ = lean_apply_2(v_toPure_2671_, lean_box(0), v___x_2673_);
return v___x_2674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__2(lean_object* v_toPure_2675_, lean_object* v_____do__lift_2676_){
_start:
{
lean_object* v___x_2677_; lean_object* v___x_2678_; 
v___x_2677_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2677_, 0, v_____do__lift_2676_);
v___x_2678_ = lean_apply_2(v_toPure_2675_, lean_box(0), v___x_2677_);
return v___x_2678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__3(lean_object* v_____do__lift_2679_, lean_object* v_i_2680_, lean_object* v_toPure_2681_, lean_object* v_____do__lift_2682_){
_start:
{
lean_object* v___x_2683_; lean_object* v___x_2684_; 
v___x_2683_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2683_, 0, v_____do__lift_2679_);
lean_ctor_set(v___x_2683_, 1, v_i_2680_);
lean_ctor_set(v___x_2683_, 2, v_____do__lift_2682_);
v___x_2684_ = lean_apply_2(v_toPure_2681_, lean_box(0), v___x_2683_);
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__4(lean_object* v_i_2685_, lean_object* v_toPure_2686_, uint8_t v_pu_2687_, lean_object* v_inst_2688_, lean_object* v_f_2689_, lean_object* v_y_2690_, lean_object* v_toBind_2691_, lean_object* v_____do__lift_2692_){
_start:
{
lean_object* v___f_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; 
v___f_2693_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__3), 4, 3);
lean_closure_set(v___f_2693_, 0, v_____do__lift_2692_);
lean_closure_set(v___f_2693_, 1, v_i_2685_);
lean_closure_set(v___f_2693_, 2, v_toPure_2686_);
v___x_2694_ = l_Lean_Compiler_LCNF_Arg_mapFVarM___redArg(v_pu_2687_, v_inst_2688_, v_f_2689_, v_y_2690_);
v___x_2695_ = lean_apply_4(v_toBind_2691_, lean_box(0), lean_box(0), v___x_2694_, v___f_2693_);
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__4___boxed(lean_object* v_i_2696_, lean_object* v_toPure_2697_, lean_object* v_pu_2698_, lean_object* v_inst_2699_, lean_object* v_f_2700_, lean_object* v_y_2701_, lean_object* v_toBind_2702_, lean_object* v_____do__lift_2703_){
_start:
{
uint8_t v_pu_boxed_2704_; lean_object* v_res_2705_; 
v_pu_boxed_2704_ = lean_unbox(v_pu_2698_);
v_res_2705_ = l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__4(v_i_2696_, v_toPure_2697_, v_pu_boxed_2704_, v_inst_2699_, v_f_2700_, v_y_2701_, v_toBind_2702_, v_____do__lift_2703_);
return v_res_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__5(lean_object* v_____do__lift_2706_, lean_object* v_i_2707_, lean_object* v_toPure_2708_, lean_object* v_____do__lift_2709_){
_start:
{
lean_object* v___x_2710_; lean_object* v___x_2711_; 
v___x_2710_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v___x_2710_, 0, v_____do__lift_2706_);
lean_ctor_set(v___x_2710_, 1, v_i_2707_);
lean_ctor_set(v___x_2710_, 2, v_____do__lift_2709_);
v___x_2711_ = lean_apply_2(v_toPure_2708_, lean_box(0), v___x_2710_);
return v___x_2711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__6(lean_object* v_i_2712_, lean_object* v_toPure_2713_, lean_object* v_f_2714_, lean_object* v_y_2715_, lean_object* v_toBind_2716_, lean_object* v_____do__lift_2717_){
_start:
{
lean_object* v___f_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; 
v___f_2718_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__5), 4, 3);
lean_closure_set(v___f_2718_, 0, v_____do__lift_2717_);
lean_closure_set(v___f_2718_, 1, v_i_2712_);
lean_closure_set(v___f_2718_, 2, v_toPure_2713_);
v___x_2719_ = lean_apply_1(v_f_2714_, v_y_2715_);
v___x_2720_ = lean_apply_4(v_toBind_2716_, lean_box(0), lean_box(0), v___x_2719_, v___f_2718_);
return v___x_2720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__7(lean_object* v_____do__lift_2721_, lean_object* v_i_2722_, lean_object* v_offset_2723_, lean_object* v_____do__lift_2724_, lean_object* v_toPure_2725_, lean_object* v_____do__lift_2726_){
_start:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; 
v___x_2727_ = lean_alloc_ctor(5, 5, 0);
lean_ctor_set(v___x_2727_, 0, v_____do__lift_2721_);
lean_ctor_set(v___x_2727_, 1, v_i_2722_);
lean_ctor_set(v___x_2727_, 2, v_offset_2723_);
lean_ctor_set(v___x_2727_, 3, v_____do__lift_2724_);
lean_ctor_set(v___x_2727_, 4, v_____do__lift_2726_);
v___x_2728_ = lean_apply_2(v_toPure_2725_, lean_box(0), v___x_2727_);
return v___x_2728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__8(lean_object* v_____do__lift_2729_, lean_object* v_i_2730_, lean_object* v_offset_2731_, lean_object* v_toPure_2732_, lean_object* v_inst_2733_, lean_object* v_f_2734_, lean_object* v_ty_2735_, lean_object* v_toBind_2736_, lean_object* v_____do__lift_2737_){
_start:
{
lean_object* v___f_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; 
v___f_2738_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__7), 6, 5);
lean_closure_set(v___f_2738_, 0, v_____do__lift_2729_);
lean_closure_set(v___f_2738_, 1, v_i_2730_);
lean_closure_set(v___f_2738_, 2, v_offset_2731_);
lean_closure_set(v___f_2738_, 3, v_____do__lift_2737_);
lean_closure_set(v___f_2738_, 4, v_toPure_2732_);
v___x_2739_ = l_Lean_Compiler_LCNF_Expr_mapFVarM___redArg(v_inst_2733_, v_f_2734_, v_ty_2735_);
v___x_2740_ = lean_apply_4(v_toBind_2736_, lean_box(0), lean_box(0), v___x_2739_, v___f_2738_);
return v___x_2740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__9(lean_object* v_i_2741_, lean_object* v_offset_2742_, lean_object* v_toPure_2743_, lean_object* v_inst_2744_, lean_object* v_f_2745_, lean_object* v_ty_2746_, lean_object* v_toBind_2747_, lean_object* v_y_2748_, lean_object* v_____do__lift_2749_){
_start:
{
lean_object* v___f_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; 
lean_inc(v_toBind_2747_);
lean_inc(v_f_2745_);
v___f_2750_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__8), 9, 8);
lean_closure_set(v___f_2750_, 0, v_____do__lift_2749_);
lean_closure_set(v___f_2750_, 1, v_i_2741_);
lean_closure_set(v___f_2750_, 2, v_offset_2742_);
lean_closure_set(v___f_2750_, 3, v_toPure_2743_);
lean_closure_set(v___f_2750_, 4, v_inst_2744_);
lean_closure_set(v___f_2750_, 5, v_f_2745_);
lean_closure_set(v___f_2750_, 6, v_ty_2746_);
lean_closure_set(v___f_2750_, 7, v_toBind_2747_);
v___x_2751_ = lean_apply_1(v_f_2745_, v_y_2748_);
v___x_2752_ = lean_apply_4(v_toBind_2747_, lean_box(0), lean_box(0), v___x_2751_, v___f_2750_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__10(lean_object* v_cidx_2753_, lean_object* v_toPure_2754_, lean_object* v_____do__lift_2755_){
_start:
{
lean_object* v___x_2756_; lean_object* v___x_2757_; 
v___x_2756_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2756_, 0, v_____do__lift_2755_);
lean_ctor_set(v___x_2756_, 1, v_cidx_2753_);
v___x_2757_ = lean_apply_2(v_toPure_2754_, lean_box(0), v___x_2756_);
return v___x_2757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__11(lean_object* v_n_2758_, uint8_t v_check_2759_, uint8_t v_persistent_2760_, lean_object* v_toPure_2761_, lean_object* v_____do__lift_2762_){
_start:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2763_ = lean_alloc_ctor(7, 2, 2);
lean_ctor_set(v___x_2763_, 0, v_____do__lift_2762_);
lean_ctor_set(v___x_2763_, 1, v_n_2758_);
lean_ctor_set_uint8(v___x_2763_, sizeof(void*)*2, v_check_2759_);
lean_ctor_set_uint8(v___x_2763_, sizeof(void*)*2 + 1, v_persistent_2760_);
v___x_2764_ = lean_apply_2(v_toPure_2761_, lean_box(0), v___x_2763_);
return v___x_2764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__11___boxed(lean_object* v_n_2765_, lean_object* v_check_2766_, lean_object* v_persistent_2767_, lean_object* v_toPure_2768_, lean_object* v_____do__lift_2769_){
_start:
{
uint8_t v_check_1011__boxed_2770_; uint8_t v_persistent_1012__boxed_2771_; lean_object* v_res_2772_; 
v_check_1011__boxed_2770_ = lean_unbox(v_check_2766_);
v_persistent_1012__boxed_2771_ = lean_unbox(v_persistent_2767_);
v_res_2772_ = l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__11(v_n_2765_, v_check_1011__boxed_2770_, v_persistent_1012__boxed_2771_, v_toPure_2768_, v_____do__lift_2769_);
return v_res_2772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__12(lean_object* v_n_2773_, uint8_t v_check_2774_, uint8_t v_persistent_2775_, lean_object* v_objs_x3f_2776_, lean_object* v_toPure_2777_, lean_object* v_____do__lift_2778_){
_start:
{
lean_object* v___x_2779_; lean_object* v___x_2780_; 
v___x_2779_ = lean_alloc_ctor(8, 3, 2);
lean_ctor_set(v___x_2779_, 0, v_____do__lift_2778_);
lean_ctor_set(v___x_2779_, 1, v_n_2773_);
lean_ctor_set(v___x_2779_, 2, v_objs_x3f_2776_);
lean_ctor_set_uint8(v___x_2779_, sizeof(void*)*3, v_check_2774_);
lean_ctor_set_uint8(v___x_2779_, sizeof(void*)*3 + 1, v_persistent_2775_);
v___x_2780_ = lean_apply_2(v_toPure_2777_, lean_box(0), v___x_2779_);
return v___x_2780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__12___boxed(lean_object* v_n_2781_, lean_object* v_check_2782_, lean_object* v_persistent_2783_, lean_object* v_objs_x3f_2784_, lean_object* v_toPure_2785_, lean_object* v_____do__lift_2786_){
_start:
{
uint8_t v_check_1027__boxed_2787_; uint8_t v_persistent_1028__boxed_2788_; lean_object* v_res_2789_; 
v_check_1027__boxed_2787_ = lean_unbox(v_check_2782_);
v_persistent_1028__boxed_2788_ = lean_unbox(v_persistent_2783_);
v_res_2789_ = l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__12(v_n_2781_, v_check_1027__boxed_2787_, v_persistent_1028__boxed_2788_, v_objs_x3f_2784_, v_toPure_2785_, v_____do__lift_2786_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__13(lean_object* v_toPure_2790_, lean_object* v_____do__lift_2791_){
_start:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2792_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_2792_, 0, v_____do__lift_2791_);
v___x_2793_ = lean_apply_2(v_toPure_2790_, lean_box(0), v___x_2792_);
return v___x_2793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__14(lean_object* v_results_2794_, lean_object* v_fn_2795_, lean_object* v_toPure_2796_, lean_object* v_____do__lift_2797_){
_start:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2798_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2798_, 0, v_results_2794_);
lean_ctor_set(v___x_2798_, 1, v_fn_2795_);
lean_ctor_set(v___x_2798_, 2, v_____do__lift_2797_);
v___x_2799_ = lean_apply_2(v_toPure_2796_, lean_box(0), v___x_2798_);
return v___x_2799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__15(uint8_t v_pu_2800_, lean_object* v_m_2801_, lean_object* v_inst_2802_, lean_object* v_inst_2803_, lean_object* v_f_2804_, lean_object* v_decl_2805_){
_start:
{
switch(lean_ptr_tag(v_decl_2805_))
{
case 0:
{
lean_object* v_toApplicative_2806_; lean_object* v_toBind_2807_; lean_object* v_toPure_2808_; lean_object* v_decl_2809_; lean_object* v___f_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; 
v_toApplicative_2806_ = lean_ctor_get(v_inst_2803_, 0);
v_toBind_2807_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2807_);
v_toPure_2808_ = lean_ctor_get(v_toApplicative_2806_, 1);
v_decl_2809_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc_ref(v_decl_2809_);
lean_dec_ref_known(v_decl_2805_, 1);
lean_inc(v_toPure_2808_);
v___f_2810_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__0), 2, 1);
lean_closure_set(v___f_2810_, 0, v_toPure_2808_);
v___x_2811_ = l_Lean_Compiler_LCNF_LetDecl_mapFVarM___redArg(v_pu_2800_, v_inst_2802_, v_inst_2803_, v_f_2804_, v_decl_2809_);
v___x_2812_ = lean_apply_4(v_toBind_2807_, lean_box(0), lean_box(0), v___x_2811_, v___f_2810_);
return v___x_2812_;
}
case 1:
{
lean_object* v_toApplicative_2813_; lean_object* v_toBind_2814_; lean_object* v_toPure_2815_; lean_object* v_decl_2816_; lean_object* v___f_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; 
v_toApplicative_2813_ = lean_ctor_get(v_inst_2803_, 0);
v_toBind_2814_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2814_);
v_toPure_2815_ = lean_ctor_get(v_toApplicative_2813_, 1);
v_decl_2816_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc_ref(v_decl_2816_);
lean_dec_ref_known(v_decl_2805_, 1);
lean_inc(v_toPure_2815_);
v___f_2817_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__1), 2, 1);
lean_closure_set(v___f_2817_, 0, v_toPure_2815_);
v___x_2818_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg(v_pu_2800_, v_inst_2802_, v_inst_2803_, v_f_2804_, v_decl_2816_);
v___x_2819_ = lean_apply_4(v_toBind_2814_, lean_box(0), lean_box(0), v___x_2818_, v___f_2817_);
return v___x_2819_;
}
case 2:
{
lean_object* v_toApplicative_2820_; lean_object* v_toBind_2821_; lean_object* v_toPure_2822_; lean_object* v_decl_2823_; lean_object* v___f_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v_toApplicative_2820_ = lean_ctor_get(v_inst_2803_, 0);
v_toBind_2821_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2821_);
v_toPure_2822_ = lean_ctor_get(v_toApplicative_2820_, 1);
v_decl_2823_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc_ref(v_decl_2823_);
lean_dec_ref_known(v_decl_2805_, 1);
lean_inc(v_toPure_2822_);
v___f_2824_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__2), 2, 1);
lean_closure_set(v___f_2824_, 0, v_toPure_2822_);
v___x_2825_ = l_Lean_Compiler_LCNF_FunDecl_mapFVarM___redArg(v_pu_2800_, v_inst_2802_, v_inst_2803_, v_f_2804_, v_decl_2823_);
v___x_2826_ = lean_apply_4(v_toBind_2821_, lean_box(0), lean_box(0), v___x_2825_, v___f_2824_);
return v___x_2826_;
}
case 3:
{
lean_object* v_toApplicative_2827_; lean_object* v_toBind_2828_; lean_object* v_toPure_2829_; lean_object* v_fvarId_2830_; lean_object* v_i_2831_; lean_object* v_y_2832_; lean_object* v___x_2833_; lean_object* v___f_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v_toApplicative_2827_ = lean_ctor_get(v_inst_2803_, 0);
lean_dec(v_inst_2802_);
v_toBind_2828_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc_n(v_toBind_2828_, 2);
v_toPure_2829_ = lean_ctor_get(v_toApplicative_2827_, 1);
lean_inc(v_toPure_2829_);
v_fvarId_2830_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc(v_fvarId_2830_);
v_i_2831_ = lean_ctor_get(v_decl_2805_, 1);
lean_inc(v_i_2831_);
v_y_2832_ = lean_ctor_get(v_decl_2805_, 2);
lean_inc(v_y_2832_);
lean_dec_ref_known(v_decl_2805_, 3);
v___x_2833_ = lean_box(v_pu_2800_);
lean_inc(v_f_2804_);
v___f_2834_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__4___boxed), 8, 7);
lean_closure_set(v___f_2834_, 0, v_i_2831_);
lean_closure_set(v___f_2834_, 1, v_toPure_2829_);
lean_closure_set(v___f_2834_, 2, v___x_2833_);
lean_closure_set(v___f_2834_, 3, v_inst_2803_);
lean_closure_set(v___f_2834_, 4, v_f_2804_);
lean_closure_set(v___f_2834_, 5, v_y_2832_);
lean_closure_set(v___f_2834_, 6, v_toBind_2828_);
v___x_2835_ = lean_apply_1(v_f_2804_, v_fvarId_2830_);
v___x_2836_ = lean_apply_4(v_toBind_2828_, lean_box(0), lean_box(0), v___x_2835_, v___f_2834_);
return v___x_2836_;
}
case 4:
{
lean_object* v_toApplicative_2837_; lean_object* v_toBind_2838_; lean_object* v_toPure_2839_; lean_object* v_fvarId_2840_; lean_object* v_i_2841_; lean_object* v_y_2842_; lean_object* v___f_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; 
v_toApplicative_2837_ = lean_ctor_get(v_inst_2803_, 0);
lean_inc_ref(v_toApplicative_2837_);
lean_dec(v_inst_2802_);
v_toBind_2838_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc_n(v_toBind_2838_, 2);
lean_dec_ref(v_inst_2803_);
v_toPure_2839_ = lean_ctor_get(v_toApplicative_2837_, 1);
lean_inc(v_toPure_2839_);
lean_dec_ref(v_toApplicative_2837_);
v_fvarId_2840_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc(v_fvarId_2840_);
v_i_2841_ = lean_ctor_get(v_decl_2805_, 1);
lean_inc(v_i_2841_);
v_y_2842_ = lean_ctor_get(v_decl_2805_, 2);
lean_inc(v_y_2842_);
lean_dec_ref_known(v_decl_2805_, 3);
lean_inc(v_f_2804_);
v___f_2843_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__6), 6, 5);
lean_closure_set(v___f_2843_, 0, v_i_2841_);
lean_closure_set(v___f_2843_, 1, v_toPure_2839_);
lean_closure_set(v___f_2843_, 2, v_f_2804_);
lean_closure_set(v___f_2843_, 3, v_y_2842_);
lean_closure_set(v___f_2843_, 4, v_toBind_2838_);
v___x_2844_ = lean_apply_1(v_f_2804_, v_fvarId_2840_);
v___x_2845_ = lean_apply_4(v_toBind_2838_, lean_box(0), lean_box(0), v___x_2844_, v___f_2843_);
return v___x_2845_;
}
case 5:
{
lean_object* v_toApplicative_2846_; lean_object* v_toBind_2847_; lean_object* v_toPure_2848_; lean_object* v_fvarId_2849_; lean_object* v_i_2850_; lean_object* v_offset_2851_; lean_object* v_y_2852_; lean_object* v_ty_2853_; lean_object* v___f_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; 
v_toApplicative_2846_ = lean_ctor_get(v_inst_2803_, 0);
lean_dec(v_inst_2802_);
v_toBind_2847_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc_n(v_toBind_2847_, 2);
v_toPure_2848_ = lean_ctor_get(v_toApplicative_2846_, 1);
lean_inc(v_toPure_2848_);
v_fvarId_2849_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc(v_fvarId_2849_);
v_i_2850_ = lean_ctor_get(v_decl_2805_, 1);
lean_inc(v_i_2850_);
v_offset_2851_ = lean_ctor_get(v_decl_2805_, 2);
lean_inc(v_offset_2851_);
v_y_2852_ = lean_ctor_get(v_decl_2805_, 3);
lean_inc(v_y_2852_);
v_ty_2853_ = lean_ctor_get(v_decl_2805_, 4);
lean_inc_ref(v_ty_2853_);
lean_dec_ref_known(v_decl_2805_, 5);
lean_inc(v_f_2804_);
v___f_2854_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__9), 9, 8);
lean_closure_set(v___f_2854_, 0, v_i_2850_);
lean_closure_set(v___f_2854_, 1, v_offset_2851_);
lean_closure_set(v___f_2854_, 2, v_toPure_2848_);
lean_closure_set(v___f_2854_, 3, v_inst_2803_);
lean_closure_set(v___f_2854_, 4, v_f_2804_);
lean_closure_set(v___f_2854_, 5, v_ty_2853_);
lean_closure_set(v___f_2854_, 6, v_toBind_2847_);
lean_closure_set(v___f_2854_, 7, v_y_2852_);
v___x_2855_ = lean_apply_1(v_f_2804_, v_fvarId_2849_);
v___x_2856_ = lean_apply_4(v_toBind_2847_, lean_box(0), lean_box(0), v___x_2855_, v___f_2854_);
return v___x_2856_;
}
case 6:
{
lean_object* v_toApplicative_2857_; lean_object* v_toBind_2858_; lean_object* v_toPure_2859_; lean_object* v_fvarId_2860_; lean_object* v_cidx_2861_; lean_object* v___f_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; 
v_toApplicative_2857_ = lean_ctor_get(v_inst_2803_, 0);
lean_inc_ref(v_toApplicative_2857_);
lean_dec(v_inst_2802_);
v_toBind_2858_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2858_);
lean_dec_ref(v_inst_2803_);
v_toPure_2859_ = lean_ctor_get(v_toApplicative_2857_, 1);
lean_inc(v_toPure_2859_);
lean_dec_ref(v_toApplicative_2857_);
v_fvarId_2860_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc(v_fvarId_2860_);
v_cidx_2861_ = lean_ctor_get(v_decl_2805_, 1);
lean_inc(v_cidx_2861_);
lean_dec_ref_known(v_decl_2805_, 2);
v___f_2862_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__10), 3, 2);
lean_closure_set(v___f_2862_, 0, v_cidx_2861_);
lean_closure_set(v___f_2862_, 1, v_toPure_2859_);
v___x_2863_ = lean_apply_1(v_f_2804_, v_fvarId_2860_);
v___x_2864_ = lean_apply_4(v_toBind_2858_, lean_box(0), lean_box(0), v___x_2863_, v___f_2862_);
return v___x_2864_;
}
case 7:
{
lean_object* v_toApplicative_2865_; lean_object* v_toBind_2866_; lean_object* v_toPure_2867_; lean_object* v_fvarId_2868_; lean_object* v_n_2869_; uint8_t v_check_2870_; uint8_t v_persistent_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___f_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; 
v_toApplicative_2865_ = lean_ctor_get(v_inst_2803_, 0);
lean_inc_ref(v_toApplicative_2865_);
lean_dec(v_inst_2802_);
v_toBind_2866_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2866_);
lean_dec_ref(v_inst_2803_);
v_toPure_2867_ = lean_ctor_get(v_toApplicative_2865_, 1);
lean_inc(v_toPure_2867_);
lean_dec_ref(v_toApplicative_2865_);
v_fvarId_2868_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc(v_fvarId_2868_);
v_n_2869_ = lean_ctor_get(v_decl_2805_, 1);
lean_inc(v_n_2869_);
v_check_2870_ = lean_ctor_get_uint8(v_decl_2805_, sizeof(void*)*2);
v_persistent_2871_ = lean_ctor_get_uint8(v_decl_2805_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_decl_2805_, 2);
v___x_2872_ = lean_box(v_check_2870_);
v___x_2873_ = lean_box(v_persistent_2871_);
v___f_2874_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__11___boxed), 5, 4);
lean_closure_set(v___f_2874_, 0, v_n_2869_);
lean_closure_set(v___f_2874_, 1, v___x_2872_);
lean_closure_set(v___f_2874_, 2, v___x_2873_);
lean_closure_set(v___f_2874_, 3, v_toPure_2867_);
v___x_2875_ = lean_apply_1(v_f_2804_, v_fvarId_2868_);
v___x_2876_ = lean_apply_4(v_toBind_2866_, lean_box(0), lean_box(0), v___x_2875_, v___f_2874_);
return v___x_2876_;
}
case 8:
{
lean_object* v_toApplicative_2877_; lean_object* v_toBind_2878_; lean_object* v_toPure_2879_; lean_object* v_fvarId_2880_; lean_object* v_n_2881_; uint8_t v_check_2882_; uint8_t v_persistent_2883_; lean_object* v_objs_x3f_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___f_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v_toApplicative_2877_ = lean_ctor_get(v_inst_2803_, 0);
lean_inc_ref(v_toApplicative_2877_);
lean_dec(v_inst_2802_);
v_toBind_2878_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2878_);
lean_dec_ref(v_inst_2803_);
v_toPure_2879_ = lean_ctor_get(v_toApplicative_2877_, 1);
lean_inc(v_toPure_2879_);
lean_dec_ref(v_toApplicative_2877_);
v_fvarId_2880_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc(v_fvarId_2880_);
v_n_2881_ = lean_ctor_get(v_decl_2805_, 1);
lean_inc(v_n_2881_);
v_check_2882_ = lean_ctor_get_uint8(v_decl_2805_, sizeof(void*)*3);
v_persistent_2883_ = lean_ctor_get_uint8(v_decl_2805_, sizeof(void*)*3 + 1);
v_objs_x3f_2884_ = lean_ctor_get(v_decl_2805_, 2);
lean_inc(v_objs_x3f_2884_);
lean_dec_ref_known(v_decl_2805_, 3);
v___x_2885_ = lean_box(v_check_2882_);
v___x_2886_ = lean_box(v_persistent_2883_);
v___f_2887_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__12___boxed), 6, 5);
lean_closure_set(v___f_2887_, 0, v_n_2881_);
lean_closure_set(v___f_2887_, 1, v___x_2885_);
lean_closure_set(v___f_2887_, 2, v___x_2886_);
lean_closure_set(v___f_2887_, 3, v_objs_x3f_2884_);
lean_closure_set(v___f_2887_, 4, v_toPure_2879_);
v___x_2888_ = lean_apply_1(v_f_2804_, v_fvarId_2880_);
v___x_2889_ = lean_apply_4(v_toBind_2878_, lean_box(0), lean_box(0), v___x_2888_, v___f_2887_);
return v___x_2889_;
}
case 9:
{
lean_object* v_toApplicative_2890_; lean_object* v_toBind_2891_; lean_object* v_toPure_2892_; lean_object* v_fvarId_2893_; lean_object* v___f_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
v_toApplicative_2890_ = lean_ctor_get(v_inst_2803_, 0);
lean_inc_ref(v_toApplicative_2890_);
lean_dec(v_inst_2802_);
v_toBind_2891_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2891_);
lean_dec_ref(v_inst_2803_);
v_toPure_2892_ = lean_ctor_get(v_toApplicative_2890_, 1);
lean_inc(v_toPure_2892_);
lean_dec_ref(v_toApplicative_2890_);
v_fvarId_2893_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc(v_fvarId_2893_);
lean_dec_ref_known(v_decl_2805_, 1);
v___f_2894_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__13), 2, 1);
lean_closure_set(v___f_2894_, 0, v_toPure_2892_);
v___x_2895_ = lean_apply_1(v_f_2804_, v_fvarId_2893_);
v___x_2896_ = lean_apply_4(v_toBind_2891_, lean_box(0), lean_box(0), v___x_2895_, v___f_2894_);
return v___x_2896_;
}
case 10:
{
lean_object* v_toApplicative_2897_; lean_object* v_toBind_2898_; lean_object* v_toPure_2899_; lean_object* v_results_2900_; lean_object* v_fn_2901_; lean_object* v_args_2902_; lean_object* v___f_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; size_t v_sz_2906_; size_t v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v_toApplicative_2897_ = lean_ctor_get(v_inst_2803_, 0);
v_toBind_2898_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc(v_toBind_2898_);
v_toPure_2899_ = lean_ctor_get(v_toApplicative_2897_, 1);
v_results_2900_ = lean_ctor_get(v_decl_2805_, 0);
lean_inc_ref(v_results_2900_);
v_fn_2901_ = lean_ctor_get(v_decl_2805_, 1);
lean_inc(v_fn_2901_);
v_args_2902_ = lean_ctor_get(v_decl_2805_, 2);
lean_inc_ref(v_args_2902_);
lean_dec_ref_known(v_decl_2805_, 3);
lean_inc(v_toPure_2899_);
v___f_2903_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__14), 4, 3);
lean_closure_set(v___f_2903_, 0, v_results_2900_);
lean_closure_set(v___f_2903_, 1, v_fn_2901_);
lean_closure_set(v___f_2903_, 2, v_toPure_2899_);
v___x_2904_ = lean_box(v_pu_2800_);
lean_inc_ref(v_inst_2803_);
v___x_2905_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Arg_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_2905_, 0, lean_box(0));
lean_closure_set(v___x_2905_, 1, v___x_2904_);
lean_closure_set(v___x_2905_, 2, v_inst_2802_);
lean_closure_set(v___x_2905_, 3, v_inst_2803_);
lean_closure_set(v___x_2905_, 4, v_f_2804_);
v_sz_2906_ = lean_array_size(v_args_2902_);
v___x_2907_ = ((size_t)0ULL);
v___x_2908_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_2803_, v___x_2905_, v_sz_2906_, v___x_2907_, v_args_2902_);
v___x_2909_ = lean_apply_4(v_toBind_2898_, lean_box(0), lean_box(0), v___x_2908_, v___f_2903_);
return v___x_2909_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__15___boxed(lean_object* v_pu_2910_, lean_object* v_m_2911_, lean_object* v_inst_2912_, lean_object* v_inst_2913_, lean_object* v_f_2914_, lean_object* v_decl_2915_){
_start:
{
uint8_t v_pu_boxed_2916_; lean_object* v_res_2917_; 
v_pu_boxed_2916_ = lean_unbox(v_pu_2910_);
v_res_2917_ = l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__15(v_pu_boxed_2916_, v_m_2911_, v_inst_2912_, v_inst_2913_, v_f_2914_, v_decl_2915_);
return v_res_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__16(lean_object* v_inst_2918_, lean_object* v_f_2919_, lean_object* v_y_2920_, lean_object* v_____r_2921_){
_start:
{
lean_object* v___x_2922_; 
v___x_2922_ = l_Lean_Compiler_LCNF_Arg_forFVarM___redArg(v_inst_2918_, v_f_2919_, v_y_2920_);
return v___x_2922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__17(lean_object* v_f_2923_, lean_object* v_y_2924_, lean_object* v_____r_2925_){
_start:
{
lean_object* v___x_2926_; 
v___x_2926_ = lean_apply_1(v_f_2923_, v_y_2924_);
return v___x_2926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__18(lean_object* v_inst_2927_, lean_object* v_f_2928_, lean_object* v_ty_2929_, lean_object* v_____r_2930_){
_start:
{
lean_object* v___x_2931_; 
v___x_2931_ = l_Lean_Compiler_LCNF_Expr_forFVarM___redArg(v_inst_2927_, v_f_2928_, v_ty_2929_);
return v___x_2931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__19(lean_object* v_f_2932_, lean_object* v_y_2933_, lean_object* v_toBind_2934_, lean_object* v___f_2935_, lean_object* v_____r_2936_){
_start:
{
lean_object* v___x_2937_; lean_object* v___x_2938_; 
v___x_2937_ = lean_apply_1(v_f_2932_, v_y_2933_);
v___x_2938_ = lean_apply_4(v_toBind_2934_, lean_box(0), lean_box(0), v___x_2937_, v___f_2935_);
return v___x_2938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__21(lean_object* v_m_2939_, lean_object* v_inst_2940_, lean_object* v_f_2941_, lean_object* v_decl_2942_){
_start:
{
switch(lean_ptr_tag(v_decl_2942_))
{
case 0:
{
lean_object* v_decl_2943_; lean_object* v___x_2944_; 
v_decl_2943_ = lean_ctor_get(v_decl_2942_, 0);
lean_inc_ref(v_decl_2943_);
lean_dec_ref_known(v_decl_2942_, 1);
v___x_2944_ = l_Lean_Compiler_LCNF_LetDecl_forFVarM___redArg(v_inst_2940_, v_f_2941_, v_decl_2943_);
return v___x_2944_;
}
case 1:
{
lean_object* v_decl_2945_; lean_object* v___x_2946_; 
v_decl_2945_ = lean_ctor_get(v_decl_2942_, 0);
lean_inc_ref(v_decl_2945_);
lean_dec_ref_known(v_decl_2942_, 1);
v___x_2946_ = l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg(v_inst_2940_, v_f_2941_, v_decl_2945_);
return v___x_2946_;
}
case 2:
{
lean_object* v_decl_2947_; lean_object* v___x_2948_; 
v_decl_2947_ = lean_ctor_get(v_decl_2942_, 0);
lean_inc_ref(v_decl_2947_);
lean_dec_ref_known(v_decl_2942_, 1);
v___x_2948_ = l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg(v_inst_2940_, v_f_2941_, v_decl_2947_);
return v___x_2948_;
}
case 3:
{
lean_object* v_toBind_2949_; lean_object* v_fvarId_2950_; lean_object* v_y_2951_; lean_object* v___f_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; 
v_toBind_2949_ = lean_ctor_get(v_inst_2940_, 1);
lean_inc(v_toBind_2949_);
v_fvarId_2950_ = lean_ctor_get(v_decl_2942_, 0);
lean_inc(v_fvarId_2950_);
v_y_2951_ = lean_ctor_get(v_decl_2942_, 2);
lean_inc(v_y_2951_);
lean_dec_ref_known(v_decl_2942_, 3);
lean_inc(v_f_2941_);
v___f_2952_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__16), 4, 3);
lean_closure_set(v___f_2952_, 0, v_inst_2940_);
lean_closure_set(v___f_2952_, 1, v_f_2941_);
lean_closure_set(v___f_2952_, 2, v_y_2951_);
v___x_2953_ = lean_apply_1(v_f_2941_, v_fvarId_2950_);
v___x_2954_ = lean_apply_4(v_toBind_2949_, lean_box(0), lean_box(0), v___x_2953_, v___f_2952_);
return v___x_2954_;
}
case 4:
{
lean_object* v_toBind_2955_; lean_object* v_fvarId_2956_; lean_object* v_y_2957_; lean_object* v___f_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
v_toBind_2955_ = lean_ctor_get(v_inst_2940_, 1);
lean_inc(v_toBind_2955_);
lean_dec_ref(v_inst_2940_);
v_fvarId_2956_ = lean_ctor_get(v_decl_2942_, 0);
lean_inc(v_fvarId_2956_);
v_y_2957_ = lean_ctor_get(v_decl_2942_, 2);
lean_inc(v_y_2957_);
lean_dec_ref_known(v_decl_2942_, 3);
lean_inc(v_f_2941_);
v___f_2958_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__17), 3, 2);
lean_closure_set(v___f_2958_, 0, v_f_2941_);
lean_closure_set(v___f_2958_, 1, v_y_2957_);
v___x_2959_ = lean_apply_1(v_f_2941_, v_fvarId_2956_);
v___x_2960_ = lean_apply_4(v_toBind_2955_, lean_box(0), lean_box(0), v___x_2959_, v___f_2958_);
return v___x_2960_;
}
case 5:
{
lean_object* v_toBind_2961_; lean_object* v_fvarId_2962_; lean_object* v_y_2963_; lean_object* v_ty_2964_; lean_object* v___f_2965_; lean_object* v___f_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; 
v_toBind_2961_ = lean_ctor_get(v_inst_2940_, 1);
lean_inc_n(v_toBind_2961_, 2);
v_fvarId_2962_ = lean_ctor_get(v_decl_2942_, 0);
lean_inc(v_fvarId_2962_);
v_y_2963_ = lean_ctor_get(v_decl_2942_, 3);
lean_inc(v_y_2963_);
v_ty_2964_ = lean_ctor_get(v_decl_2942_, 4);
lean_inc_ref(v_ty_2964_);
lean_dec_ref_known(v_decl_2942_, 5);
lean_inc_n(v_f_2941_, 2);
v___f_2965_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__18), 4, 3);
lean_closure_set(v___f_2965_, 0, v_inst_2940_);
lean_closure_set(v___f_2965_, 1, v_f_2941_);
lean_closure_set(v___f_2965_, 2, v_ty_2964_);
v___f_2966_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__19), 5, 4);
lean_closure_set(v___f_2966_, 0, v_f_2941_);
lean_closure_set(v___f_2966_, 1, v_y_2963_);
lean_closure_set(v___f_2966_, 2, v_toBind_2961_);
lean_closure_set(v___f_2966_, 3, v___f_2965_);
v___x_2967_ = lean_apply_1(v_f_2941_, v_fvarId_2962_);
v___x_2968_ = lean_apply_4(v_toBind_2961_, lean_box(0), lean_box(0), v___x_2967_, v___f_2966_);
return v___x_2968_;
}
case 10:
{
lean_object* v_toApplicative_2969_; lean_object* v_args_2970_; lean_object* v_toPure_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; uint8_t v___x_2975_; 
v_toApplicative_2969_ = lean_ctor_get(v_inst_2940_, 0);
v_args_2970_ = lean_ctor_get(v_decl_2942_, 2);
lean_inc_ref(v_args_2970_);
lean_dec_ref_known(v_decl_2942_, 3);
v_toPure_2971_ = lean_ctor_get(v_toApplicative_2969_, 1);
v___x_2972_ = lean_unsigned_to_nat(0u);
v___x_2973_ = lean_array_get_size(v_args_2970_);
v___x_2974_ = lean_box(0);
v___x_2975_ = lean_nat_dec_lt(v___x_2972_, v___x_2973_);
if (v___x_2975_ == 0)
{
lean_object* v___x_2976_; 
lean_inc(v_toPure_2971_);
lean_dec_ref(v_args_2970_);
lean_dec(v_f_2941_);
lean_dec_ref(v_inst_2940_);
v___x_2976_ = lean_apply_2(v_toPure_2971_, lean_box(0), v___x_2974_);
return v___x_2976_;
}
else
{
lean_object* v___f_2977_; size_t v___x_2978_; size_t v___x_2979_; lean_object* v___x_2980_; 
lean_inc_ref(v_inst_2940_);
v___f_2977_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LetValue_forFVarM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2977_, 0, v_inst_2940_);
lean_closure_set(v___f_2977_, 1, v_f_2941_);
v___x_2978_ = ((size_t)0ULL);
v___x_2979_ = lean_usize_of_nat(v___x_2973_);
v___x_2980_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_2940_, v___f_2977_, v_args_2970_, v___x_2978_, v___x_2979_, v___x_2974_);
return v___x_2980_;
}
}
default: 
{
lean_object* v_fvarId_2981_; lean_object* v___x_2982_; 
lean_dec_ref(v_inst_2940_);
v_fvarId_2981_ = lean_ctor_get(v_decl_2942_, 0);
lean_inc(v_fvarId_2981_);
lean_dec_ref(v_decl_2942_);
v___x_2982_ = lean_apply_1(v_f_2941_, v_fvarId_2981_);
return v___x_2982_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl(uint8_t v_pu_2984_){
_start:
{
lean_object* v___x_2985_; lean_object* v___f_2986_; lean_object* v___f_2987_; lean_object* v___x_2988_; 
v___x_2985_ = lean_box(v_pu_2984_);
v___f_2986_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___lam__15___boxed), 6, 1);
lean_closure_set(v___f_2986_, 0, v___x_2985_);
v___f_2987_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___closed__0));
v___x_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2988_, 0, v___f_2986_);
lean_ctor_set(v___x_2988_, 1, v___f_2987_);
return v___x_2988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl___boxed(lean_object* v_pu_2989_){
_start:
{
uint8_t v_pu_boxed_2990_; lean_object* v_res_2991_; 
v_pu_boxed_2990_ = lean_unbox(v_pu_2989_);
v_res_2991_ = l_Lean_Compiler_LCNF_instTraverseFVarCodeDecl(v_pu_boxed_2990_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__0(lean_object* v_ctorName_2992_, lean_object* v_params_2993_, lean_object* v_toPure_2994_, lean_object* v_____do__lift_2995_){
_start:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2996_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2996_, 0, v_ctorName_2992_);
lean_ctor_set(v___x_2996_, 1, v_params_2993_);
lean_ctor_set(v___x_2996_, 2, v_____do__lift_2995_);
v___x_2997_ = lean_apply_2(v_toPure_2994_, lean_box(0), v___x_2996_);
return v___x_2997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__1(lean_object* v_ctorName_2998_, lean_object* v_toPure_2999_, uint8_t v_pu_3000_, lean_object* v_inst_3001_, lean_object* v_inst_3002_, lean_object* v_f_3003_, lean_object* v_code_3004_, lean_object* v_toBind_3005_, lean_object* v_params_3006_){
_start:
{
lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; 
v___f_3007_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__0), 4, 3);
lean_closure_set(v___f_3007_, 0, v_ctorName_2998_);
lean_closure_set(v___f_3007_, 1, v_params_3006_);
lean_closure_set(v___f_3007_, 2, v_toPure_2999_);
v___x_3008_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_3000_, v_inst_3001_, v_inst_3002_, v_f_3003_, v_code_3004_);
v___x_3009_ = lean_apply_4(v_toBind_3005_, lean_box(0), lean_box(0), v___x_3008_, v___f_3007_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__1___boxed(lean_object* v_ctorName_3010_, lean_object* v_toPure_3011_, lean_object* v_pu_3012_, lean_object* v_inst_3013_, lean_object* v_inst_3014_, lean_object* v_f_3015_, lean_object* v_code_3016_, lean_object* v_toBind_3017_, lean_object* v_params_3018_){
_start:
{
uint8_t v_pu_boxed_3019_; lean_object* v_res_3020_; 
v_pu_boxed_3019_ = lean_unbox(v_pu_3012_);
v_res_3020_ = l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__1(v_ctorName_3010_, v_toPure_3011_, v_pu_boxed_3019_, v_inst_3013_, v_inst_3014_, v_f_3015_, v_code_3016_, v_toBind_3017_, v_params_3018_);
return v_res_3020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__2(lean_object* v_info_3021_, lean_object* v_toPure_3022_, lean_object* v_____do__lift_3023_){
_start:
{
lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___x_3024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3024_, 0, v_info_3021_);
lean_ctor_set(v___x_3024_, 1, v_____do__lift_3023_);
v___x_3025_ = lean_apply_2(v_toPure_3022_, lean_box(0), v___x_3024_);
return v___x_3025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__3(lean_object* v_toPure_3026_, lean_object* v_____do__lift_3027_){
_start:
{
lean_object* v___x_3028_; lean_object* v___x_3029_; 
v___x_3028_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3028_, 0, v_____do__lift_3027_);
v___x_3029_ = lean_apply_2(v_toPure_3026_, lean_box(0), v___x_3028_);
return v___x_3029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__4(uint8_t v_pu_3030_, lean_object* v_m_3031_, lean_object* v_inst_3032_, lean_object* v_inst_3033_, lean_object* v_f_3034_, lean_object* v_alt_3035_){
_start:
{
switch(lean_ptr_tag(v_alt_3035_))
{
case 0:
{
lean_object* v_toApplicative_3036_; lean_object* v_toBind_3037_; lean_object* v_toPure_3038_; lean_object* v_ctorName_3039_; lean_object* v_params_3040_; lean_object* v_code_3041_; lean_object* v___x_3042_; lean_object* v___f_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; size_t v_sz_3046_; size_t v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v_toApplicative_3036_ = lean_ctor_get(v_inst_3033_, 0);
v_toBind_3037_ = lean_ctor_get(v_inst_3033_, 1);
lean_inc_n(v_toBind_3037_, 2);
v_toPure_3038_ = lean_ctor_get(v_toApplicative_3036_, 1);
v_ctorName_3039_ = lean_ctor_get(v_alt_3035_, 0);
lean_inc(v_ctorName_3039_);
v_params_3040_ = lean_ctor_get(v_alt_3035_, 1);
lean_inc_ref(v_params_3040_);
v_code_3041_ = lean_ctor_get(v_alt_3035_, 2);
lean_inc_ref(v_code_3041_);
lean_dec_ref_known(v_alt_3035_, 3);
v___x_3042_ = lean_box(v_pu_3030_);
lean_inc(v_f_3034_);
lean_inc_ref_n(v_inst_3033_, 2);
lean_inc(v_inst_3032_);
lean_inc(v_toPure_3038_);
v___f_3043_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__1___boxed), 9, 8);
lean_closure_set(v___f_3043_, 0, v_ctorName_3039_);
lean_closure_set(v___f_3043_, 1, v_toPure_3038_);
lean_closure_set(v___f_3043_, 2, v___x_3042_);
lean_closure_set(v___f_3043_, 3, v_inst_3032_);
lean_closure_set(v___f_3043_, 4, v_inst_3033_);
lean_closure_set(v___f_3043_, 5, v_f_3034_);
lean_closure_set(v___f_3043_, 6, v_code_3041_);
lean_closure_set(v___f_3043_, 7, v_toBind_3037_);
v___x_3044_ = lean_box(v_pu_3030_);
v___x_3045_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Param_mapFVarM___boxed), 6, 5);
lean_closure_set(v___x_3045_, 0, lean_box(0));
lean_closure_set(v___x_3045_, 1, v___x_3044_);
lean_closure_set(v___x_3045_, 2, v_inst_3032_);
lean_closure_set(v___x_3045_, 3, v_inst_3033_);
lean_closure_set(v___x_3045_, 4, v_f_3034_);
v_sz_3046_ = lean_array_size(v_params_3040_);
v___x_3047_ = ((size_t)0ULL);
v___x_3048_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_3033_, v___x_3045_, v_sz_3046_, v___x_3047_, v_params_3040_);
v___x_3049_ = lean_apply_4(v_toBind_3037_, lean_box(0), lean_box(0), v___x_3048_, v___f_3043_);
return v___x_3049_;
}
case 1:
{
lean_object* v_toApplicative_3050_; lean_object* v_toBind_3051_; lean_object* v_toPure_3052_; lean_object* v_info_3053_; lean_object* v_code_3054_; lean_object* v___f_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v_toApplicative_3050_ = lean_ctor_get(v_inst_3033_, 0);
v_toBind_3051_ = lean_ctor_get(v_inst_3033_, 1);
lean_inc(v_toBind_3051_);
v_toPure_3052_ = lean_ctor_get(v_toApplicative_3050_, 1);
v_info_3053_ = lean_ctor_get(v_alt_3035_, 0);
lean_inc_ref(v_info_3053_);
v_code_3054_ = lean_ctor_get(v_alt_3035_, 1);
lean_inc_ref(v_code_3054_);
lean_dec_ref_known(v_alt_3035_, 2);
lean_inc(v_toPure_3052_);
v___f_3055_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__2), 3, 2);
lean_closure_set(v___f_3055_, 0, v_info_3053_);
lean_closure_set(v___f_3055_, 1, v_toPure_3052_);
v___x_3056_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_3030_, v_inst_3032_, v_inst_3033_, v_f_3034_, v_code_3054_);
v___x_3057_ = lean_apply_4(v_toBind_3051_, lean_box(0), lean_box(0), v___x_3056_, v___f_3055_);
return v___x_3057_;
}
case 2:
{
lean_object* v_toApplicative_3058_; lean_object* v_toBind_3059_; lean_object* v_toPure_3060_; lean_object* v_code_3061_; lean_object* v___f_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; 
v_toApplicative_3058_ = lean_ctor_get(v_inst_3033_, 0);
v_toBind_3059_ = lean_ctor_get(v_inst_3033_, 1);
lean_inc(v_toBind_3059_);
v_toPure_3060_ = lean_ctor_get(v_toApplicative_3058_, 1);
v_code_3061_ = lean_ctor_get(v_alt_3035_, 0);
lean_inc_ref(v_code_3061_);
lean_dec_ref_known(v_alt_3035_, 1);
lean_inc(v_toPure_3060_);
v___f_3062_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__3), 2, 1);
lean_closure_set(v___f_3062_, 0, v_toPure_3060_);
v___x_3063_ = l_Lean_Compiler_LCNF_Code_mapFVarM___redArg(v_pu_3030_, v_inst_3032_, v_inst_3033_, v_f_3034_, v_code_3061_);
v___x_3064_ = lean_apply_4(v_toBind_3059_, lean_box(0), lean_box(0), v___x_3063_, v___f_3062_);
return v___x_3064_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__4___boxed(lean_object* v_pu_3065_, lean_object* v_m_3066_, lean_object* v_inst_3067_, lean_object* v_inst_3068_, lean_object* v_f_3069_, lean_object* v_alt_3070_){
_start:
{
uint8_t v_pu_boxed_3071_; lean_object* v_res_3072_; 
v_pu_boxed_3071_ = lean_unbox(v_pu_3065_);
v_res_3072_ = l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__4(v_pu_boxed_3071_, v_m_3066_, v_inst_3067_, v_inst_3068_, v_f_3069_, v_alt_3070_);
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__5(lean_object* v_inst_3073_, lean_object* v_f_3074_, lean_object* v_code_3075_, lean_object* v_____r_3076_){
_start:
{
lean_object* v___x_3077_; 
v___x_3077_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_3073_, v_f_3074_, v_code_3075_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__7(lean_object* v_m_3078_, lean_object* v_inst_3079_, lean_object* v_f_3080_, lean_object* v_alt_3081_){
_start:
{
switch(lean_ptr_tag(v_alt_3081_))
{
case 0:
{
lean_object* v_toApplicative_3082_; lean_object* v_toBind_3083_; lean_object* v_params_3084_; lean_object* v_code_3085_; lean_object* v_toPure_3086_; lean_object* v___f_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; uint8_t v___x_3091_; 
v_toApplicative_3082_ = lean_ctor_get(v_inst_3079_, 0);
v_toBind_3083_ = lean_ctor_get(v_inst_3079_, 1);
lean_inc(v_toBind_3083_);
v_params_3084_ = lean_ctor_get(v_alt_3081_, 1);
lean_inc_ref(v_params_3084_);
v_code_3085_ = lean_ctor_get(v_alt_3081_, 2);
lean_inc_ref(v_code_3085_);
lean_dec_ref_known(v_alt_3081_, 3);
v_toPure_3086_ = lean_ctor_get(v_toApplicative_3082_, 1);
lean_inc(v_f_3080_);
lean_inc_ref(v_inst_3079_);
v___f_3087_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__5), 4, 3);
lean_closure_set(v___f_3087_, 0, v_inst_3079_);
lean_closure_set(v___f_3087_, 1, v_f_3080_);
lean_closure_set(v___f_3087_, 2, v_code_3085_);
v___x_3088_ = lean_unsigned_to_nat(0u);
v___x_3089_ = lean_array_get_size(v_params_3084_);
v___x_3090_ = lean_box(0);
v___x_3091_ = lean_nat_dec_lt(v___x_3088_, v___x_3089_);
if (v___x_3091_ == 0)
{
lean_object* v___x_3092_; lean_object* v___x_3093_; 
lean_inc(v_toPure_3086_);
lean_dec_ref(v_params_3084_);
lean_dec(v_f_3080_);
lean_dec_ref(v_inst_3079_);
v___x_3092_ = lean_apply_2(v_toPure_3086_, lean_box(0), v___x_3090_);
v___x_3093_ = lean_apply_4(v_toBind_3083_, lean_box(0), lean_box(0), v___x_3092_, v___f_3087_);
return v___x_3093_;
}
else
{
lean_object* v___f_3094_; size_t v___x_3095_; size_t v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; 
lean_inc_ref(v_inst_3079_);
v___f_3094_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FunDecl_forFVarM___redArg___lam__2), 4, 2);
lean_closure_set(v___f_3094_, 0, v_inst_3079_);
lean_closure_set(v___f_3094_, 1, v_f_3080_);
v___x_3095_ = ((size_t)0ULL);
v___x_3096_ = lean_usize_of_nat(v___x_3089_);
v___x_3097_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3079_, v___f_3094_, v_params_3084_, v___x_3095_, v___x_3096_, v___x_3090_);
v___x_3098_ = lean_apply_4(v_toBind_3083_, lean_box(0), lean_box(0), v___x_3097_, v___f_3087_);
return v___x_3098_;
}
}
case 1:
{
lean_object* v_code_3099_; lean_object* v___x_3100_; 
v_code_3099_ = lean_ctor_get(v_alt_3081_, 1);
lean_inc_ref(v_code_3099_);
lean_dec_ref_known(v_alt_3081_, 2);
v___x_3100_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_3079_, v_f_3080_, v_code_3099_);
return v___x_3100_;
}
case 2:
{
lean_object* v_code_3101_; lean_object* v___x_3102_; 
v_code_3101_ = lean_ctor_get(v_alt_3081_, 0);
lean_inc_ref(v_code_3101_);
lean_dec_ref_known(v_alt_3081_, 1);
v___x_3102_ = l_Lean_Compiler_LCNF_Code_forFVarM___redArg(v_inst_3079_, v_f_3080_, v_code_3101_);
return v___x_3102_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt(uint8_t v_pu_3104_){
_start:
{
lean_object* v___x_3105_; lean_object* v___f_3106_; lean_object* v___f_3107_; lean_object* v___x_3108_; 
v___x_3105_ = lean_box(v_pu_3104_);
v___f_3106_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instTraverseFVarAlt___lam__4___boxed), 6, 1);
lean_closure_set(v___f_3106_, 0, v___x_3105_);
v___f_3107_ = ((lean_object*)(l_Lean_Compiler_LCNF_instTraverseFVarAlt___closed__0));
v___x_3108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3108_, 0, v___f_3106_);
lean_ctor_set(v___x_3108_, 1, v___f_3107_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instTraverseFVarAlt___boxed(lean_object* v_pu_3109_){
_start:
{
uint8_t v_pu_boxed_3110_; lean_object* v_res_3111_; 
v_pu_boxed_3110_ = lean_unbox(v_pu_3109_);
v_res_3111_ = l_Lean_Compiler_LCNF_instTraverseFVarAlt(v_pu_boxed_3110_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0(lean_object* v_toPure_3114_, lean_object* v_____do__lift_3115_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3115_))
{
lean_object* v_val_3118_; uint8_t v___x_3119_; 
v_val_3118_ = lean_ctor_get(v_____do__lift_3115_, 0);
v___x_3119_ = lean_unbox(v_val_3118_);
if (v___x_3119_ == 0)
{
lean_object* v___x_3120_; lean_object* v___x_3121_; 
v___x_3120_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___closed__0));
v___x_3121_ = lean_apply_2(v_toPure_3114_, lean_box(0), v___x_3120_);
return v___x_3121_;
}
else
{
lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3122_ = lean_box(0);
v___x_3123_ = lean_apply_2(v_toPure_3114_, lean_box(0), v___x_3122_);
return v___x_3123_;
}
}
else
{
lean_object* v___x_3116_; lean_object* v___x_3117_; 
v___x_3116_ = lean_box(0);
v___x_3117_ = lean_apply_2(v_toPure_3114_, lean_box(0), v___x_3116_);
return v___x_3117_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___boxed(lean_object* v_toPure_3124_, lean_object* v_____do__lift_3125_){
_start:
{
lean_object* v_res_3126_; 
v_res_3126_ = l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0(v_toPure_3124_, v_____do__lift_3125_);
lean_dec(v_____do__lift_3125_);
return v_res_3126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__1(lean_object* v_toPure_3127_, uint8_t v_____do__lift_3128_){
_start:
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3129_ = lean_box(v_____do__lift_3128_);
v___x_3130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3130_, 0, v___x_3129_);
v___x_3131_ = lean_apply_2(v_toPure_3127_, lean_box(0), v___x_3130_);
return v___x_3131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__1___boxed(lean_object* v_toPure_3132_, lean_object* v_____do__lift_3133_){
_start:
{
uint8_t v_____do__lift_145__boxed_3134_; lean_object* v_res_3135_; 
v_____do__lift_145__boxed_3134_ = lean_unbox(v_____do__lift_3133_);
v_res_3135_ = l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__1(v_toPure_3132_, v_____do__lift_145__boxed_3134_);
return v_res_3135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg(lean_object* v_inst_3136_, lean_object* v_f_3137_, lean_object* v_fvar_3138_){
_start:
{
lean_object* v_toApplicative_3139_; lean_object* v_toBind_3140_; lean_object* v_toPure_3141_; lean_object* v___x_3142_; lean_object* v___f_3143_; lean_object* v___f_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; 
v_toApplicative_3139_ = lean_ctor_get(v_inst_3136_, 0);
lean_inc_ref(v_toApplicative_3139_);
v_toBind_3140_ = lean_ctor_get(v_inst_3136_, 1);
lean_inc_n(v_toBind_3140_, 2);
lean_dec_ref(v_inst_3136_);
v_toPure_3141_ = lean_ctor_get(v_toApplicative_3139_, 1);
lean_inc_n(v_toPure_3141_, 2);
lean_dec_ref(v_toApplicative_3139_);
v___x_3142_ = lean_apply_1(v_f_3137_, v_fvar_3138_);
v___f_3143_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3143_, 0, v_toPure_3141_);
v___f_3144_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3144_, 0, v_toPure_3141_);
v___x_3145_ = lean_apply_4(v_toBind_3140_, lean_box(0), lean_box(0), v___x_3142_, v___f_3144_);
v___x_3146_ = lean_apply_4(v_toBind_3140_, lean_box(0), lean_box(0), v___x_3145_, v___f_3143_);
return v___x_3146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go(lean_object* v_m_3147_, lean_object* v_inst_3148_, lean_object* v_f_3149_, lean_object* v_fvar_3150_){
_start:
{
lean_object* v___x_3151_; 
v___x_3151_ = l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg(v_inst_3148_, v_f_3149_, v_fvar_3150_);
return v___x_3151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM___redArg___lam__0(lean_object* v_toPure_3152_, lean_object* v_____do__lift_3153_){
_start:
{
if (lean_obj_tag(v_____do__lift_3153_) == 0)
{
uint8_t v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3154_ = 1;
v___x_3155_ = lean_box(v___x_3154_);
v___x_3156_ = lean_apply_2(v_toPure_3152_, lean_box(0), v___x_3155_);
return v___x_3156_;
}
else
{
uint8_t v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; 
v___x_3157_ = 0;
v___x_3158_ = lean_box(v___x_3157_);
v___x_3159_ = lean_apply_2(v_toPure_3152_, lean_box(0), v___x_3158_);
return v___x_3159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM___redArg___lam__0___boxed(lean_object* v_toPure_3160_, lean_object* v_____do__lift_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_Lean_Compiler_LCNF_anyFVarM___redArg___lam__0(v_toPure_3160_, v_____do__lift_3161_);
lean_dec(v_____do__lift_3161_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM___redArg(lean_object* v_inst_3163_, lean_object* v_inst_3164_, lean_object* v_f_3165_, lean_object* v_x_3166_){
_start:
{
lean_object* v_toApplicative_3167_; lean_object* v_toBind_3168_; lean_object* v_forFVarM_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3190_; 
v_toApplicative_3167_ = lean_ctor_get(v_inst_3163_, 0);
v_toBind_3168_ = lean_ctor_get(v_inst_3163_, 1);
lean_inc(v_toBind_3168_);
v_forFVarM_3169_ = lean_ctor_get(v_inst_3164_, 1);
v_isSharedCheck_3190_ = !lean_is_exclusive(v_inst_3164_);
if (v_isSharedCheck_3190_ == 0)
{
lean_object* v_unused_3191_; 
v_unused_3191_ = lean_ctor_get(v_inst_3164_, 0);
lean_dec(v_unused_3191_);
v___x_3171_ = v_inst_3164_;
v_isShared_3172_ = v_isSharedCheck_3190_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_forFVarM_3169_);
lean_dec(v_inst_3164_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3190_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v___f_3173_; lean_object* v___f_3174_; lean_object* v___f_3175_; lean_object* v___f_3176_; lean_object* v___f_3177_; lean_object* v___x_3179_; 
lean_inc_ref_n(v_inst_3163_, 5);
v___f_3173_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3173_, 0, v_inst_3163_);
v___f_3174_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_3174_, 0, v_inst_3163_);
v___f_3175_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_3175_, 0, v_inst_3163_);
v___f_3176_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3176_, 0, v_inst_3163_);
v___f_3177_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_3177_, 0, v_inst_3163_);
if (v_isShared_3172_ == 0)
{
lean_ctor_set(v___x_3171_, 1, v___f_3174_);
lean_ctor_set(v___x_3171_, 0, v___f_3173_);
v___x_3179_ = v___x_3171_;
goto v_reusejp_3178_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v___f_3173_);
lean_ctor_set(v_reuseFailAlloc_3189_, 1, v___f_3174_);
v___x_3179_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3178_;
}
v_reusejp_3178_:
{
lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v_toPure_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___f_3187_; lean_object* v___x_3188_; 
lean_inc_ref_n(v_inst_3163_, 2);
v___x_3180_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_3180_, 0, lean_box(0));
lean_closure_set(v___x_3180_, 1, v_inst_3163_);
v___x_3181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3179_);
lean_ctor_set(v___x_3181_, 1, v___x_3180_);
lean_ctor_set(v___x_3181_, 2, v___f_3175_);
lean_ctor_set(v___x_3181_, 3, v___f_3176_);
lean_ctor_set(v___x_3181_, 4, v___f_3177_);
v___x_3182_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_3182_, 0, lean_box(0));
lean_closure_set(v___x_3182_, 1, v_inst_3163_);
v___x_3183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3183_, 0, v___x_3181_);
lean_ctor_set(v___x_3183_, 1, v___x_3182_);
v_toPure_3184_ = lean_ctor_get(v_toApplicative_3167_, 1);
lean_inc(v_toPure_3184_);
v___x_3185_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go), 4, 3);
lean_closure_set(v___x_3185_, 0, lean_box(0));
lean_closure_set(v___x_3185_, 1, v_inst_3163_);
lean_closure_set(v___x_3185_, 2, v_f_3165_);
v___x_3186_ = lean_apply_4(v_forFVarM_3169_, lean_box(0), v___x_3183_, v___x_3185_, v_x_3166_);
v___f_3187_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_anyFVarM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3187_, 0, v_toPure_3184_);
v___x_3188_ = lean_apply_4(v_toBind_3168_, lean_box(0), lean_box(0), v___x_3186_, v___f_3187_);
return v___x_3188_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVarM(lean_object* v_m_3192_, lean_object* v_00_u03b1_3193_, lean_object* v_inst_3194_, lean_object* v_inst_3195_, lean_object* v_f_3196_, lean_object* v_x_3197_){
_start:
{
lean_object* v___x_3198_; 
v___x_3198_ = l_Lean_Compiler_LCNF_anyFVarM___redArg(v_inst_3194_, v_inst_3195_, v_f_3196_, v_x_3197_);
return v___x_3198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg___lam__0(lean_object* v_toPure_3199_, lean_object* v_____do__lift_3200_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3200_))
{
lean_object* v_val_3203_; uint8_t v___x_3204_; 
v_val_3203_ = lean_ctor_get(v_____do__lift_3200_, 0);
v___x_3204_ = lean_unbox(v_val_3203_);
if (v___x_3204_ == 0)
{
lean_object* v___x_3205_; lean_object* v___x_3206_; 
v___x_3205_ = lean_box(0);
v___x_3206_ = lean_apply_2(v_toPure_3199_, lean_box(0), v___x_3205_);
return v___x_3206_;
}
else
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3207_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__0___closed__0));
v___x_3208_ = lean_apply_2(v_toPure_3199_, lean_box(0), v___x_3207_);
return v___x_3208_;
}
}
else
{
lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3201_ = lean_box(0);
v___x_3202_ = lean_apply_2(v_toPure_3199_, lean_box(0), v___x_3201_);
return v___x_3202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg___lam__0___boxed(lean_object* v_toPure_3209_, lean_object* v_____do__lift_3210_){
_start:
{
lean_object* v_res_3211_; 
v_res_3211_ = l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg___lam__0(v_toPure_3209_, v_____do__lift_3210_);
lean_dec(v_____do__lift_3210_);
return v_res_3211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg(lean_object* v_inst_3212_, lean_object* v_f_3213_, lean_object* v_fvar_3214_){
_start:
{
lean_object* v_toApplicative_3215_; lean_object* v_toBind_3216_; lean_object* v_toPure_3217_; lean_object* v___x_3218_; lean_object* v___f_3219_; lean_object* v___f_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; 
v_toApplicative_3215_ = lean_ctor_get(v_inst_3212_, 0);
lean_inc_ref(v_toApplicative_3215_);
v_toBind_3216_ = lean_ctor_get(v_inst_3212_, 1);
lean_inc_n(v_toBind_3216_, 2);
lean_dec_ref(v_inst_3212_);
v_toPure_3217_ = lean_ctor_get(v_toApplicative_3215_, 1);
lean_inc_n(v_toPure_3217_, 2);
lean_dec_ref(v_toApplicative_3215_);
v___x_3218_ = lean_apply_1(v_f_3213_, v_fvar_3214_);
v___f_3219_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3219_, 0, v_toPure_3217_);
v___f_3220_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_anyFVarM_go___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3220_, 0, v_toPure_3217_);
v___x_3221_ = lean_apply_4(v_toBind_3216_, lean_box(0), lean_box(0), v___x_3218_, v___f_3220_);
v___x_3222_ = lean_apply_4(v_toBind_3216_, lean_box(0), lean_box(0), v___x_3221_, v___f_3219_);
return v___x_3222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go(lean_object* v_m_3223_, lean_object* v_inst_3224_, lean_object* v_f_3225_, lean_object* v_fvar_3226_){
_start:
{
lean_object* v___x_3227_; 
v___x_3227_ = l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go___redArg(v_inst_3224_, v_f_3225_, v_fvar_3226_);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM___redArg___lam__0(lean_object* v_toPure_3228_, lean_object* v_____do__lift_3229_){
_start:
{
if (lean_obj_tag(v_____do__lift_3229_) == 1)
{
uint8_t v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; 
v___x_3230_ = 1;
v___x_3231_ = lean_box(v___x_3230_);
v___x_3232_ = lean_apply_2(v_toPure_3228_, lean_box(0), v___x_3231_);
return v___x_3232_;
}
else
{
uint8_t v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3233_ = 0;
v___x_3234_ = lean_box(v___x_3233_);
v___x_3235_ = lean_apply_2(v_toPure_3228_, lean_box(0), v___x_3234_);
return v___x_3235_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM___redArg___lam__0___boxed(lean_object* v_toPure_3236_, lean_object* v_____do__lift_3237_){
_start:
{
lean_object* v_res_3238_; 
v_res_3238_ = l_Lean_Compiler_LCNF_allFVarM___redArg___lam__0(v_toPure_3236_, v_____do__lift_3237_);
lean_dec(v_____do__lift_3237_);
return v_res_3238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM___redArg(lean_object* v_inst_3239_, lean_object* v_inst_3240_, lean_object* v_f_3241_, lean_object* v_x_3242_){
_start:
{
lean_object* v_toApplicative_3243_; lean_object* v_toBind_3244_; lean_object* v_forFVarM_3245_; lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3266_; 
v_toApplicative_3243_ = lean_ctor_get(v_inst_3239_, 0);
v_toBind_3244_ = lean_ctor_get(v_inst_3239_, 1);
lean_inc(v_toBind_3244_);
v_forFVarM_3245_ = lean_ctor_get(v_inst_3240_, 1);
v_isSharedCheck_3266_ = !lean_is_exclusive(v_inst_3240_);
if (v_isSharedCheck_3266_ == 0)
{
lean_object* v_unused_3267_; 
v_unused_3267_ = lean_ctor_get(v_inst_3240_, 0);
lean_dec(v_unused_3267_);
v___x_3247_ = v_inst_3240_;
v_isShared_3248_ = v_isSharedCheck_3266_;
goto v_resetjp_3246_;
}
else
{
lean_inc(v_forFVarM_3245_);
lean_dec(v_inst_3240_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3266_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v___f_3249_; lean_object* v___f_3250_; lean_object* v___f_3251_; lean_object* v___f_3252_; lean_object* v___f_3253_; lean_object* v___x_3255_; 
lean_inc_ref_n(v_inst_3239_, 5);
v___f_3249_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3249_, 0, v_inst_3239_);
v___f_3250_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_3250_, 0, v_inst_3239_);
v___f_3251_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_3251_, 0, v_inst_3239_);
v___f_3252_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3252_, 0, v_inst_3239_);
v___f_3253_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_3253_, 0, v_inst_3239_);
if (v_isShared_3248_ == 0)
{
lean_ctor_set(v___x_3247_, 1, v___f_3250_);
lean_ctor_set(v___x_3247_, 0, v___f_3249_);
v___x_3255_ = v___x_3247_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v___f_3249_);
lean_ctor_set(v_reuseFailAlloc_3265_, 1, v___f_3250_);
v___x_3255_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v_toPure_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___f_3263_; lean_object* v___x_3264_; 
lean_inc_ref_n(v_inst_3239_, 2);
v___x_3256_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_3256_, 0, lean_box(0));
lean_closure_set(v___x_3256_, 1, v_inst_3239_);
v___x_3257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3257_, 0, v___x_3255_);
lean_ctor_set(v___x_3257_, 1, v___x_3256_);
lean_ctor_set(v___x_3257_, 2, v___f_3251_);
lean_ctor_set(v___x_3257_, 3, v___f_3252_);
lean_ctor_set(v___x_3257_, 4, v___f_3253_);
v___x_3258_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_3258_, 0, lean_box(0));
lean_closure_set(v___x_3258_, 1, v_inst_3239_);
v___x_3259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3259_, 0, v___x_3257_);
lean_ctor_set(v___x_3259_, 1, v___x_3258_);
v_toPure_3260_ = lean_ctor_get(v_toApplicative_3243_, 1);
lean_inc(v_toPure_3260_);
v___x_3261_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FVarUtil_0__Lean_Compiler_LCNF_allFVarM_go), 4, 3);
lean_closure_set(v___x_3261_, 0, lean_box(0));
lean_closure_set(v___x_3261_, 1, v_inst_3239_);
lean_closure_set(v___x_3261_, 2, v_f_3241_);
v___x_3262_ = lean_apply_4(v_forFVarM_3245_, lean_box(0), v___x_3259_, v___x_3261_, v_x_3242_);
v___f_3263_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_allFVarM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3263_, 0, v_toPure_3260_);
v___x_3264_ = lean_apply_4(v_toBind_3244_, lean_box(0), lean_box(0), v___x_3262_, v___f_3263_);
return v___x_3264_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVarM(lean_object* v_m_3268_, lean_object* v_00_u03b1_3269_, lean_object* v_inst_3270_, lean_object* v_inst_3271_, lean_object* v_f_3272_, lean_object* v_x_3273_){
_start:
{
lean_object* v___x_3274_; 
v___x_3274_ = l_Lean_Compiler_LCNF_allFVarM___redArg(v_inst_3270_, v_inst_3271_, v_f_3272_, v_x_3273_);
return v___x_3274_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_anyFVar___redArg___lam__0(lean_object* v_f_3275_, lean_object* v_x_3276_){
_start:
{
lean_object* v___x_3277_; uint8_t v___x_3278_; 
v___x_3277_ = lean_apply_1(v_f_3275_, v_x_3276_);
v___x_3278_ = lean_unbox(v___x_3277_);
return v___x_3278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg___lam__0___boxed(lean_object* v_f_3279_, lean_object* v_x_3280_){
_start:
{
uint8_t v_res_3281_; lean_object* v_r_3282_; 
v_res_3281_ = l_Lean_Compiler_LCNF_anyFVar___redArg___lam__0(v_f_3279_, v_x_3280_);
v_r_3282_ = lean_box(v_res_3281_);
return v_r_3282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVar___redArg(lean_object* v_inst_3302_, lean_object* v_f_3303_, lean_object* v_x_3304_){
_start:
{
lean_object* v___f_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; 
v___f_3305_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_anyFVar___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3305_, 0, v_f_3303_);
v___x_3306_ = ((lean_object*)(l_Lean_Compiler_LCNF_anyFVar___redArg___closed__9));
v___x_3307_ = l_Lean_Compiler_LCNF_anyFVarM___redArg(v___x_3306_, v_inst_3302_, v___f_3305_, v_x_3304_);
return v___x_3307_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_anyFVar(lean_object* v_00_u03b1_3308_, lean_object* v_inst_3309_, lean_object* v_f_3310_, lean_object* v_x_3311_){
_start:
{
lean_object* v___x_3312_; uint8_t v___x_3313_; 
v___x_3312_ = l_Lean_Compiler_LCNF_anyFVar___redArg(v_inst_3309_, v_f_3310_, v_x_3311_);
v___x_3313_ = lean_unbox(v___x_3312_);
lean_dec(v___x_3312_);
return v___x_3313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyFVar___boxed(lean_object* v_00_u03b1_3314_, lean_object* v_inst_3315_, lean_object* v_f_3316_, lean_object* v_x_3317_){
_start:
{
uint8_t v_res_3318_; lean_object* v_r_3319_; 
v_res_3318_ = l_Lean_Compiler_LCNF_anyFVar(v_00_u03b1_3314_, v_inst_3315_, v_f_3316_, v_x_3317_);
v_r_3319_ = lean_box(v_res_3318_);
return v_r_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVar___redArg(lean_object* v_inst_3320_, lean_object* v_f_3321_, lean_object* v_x_3322_){
_start:
{
lean_object* v___f_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; 
v___f_3323_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_anyFVar___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3323_, 0, v_f_3321_);
v___x_3324_ = ((lean_object*)(l_Lean_Compiler_LCNF_anyFVar___redArg___closed__9));
v___x_3325_ = l_Lean_Compiler_LCNF_allFVarM___redArg(v___x_3324_, v_inst_3320_, v___f_3323_, v_x_3322_);
return v___x_3325_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_allFVar(lean_object* v_00_u03b1_3326_, lean_object* v_inst_3327_, lean_object* v_f_3328_, lean_object* v_x_3329_){
_start:
{
lean_object* v___x_3330_; uint8_t v___x_3331_; 
v___x_3330_ = l_Lean_Compiler_LCNF_allFVar___redArg(v_inst_3327_, v_f_3328_, v_x_3329_);
v___x_3331_ = lean_unbox(v___x_3330_);
lean_dec(v___x_3330_);
return v___x_3331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_allFVar___boxed(lean_object* v_00_u03b1_3332_, lean_object* v_inst_3333_, lean_object* v_f_3334_, lean_object* v_x_3335_){
_start:
{
uint8_t v_res_3336_; lean_object* v_r_3337_; 
v_res_3336_ = l_Lean_Compiler_LCNF_allFVar(v_00_u03b1_3332_, v_inst_3333_, v_f_3334_, v_x_3335_);
v_r_3337_ = lean_box(v_res_3336_);
return v_r_3337_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_FVarUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_FVarUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_FVarUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_FVarUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_FVarUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_FVarUtil(builtin);
}
#ifdef __cplusplus
}
#endif
