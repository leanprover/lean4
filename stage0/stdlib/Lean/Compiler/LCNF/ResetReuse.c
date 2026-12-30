// Lean compiler output
// Module: Lean.Compiler.LCNF.ResetReuse
// Imports: public import Lean.Compiler.LCNF.CompilerM public import Lean.Compiler.LCNF.PassManager import Lean.Compiler.LCNF.LiveVars import Lean.Compiler.LCNF.DependsOn import Lean.Compiler.LCNF.PhaseExt import Lean.Compiler.LCNF.PropagateBorrow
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
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(uint8_t, lean_object*);
lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object*);
uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_CodeDecl_dependsOn(uint8_t, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(uint8_t, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_isFVarLiveIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_analyzePropagatedBorrows(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_applyOwnedness(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint8_t l_Lean_Compiler_LCNF_instBEqOwnedness_beq(uint8_t, uint8_t);
uint8_t l_Lean_Compiler_LCNF_CtorInfo_isScalar(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateContImp"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.S.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Compiler.LCNF.ResetReuse"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tobj"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__2_value),LEAN_SCALAR_PTR_LITERAL(25, 168, 138, 20, 203, 141, 233, 12)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.D.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.Code.insertResetReuse"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 100, .m_capacity = 100, .m_length = 99, .m_data = "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.Decl.insertResetReuseCore.collectResets"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_insertResetReuse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "resetReuse"};
static const lean_object* l_Lean_Compiler_LCNF_insertResetReuse___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_insertResetReuse___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_insertResetReuse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_insertResetReuse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 201, 93, 114, 179, 16, 247, 72)}};
static const lean_object* l_Lean_Compiler_LCNF_insertResetReuse___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_insertResetReuse___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_insertResetReuse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_insertResetReuse___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_insertResetReuse___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_insertResetReuse___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_insertResetReuse___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_insertResetReuse;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_insertResetReuse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(42, 22, 75, 214, 119, 69, 48, 225)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ResetReuse"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(16, 165, 194, 12, 198, 157, 117, 65)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(105, 150, 117, 254, 63, 70, 178, 234)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(44, 242, 201, 181, 138, 172, 149, 255)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(182, 154, 112, 50, 132, 225, 68, 23)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(31, 182, 243, 139, 183, 248, 56, 98)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(190, 130, 185, 126, 60, 87, 109, 106)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(223, 224, 225, 246, 174, 48, 45, 78)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(146, 47, 104, 191, 68, 113, 248, 179)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(96, 193, 129, 108, 61, 130, 124, 18)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(217, 251, 249, 254, 208, 86, 150, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(8, 85, 80, 162, 8, 82, 178, 101)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(lean_object* v_c_u2081_1_, lean_object* v_c_u2082_2_, lean_object* v_a_3_){
_start:
{
lean_object* v_name_5_; lean_object* v_size_6_; lean_object* v_usize_7_; lean_object* v_ssize_8_; lean_object* v_name_9_; lean_object* v_size_10_; lean_object* v_usize_11_; lean_object* v_ssize_12_; uint8_t v___x_13_; 
v_name_5_ = lean_ctor_get(v_c_u2081_1_, 0);
v_size_6_ = lean_ctor_get(v_c_u2081_1_, 2);
v_usize_7_ = lean_ctor_get(v_c_u2081_1_, 3);
v_ssize_8_ = lean_ctor_get(v_c_u2081_1_, 4);
v_name_9_ = lean_ctor_get(v_c_u2082_2_, 0);
v_size_10_ = lean_ctor_get(v_c_u2082_2_, 2);
v_usize_11_ = lean_ctor_get(v_c_u2082_2_, 3);
v_ssize_12_ = lean_ctor_get(v_c_u2082_2_, 4);
v___x_13_ = lean_nat_dec_eq(v_size_6_, v_size_10_);
if (v___x_13_ == 0)
{
uint8_t v_tag_14_; lean_object* v___x_15_; 
v_tag_14_ = 0;
v___x_15_ = lean_box(v___x_13_);
struct lean_results_1 _res = {v___x_15_, v_tag_14_};
return _res;
}
else
{
uint8_t v___x_16_; 
v___x_16_ = lean_nat_dec_eq(v_usize_7_, v_usize_11_);
if (v___x_16_ == 0)
{
uint8_t v_tag_17_; lean_object* v___x_18_; 
v_tag_17_ = 0;
v___x_18_ = lean_box(v___x_16_);
struct lean_results_1 _res = {v___x_18_, v_tag_17_};
return _res;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = lean_nat_dec_eq(v_ssize_8_, v_ssize_12_);
if (v___x_19_ == 0)
{
uint8_t v_tag_20_; lean_object* v___x_21_; 
v_tag_20_ = 0;
v___x_21_ = lean_box(v___x_19_);
struct lean_results_1 _res = {v___x_21_, v_tag_20_};
return _res;
}
else
{
uint8_t v_relaxedReuse_22_; 
v_relaxedReuse_22_ = lean_ctor_get_uint8(v_a_3_, sizeof(void*)*2);
if (v_relaxedReuse_22_ == 0)
{
lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v___x_25_; uint8_t v_tag_26_; lean_object* v___x_27_; 
v___x_23_ = l_Lean_Name_getPrefix(v_name_5_);
v___x_24_ = l_Lean_Name_getPrefix(v_name_9_);
v___x_25_ = lean_name_eq(v___x_23_, v___x_24_);
lean_dec(v___x_24_);
lean_dec(v___x_23_);
v_tag_26_ = 0;
v___x_27_ = lean_box(v___x_25_);
struct lean_results_1 _res = {v___x_27_, v_tag_26_};
return _res;
}
else
{
uint8_t v_tag_28_; lean_object* v___x_29_; 
v_tag_28_ = 0;
v___x_29_ = lean_box(v_relaxedReuse_22_);
struct lean_results_1 _res = {v___x_29_, v_tag_28_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg___boxed(lean_object* v_c_u2081_30_, lean_object* v_c_u2082_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v_res_34_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_c_u2081_30_, v_c_u2082_31_, v_a_32_);
v_res_34_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_34_, 0, _res.v0);
}
lean_dec_ref(v_a_32_);
lean_dec_ref(v_c_u2082_31_);
lean_dec_ref(v_c_u2081_30_);
return v_res_34_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(lean_object* v_c_u2081_35_, lean_object* v_c_u2082_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
return l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_c_u2081_35_, v_c_u2082_36_, v_a_37_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___boxed(lean_object* v_c_u2081_45_, lean_object* v_c_u2082_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(v_c_u2081_45_, v_c_u2082_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v_a_51_);
lean_dec_ref(v_a_50_);
lean_dec(v_a_49_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_c_u2082_46_);
lean_dec_ref(v_c_u2081_45_);
return v_res_53_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0(lean_object* v_msg_55_){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_57_ = lean_panic_fn_borrowed(v___x_56_, v_msg_55_);
return v___x_57_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0(void){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_instMonadEIO___redArg();
return v___x_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(lean_object* v_msg_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v_toApplicative_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_107_; 
v___x_68_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_69_ = l_StateRefT_x27_instMonad___redArg(v___x_68_);
v_toApplicative_70_ = lean_ctor_get(v___x_69_, 0);
v_isSharedCheck_107_ = !lean_is_exclusive(v___x_69_);
if (v_isSharedCheck_107_ == 0)
{
lean_object* v_unused_108_; 
v_unused_108_ = lean_ctor_get(v___x_69_, 1);
lean_dec(v_unused_108_);
v___x_72_ = v___x_69_;
v_isShared_73_ = v_isSharedCheck_107_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_toApplicative_70_);
lean_dec(v___x_69_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_107_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v_toFunctor_74_; lean_object* v_toSeq_75_; lean_object* v_toSeqLeft_76_; lean_object* v_toSeqRight_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_105_; 
v_toFunctor_74_ = lean_ctor_get(v_toApplicative_70_, 0);
v_toSeq_75_ = lean_ctor_get(v_toApplicative_70_, 2);
v_toSeqLeft_76_ = lean_ctor_get(v_toApplicative_70_, 3);
v_toSeqRight_77_ = lean_ctor_get(v_toApplicative_70_, 4);
v_isSharedCheck_105_ = !lean_is_exclusive(v_toApplicative_70_);
if (v_isSharedCheck_105_ == 0)
{
lean_object* v_unused_106_; 
v_unused_106_ = lean_ctor_get(v_toApplicative_70_, 1);
lean_dec(v_unused_106_);
v___x_79_ = v_toApplicative_70_;
v_isShared_80_ = v_isSharedCheck_105_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_toSeqRight_77_);
lean_inc(v_toSeqLeft_76_);
lean_inc(v_toSeq_75_);
lean_inc(v_toFunctor_74_);
lean_dec(v_toApplicative_70_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_105_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___f_81_; lean_object* v___f_82_; lean_object* v___f_83_; lean_object* v___f_84_; lean_object* v___x_85_; lean_object* v___f_86_; lean_object* v___f_87_; lean_object* v___f_88_; lean_object* v___x_90_; 
v___f_81_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_82_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_74_);
v___f_83_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_83_, 0, v_toFunctor_74_);
v___f_84_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_84_, 0, v_toFunctor_74_);
v___x_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_85_, 0, v___f_83_);
lean_ctor_set(v___x_85_, 1, v___f_84_);
v___f_86_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_86_, 0, v_toSeqRight_77_);
v___f_87_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_87_, 0, v_toSeqLeft_76_);
v___f_88_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_88_, 0, v_toSeq_75_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 4, v___f_86_);
lean_ctor_set(v___x_79_, 3, v___f_87_);
lean_ctor_set(v___x_79_, 2, v___f_88_);
lean_ctor_set(v___x_79_, 1, v___f_81_);
lean_ctor_set(v___x_79_, 0, v___x_85_);
v___x_90_ = v___x_79_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_104_; 
v_reuseFailAlloc_104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_104_, 0, v___x_85_);
lean_ctor_set(v_reuseFailAlloc_104_, 1, v___f_81_);
lean_ctor_set(v_reuseFailAlloc_104_, 2, v___f_88_);
lean_ctor_set(v_reuseFailAlloc_104_, 3, v___f_87_);
lean_ctor_set(v_reuseFailAlloc_104_, 4, v___f_86_);
v___x_90_ = v_reuseFailAlloc_104_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
lean_object* v___x_92_; 
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 1, v___f_82_);
lean_ctor_set(v___x_72_, 0, v___x_90_);
v___x_92_ = v___x_72_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___x_90_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v___f_82_);
v___x_92_ = v_reuseFailAlloc_103_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___f_99_; lean_object* v___f_100_; lean_object* v___x_2936__overap_101_; lean_object* v___x_102_; 
v___x_93_ = l_StateRefT_x27_instMonad___redArg(v___x_92_);
v___x_94_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_95_ = 0;
v___x_96_ = lean_box(v___x_95_);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_94_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
v___x_98_ = l_instInhabitedOfMonad___redArg(v___x_93_, v___x_97_);
v___f_99_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_99_, 0, v___x_98_);
v___f_100_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_100_, 0, v___f_99_);
v___x_2936__overap_101_ = lean_panic_fn_borrowed(v___f_100_, v_msg_61_);
lean_dec_ref(v___f_100_);
lean_inc(v___y_66_);
lean_inc_ref(v___y_65_);
lean_inc(v___y_64_);
lean_inc_ref(v___y_63_);
lean_inc_ref(v___y_62_);
v___x_102_ = lean_apply_6(v___x_2936__overap_101_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_102_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_102_);
lean_dec_ref(v___x_102_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___boxed(lean_object* v_msg_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v_msg_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec_ref(v___y_110_);
return v_res_116_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(lean_object* v_as_117_, size_t v_i_118_, size_t v_stop_119_){
_start:
{
uint8_t v___x_120_; 
v___x_120_ = lean_usize_dec_eq(v_i_118_, v_stop_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_121_ = lean_array_uget_borrowed(v_as_117_, v_i_118_);
v___x_122_ = lean_unbox(v___x_121_);
if (v___x_122_ == 0)
{
size_t v___x_123_; size_t v___x_124_; 
v___x_123_ = ((size_t)1ULL);
v___x_124_ = lean_usize_add(v_i_118_, v___x_123_);
v_i_118_ = v___x_124_;
goto _start;
}
else
{
uint8_t v___x_126_; 
v___x_126_ = lean_unbox(v___x_121_);
return v___x_126_;
}
}
else
{
uint8_t v___x_127_; 
v___x_127_ = 0;
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2___boxed(lean_object* v_as_128_, lean_object* v_i_129_, lean_object* v_stop_130_){
_start:
{
size_t v_i_boxed_131_; size_t v_stop_boxed_132_; uint8_t v_res_133_; lean_object* v_r_134_; 
v_i_boxed_131_ = lean_unbox_usize(v_i_129_);
lean_dec(v_i_129_);
v_stop_boxed_132_ = lean_unbox_usize(v_stop_130_);
lean_dec(v_stop_130_);
v_res_133_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(v_as_128_, v_i_boxed_131_, v_stop_boxed_132_);
lean_dec_ref(v_as_128_);
v_r_134_ = lean_box(v_res_133_);
return v_r_134_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3(void){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_138_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_139_ = lean_unsigned_to_nat(9u);
v___x_140_ = lean_unsigned_to_nat(667u);
v___x_141_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__1));
v___x_142_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__0));
v___x_143_ = l_mkPanicMessageWithDecl(v___x_142_, v___x_141_, v___x_140_, v___x_139_, v___x_138_);
return v___x_143_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_146_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_147_ = lean_unsigned_to_nat(61u);
v___x_148_ = lean_unsigned_to_nat(125u);
v___x_149_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__5));
v___x_150_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_151_ = l_mkPanicMessageWithDecl(v___x_150_, v___x_149_, v___x_148_, v___x_147_, v___x_146_);
return v___x_151_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(lean_object* v_info_152_, lean_object* v_w_153_, lean_object* v_c_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
uint8_t v___y_162_; lean_object* v___y_163_; lean_object* v_k_168_; lean_object* v___y_169_; lean_object* v___y_170_; lean_object* v___y_171_; lean_object* v___y_172_; lean_object* v___y_173_; 
switch(lean_ptr_tag(v_c_154_))
{
case 0:
{
lean_object* v_decl_410_; lean_object* v_value_411_; 
v_decl_410_ = lean_ctor_get(v_c_154_, 0);
lean_inc_ref(v_decl_410_);
v_value_411_ = lean_ctor_get(v_decl_410_, 3);
lean_inc(v_value_411_);
if (lean_obj_tag(v_value_411_) == 5)
{
lean_object* v_k_412_; lean_object* v_fvarId_413_; lean_object* v_binderName_414_; lean_object* v_type_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_450_; 
v_k_412_ = lean_ctor_get(v_c_154_, 1);
v_fvarId_413_ = lean_ctor_get(v_decl_410_, 0);
v_binderName_414_ = lean_ctor_get(v_decl_410_, 1);
v_type_415_ = lean_ctor_get(v_decl_410_, 2);
v_isSharedCheck_450_ = !lean_is_exclusive(v_decl_410_);
if (v_isSharedCheck_450_ == 0)
{
lean_object* v_unused_451_; 
v_unused_451_ = lean_ctor_get(v_decl_410_, 3);
lean_dec(v_unused_451_);
v___x_417_ = v_decl_410_;
v_isShared_418_ = v_isSharedCheck_450_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_type_415_);
lean_inc(v_binderName_414_);
lean_inc(v_fvarId_413_);
lean_dec(v_decl_410_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_450_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v_i_419_; lean_object* v_args_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_449_; 
v_i_419_ = lean_ctor_get(v_value_411_, 0);
v_args_420_ = lean_ctor_get(v_value_411_, 1);
v_isSharedCheck_449_ = !lean_is_exclusive(v_value_411_);
if (v_isSharedCheck_449_ == 0)
{
v___x_422_ = v_value_411_;
v_isShared_423_ = v_isSharedCheck_449_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_args_420_);
lean_inc(v_i_419_);
lean_dec(v_value_411_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_449_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
uint8_t v___x_424_; lean_object* v___x_426_; 
v___x_424_ = 1;
lean_inc_ref(v_args_420_);
lean_inc_ref(v_i_419_);
if (v_isShared_423_ == 0)
{
v___x_426_ = v___x_422_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_i_419_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_args_420_);
v___x_426_ = v_reuseFailAlloc_448_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
lean_object* v___x_428_; 
lean_inc_ref(v_type_415_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 3, v___x_426_);
v___x_428_ = v___x_417_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_fvarId_413_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_binderName_414_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v_type_415_);
lean_ctor_set(v_reuseFailAlloc_447_, 3, v___x_426_);
v___x_428_ = v_reuseFailAlloc_447_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
lean_object* v___y_429_; uint8_t v___y_430_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_info_152_, v_i_419_, v_a_155_);
v___y_429_ = _res.v0;
v___y_430_ = _res.v1;
}
if (v___y_430_ == 0)
{
uint8_t v___y_432_; uint8_t v___x_440_; 
v___x_440_ = lean_unbox(v___y_429_);
if (v___x_440_ == 0)
{
lean_dec(v___y_429_);
lean_dec_ref(v___x_428_);
lean_dec_ref(v_args_420_);
lean_dec_ref(v_i_419_);
lean_dec_ref(v_type_415_);
lean_inc_ref(v_k_412_);
v_k_168_ = v_k_412_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
v___y_173_ = v_a_159_;
goto v___jp_167_;
}
else
{
lean_object* v_cidx_441_; lean_object* v_cidx_442_; uint8_t v___x_443_; 
lean_inc_ref(v_k_412_);
lean_dec_ref_known(v_c_154_, 2);
v_cidx_441_ = lean_ctor_get(v_info_152_, 1);
v_cidx_442_ = lean_ctor_get(v_i_419_, 1);
v___x_443_ = lean_nat_dec_eq(v_cidx_441_, v_cidx_442_);
if (v___x_443_ == 0)
{
uint8_t v___x_444_; 
v___x_444_ = lean_unbox(v___y_429_);
v___y_432_ = v___x_444_;
goto v___jp_431_;
}
else
{
uint8_t v___x_445_; 
v___x_445_ = 0;
v___y_432_ = v___x_445_;
goto v___jp_431_;
}
}
v___jp_431_:
{
lean_object* v___x_433_; lean_object* v___y_434_; uint8_t v___y_435_; 
v___x_433_ = lean_alloc_ctor(12, 3, 1);
lean_ctor_set(v___x_433_, 0, v_w_153_);
lean_ctor_set(v___x_433_, 1, v_i_419_);
lean_ctor_set(v___x_433_, 2, v_args_420_);
lean_ctor_set_uint8(v___x_433_, sizeof(void*)*3, v___y_432_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_424_, v___x_428_, v_type_415_, v___x_433_, v_a_157_);
v___y_434_ = _res.v0;
v___y_435_ = _res.v1;
}
if (v___y_435_ == 0)
{
lean_object* v___x_436_; lean_object* v___x_437_; uint8_t v_tag_438_; 
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v___y_434_);
lean_ctor_set(v___x_436_, 1, v_k_412_);
v___x_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v___y_429_);
v_tag_438_ = 0;
struct lean_results_1 _res = {v___x_437_, v_tag_438_};
return _res;
}
else
{
uint8_t v_tag_439_; 
lean_dec(v___y_429_);
lean_dec_ref(v_k_412_);
v_tag_439_ = 1;
struct lean_results_1 _res = {v___y_434_, v_tag_439_};
return _res;
}
}
}
else
{
uint8_t v_tag_446_; 
lean_dec_ref(v___x_428_);
lean_dec_ref(v_args_420_);
lean_dec_ref(v_i_419_);
lean_dec_ref(v_type_415_);
lean_dec_ref_known(v_c_154_, 2);
lean_dec(v_w_153_);
v_tag_446_ = 1;
struct lean_results_1 _res = {v___y_429_, v_tag_446_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_k_452_; 
lean_dec(v_value_411_);
lean_dec_ref(v_decl_410_);
v_k_452_ = lean_ctor_get(v_c_154_, 1);
lean_inc_ref(v_k_452_);
v_k_168_ = v_k_452_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
v___y_173_ = v_a_159_;
goto v___jp_167_;
}
}
case 2:
{
lean_object* v_decl_453_; lean_object* v_k_454_; lean_object* v_params_455_; lean_object* v_type_456_; lean_object* v_value_457_; uint8_t v___x_458_; lean_object* v___y_459_; uint8_t v___y_460_; 
v_decl_453_ = lean_ctor_get(v_c_154_, 0);
v_k_454_ = lean_ctor_get(v_c_154_, 1);
v_params_455_ = lean_ctor_get(v_decl_453_, 2);
v_type_456_ = lean_ctor_get(v_decl_453_, 3);
v_value_457_ = lean_ctor_get(v_decl_453_, 4);
v___x_458_ = 1;
lean_inc_ref(v_value_457_);
lean_inc(v_w_153_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_152_, v_w_153_, v_value_457_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
lean_object* v_snd_461_; uint8_t v___x_462_; 
v_snd_461_ = lean_ctor_get(v___y_459_, 1);
lean_inc(v_snd_461_);
v___x_462_ = lean_unbox(v_snd_461_);
if (v___x_462_ == 0)
{
lean_dec(v_snd_461_);
lean_dec(v___y_459_);
lean_inc_ref(v_k_454_);
v_k_168_ = v_k_454_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
v___y_173_ = v_a_159_;
goto v___jp_167_;
}
else
{
lean_object* v_fst_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_500_; 
lean_dec(v_w_153_);
v_fst_463_ = lean_ctor_get(v___y_459_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v___y_459_);
if (v_isSharedCheck_500_ == 0)
{
lean_object* v_unused_501_; 
v_unused_501_ = lean_ctor_get(v___y_459_, 1);
lean_dec(v_unused_501_);
v___x_465_ = v___y_459_;
v_isShared_466_ = v_isSharedCheck_500_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_fst_463_);
lean_dec(v___y_459_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_500_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___y_467_; uint8_t v___y_468_; 
lean_inc_ref(v_params_455_);
lean_inc_ref(v_type_456_);
lean_inc_ref(v_decl_453_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_458_, v_decl_453_, v_type_456_, v_params_455_, v_fst_463_, v_a_157_);
v___y_467_ = _res.v0;
v___y_468_ = _res.v1;
}
if (v___y_468_ == 0)
{
lean_object* v___y_470_; size_t v___x_475_; size_t v___x_476_; uint8_t v___x_477_; 
v___x_475_ = lean_ptr_addr(v_k_454_);
v___x_476_ = lean_ptr_addr(v_k_454_);
v___x_477_ = lean_usize_dec_eq(v___x_475_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_484_; 
lean_inc_ref(v_k_454_);
v_isSharedCheck_484_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; lean_object* v_unused_486_; 
v_unused_485_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_485_);
v_unused_486_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_486_);
v___x_479_ = v_c_154_;
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
else
{
lean_dec(v_c_154_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_482_; 
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 0, v___y_467_);
v___x_482_ = v___x_479_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v___y_467_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_k_454_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
v___y_470_ = v___x_482_;
goto v___jp_469_;
}
}
}
else
{
size_t v___x_487_; size_t v___x_488_; uint8_t v___x_489_; 
v___x_487_ = lean_ptr_addr(v_decl_453_);
v___x_488_ = lean_ptr_addr(v___y_467_);
v___x_489_ = lean_usize_dec_eq(v___x_487_, v___x_488_);
if (v___x_489_ == 0)
{
lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_496_; 
lean_inc_ref(v_k_454_);
v_isSharedCheck_496_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_496_ == 0)
{
lean_object* v_unused_497_; lean_object* v_unused_498_; 
v_unused_497_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_497_);
v_unused_498_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_498_);
v___x_491_ = v_c_154_;
v_isShared_492_ = v_isSharedCheck_496_;
goto v_resetjp_490_;
}
else
{
lean_dec(v_c_154_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_496_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
lean_object* v___x_494_; 
if (v_isShared_492_ == 0)
{
lean_ctor_set(v___x_491_, 0, v___y_467_);
v___x_494_ = v___x_491_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v___y_467_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v_k_454_);
v___x_494_ = v_reuseFailAlloc_495_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
v___y_470_ = v___x_494_;
goto v___jp_469_;
}
}
}
else
{
lean_dec(v___y_467_);
v___y_470_ = v_c_154_;
goto v___jp_469_;
}
}
v___jp_469_:
{
lean_object* v___x_472_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 0, v___y_470_);
v___x_472_ = v___x_465_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___y_470_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v_snd_461_);
v___x_472_ = v_reuseFailAlloc_474_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
uint8_t v_tag_473_; 
v_tag_473_ = 0;
struct lean_results_1 _res = {v___x_472_, v_tag_473_};
return _res;
}
}
}
else
{
uint8_t v_tag_499_; 
lean_del_object(v___x_465_);
lean_dec(v_snd_461_);
lean_dec_ref_known(v_c_154_, 2);
v_tag_499_ = 1;
struct lean_results_1 _res = {v___y_467_, v_tag_499_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_c_154_, 2);
lean_dec(v_w_153_);
struct lean_results_1 _res = {v___y_459_, v___y_460_};
return _res;
}
}
case 3:
{
uint8_t v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v_tag_505_; 
lean_dec(v_w_153_);
v___x_502_ = 0;
v___x_503_ = lean_box(v___x_502_);
v___x_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_504_, 0, v_c_154_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v_tag_505_ = 0;
struct lean_results_1 _res = {v___x_504_, v_tag_505_};
return _res;
}
case 4:
{
lean_object* v_cases_506_; lean_object* v_typeName_507_; lean_object* v_resultType_508_; lean_object* v_discr_509_; lean_object* v_alts_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_549_; 
v_cases_506_ = lean_ctor_get(v_c_154_, 0);
lean_inc_ref(v_cases_506_);
v_typeName_507_ = lean_ctor_get(v_cases_506_, 0);
v_resultType_508_ = lean_ctor_get(v_cases_506_, 1);
v_discr_509_ = lean_ctor_get(v_cases_506_, 2);
v_alts_510_ = lean_ctor_get(v_cases_506_, 3);
v_isSharedCheck_549_ = !lean_is_exclusive(v_cases_506_);
if (v_isSharedCheck_549_ == 0)
{
v___x_512_ = v_cases_506_;
v_isShared_513_ = v_isSharedCheck_549_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_alts_510_);
lean_inc(v_discr_509_);
lean_inc(v_resultType_508_);
lean_inc(v_typeName_507_);
lean_dec(v_cases_506_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_549_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
size_t v_sz_514_; size_t v___x_515_; lean_object* v___y_516_; uint8_t v___y_517_; 
v_sz_514_ = lean_array_size(v_alts_510_);
v___x_515_ = ((size_t)0ULL);
lean_inc_ref(v_alts_510_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(v_info_152_, v_w_153_, v_sz_514_, v___x_515_, v_alts_510_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_);
v___y_516_ = _res.v0;
v___y_517_ = _res.v1;
}
if (v___y_517_ == 0)
{
lean_object* v___y_519_; uint8_t v___y_520_; lean_object* v___x_524_; lean_object* v_fst_525_; lean_object* v_snd_526_; lean_object* v___y_528_; size_t v___x_534_; size_t v___x_535_; uint8_t v___x_536_; 
v___x_524_ = l_Array_unzip___redArg(v___y_516_);
lean_dec(v___y_516_);
v_fst_525_ = lean_ctor_get(v___x_524_, 0);
lean_inc(v_fst_525_);
v_snd_526_ = lean_ctor_get(v___x_524_, 1);
lean_inc(v_snd_526_);
lean_dec_ref(v___x_524_);
v___x_534_ = lean_ptr_addr(v_alts_510_);
lean_dec_ref(v_alts_510_);
v___x_535_ = lean_ptr_addr(v_fst_525_);
v___x_536_ = lean_usize_dec_eq(v___x_534_, v___x_535_);
if (v___x_536_ == 0)
{
lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_546_; 
v_isSharedCheck_546_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_546_ == 0)
{
lean_object* v_unused_547_; 
v_unused_547_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_547_);
v___x_538_ = v_c_154_;
v_isShared_539_ = v_isSharedCheck_546_;
goto v_resetjp_537_;
}
else
{
lean_dec(v_c_154_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_546_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 3, v_fst_525_);
v___x_541_ = v___x_512_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_typeName_507_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_resultType_508_);
lean_ctor_set(v_reuseFailAlloc_545_, 2, v_discr_509_);
lean_ctor_set(v_reuseFailAlloc_545_, 3, v_fst_525_);
v___x_541_ = v_reuseFailAlloc_545_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
lean_object* v___x_543_; 
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 0, v___x_541_);
v___x_543_ = v___x_538_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v___x_541_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
v___y_528_ = v___x_543_;
goto v___jp_527_;
}
}
}
}
else
{
lean_dec(v_fst_525_);
lean_del_object(v___x_512_);
lean_dec(v_discr_509_);
lean_dec_ref(v_resultType_508_);
lean_dec(v_typeName_507_);
v___y_528_ = v_c_154_;
goto v___jp_527_;
}
v___jp_518_:
{
lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v_tag_523_; 
v___x_521_ = lean_box(v___y_520_);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___y_519_);
lean_ctor_set(v___x_522_, 1, v___x_521_);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
v___jp_527_:
{
lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_529_ = lean_unsigned_to_nat(0u);
v___x_530_ = lean_array_get_size(v_snd_526_);
v___x_531_ = lean_nat_dec_lt(v___x_529_, v___x_530_);
if (v___x_531_ == 0)
{
lean_dec(v_snd_526_);
v___y_519_ = v___y_528_;
v___y_520_ = v___x_531_;
goto v___jp_518_;
}
else
{
if (v___x_531_ == 0)
{
lean_dec(v_snd_526_);
v___y_519_ = v___y_528_;
v___y_520_ = v___x_531_;
goto v___jp_518_;
}
else
{
size_t v___x_532_; uint8_t v___x_533_; 
v___x_532_ = lean_usize_of_nat(v___x_530_);
v___x_533_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(v_snd_526_, v___x_515_, v___x_532_);
lean_dec(v_snd_526_);
v___y_519_ = v___y_528_;
v___y_520_ = v___x_533_;
goto v___jp_518_;
}
}
}
}
else
{
uint8_t v_tag_548_; 
lean_del_object(v___x_512_);
lean_dec_ref(v_alts_510_);
lean_dec(v_discr_509_);
lean_dec_ref(v_resultType_508_);
lean_dec(v_typeName_507_);
lean_dec_ref_known(v_c_154_, 1);
v_tag_548_ = 1;
struct lean_results_1 _res = {v___y_516_, v_tag_548_};
return _res;
}
}
}
case 5:
{
uint8_t v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v_tag_553_; 
lean_dec(v_w_153_);
v___x_550_ = 0;
v___x_551_ = lean_box(v___x_550_);
v___x_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_552_, 0, v_c_154_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
v_tag_553_ = 0;
struct lean_results_1 _res = {v___x_552_, v_tag_553_};
return _res;
}
case 6:
{
uint8_t v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v_tag_557_; 
lean_dec(v_w_153_);
v___x_554_ = 0;
v___x_555_ = lean_box(v___x_554_);
v___x_556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_556_, 0, v_c_154_);
lean_ctor_set(v___x_556_, 1, v___x_555_);
v_tag_557_ = 0;
struct lean_results_1 _res = {v___x_556_, v_tag_557_};
return _res;
}
case 8:
{
lean_object* v_k_558_; 
v_k_558_ = lean_ctor_get(v_c_154_, 3);
lean_inc_ref(v_k_558_);
v_k_168_ = v_k_558_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
v___y_173_ = v_a_159_;
goto v___jp_167_;
}
case 9:
{
lean_object* v_k_559_; 
v_k_559_ = lean_ctor_get(v_c_154_, 5);
lean_inc_ref(v_k_559_);
v_k_168_ = v_k_559_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
v___y_173_ = v_a_159_;
goto v___jp_167_;
}
case 14:
{
lean_object* v_k_560_; 
v_k_560_ = lean_ctor_get(v_c_154_, 3);
lean_inc_ref(v_k_560_);
v_k_168_ = v_k_560_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
v___y_173_ = v_a_159_;
goto v___jp_167_;
}
case 15:
{
uint8_t v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v_tag_564_; 
lean_dec(v_w_153_);
v___x_561_ = 0;
v___x_562_ = lean_box(v___x_561_);
v___x_563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_563_, 0, v_c_154_);
lean_ctor_set(v___x_563_, 1, v___x_562_);
v_tag_564_ = 0;
struct lean_results_1 _res = {v___x_563_, v_tag_564_};
return _res;
}
default: 
{
lean_object* v___x_565_; 
lean_dec_ref(v_c_154_);
lean_dec(v_w_153_);
v___x_565_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v___x_565_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_);
}
}
v___jp_161_:
{
lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v_tag_166_; 
v___x_164_ = lean_box(v___y_162_);
v___x_165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_165_, 0, v___y_163_);
lean_ctor_set(v___x_165_, 1, v___x_164_);
v_tag_166_ = 0;
struct lean_results_1 _res = {v___x_165_, v_tag_166_};
return _res;
}
v___jp_167_:
{
lean_object* v___y_174_; uint8_t v___y_175_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_152_, v_w_153_, v_k_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_);
v___y_174_ = _res.v0;
v___y_175_ = _res.v1;
}
if (v___y_175_ == 0)
{
switch(lean_ptr_tag(v_c_154_))
{
case 0:
{
lean_object* v_fst_176_; lean_object* v_snd_177_; lean_object* v_decl_178_; lean_object* v_k_179_; size_t v___x_180_; size_t v___x_181_; uint8_t v___x_182_; 
v_fst_176_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_176_);
v_snd_177_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_177_);
lean_dec(v___y_174_);
v_decl_178_ = lean_ctor_get(v_c_154_, 0);
v_k_179_ = lean_ctor_get(v_c_154_, 1);
v___x_180_ = lean_ptr_addr(v_k_179_);
v___x_181_ = lean_ptr_addr(v_fst_176_);
v___x_182_ = lean_usize_dec_eq(v___x_180_, v___x_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_190_; 
lean_inc_ref(v_decl_178_);
v_isSharedCheck_190_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_190_ == 0)
{
lean_object* v_unused_191_; lean_object* v_unused_192_; 
v_unused_191_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_191_);
v_unused_192_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_192_);
v___x_184_ = v_c_154_;
v_isShared_185_ = v_isSharedCheck_190_;
goto v_resetjp_183_;
}
else
{
lean_dec(v_c_154_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_190_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_187_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v_fst_176_);
v___x_187_ = v___x_184_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_decl_178_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_fst_176_);
v___x_187_ = v_reuseFailAlloc_189_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
uint8_t v___x_188_; 
v___x_188_ = lean_unbox(v_snd_177_);
lean_dec(v_snd_177_);
v___y_162_ = v___x_188_;
v___y_163_ = v___x_187_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_193_; 
lean_dec(v_fst_176_);
v___x_193_ = lean_unbox(v_snd_177_);
lean_dec(v_snd_177_);
v___y_162_ = v___x_193_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 1:
{
lean_object* v_fst_194_; lean_object* v_snd_195_; lean_object* v_decl_196_; lean_object* v_k_197_; size_t v___x_198_; size_t v___x_199_; uint8_t v___x_200_; 
v_fst_194_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_194_);
v_snd_195_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_195_);
lean_dec(v___y_174_);
v_decl_196_ = lean_ctor_get(v_c_154_, 0);
v_k_197_ = lean_ctor_get(v_c_154_, 1);
v___x_198_ = lean_ptr_addr(v_k_197_);
v___x_199_ = lean_ptr_addr(v_fst_194_);
v___x_200_ = lean_usize_dec_eq(v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_208_; 
lean_inc_ref(v_decl_196_);
v_isSharedCheck_208_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_208_ == 0)
{
lean_object* v_unused_209_; lean_object* v_unused_210_; 
v_unused_209_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_210_);
v___x_202_ = v_c_154_;
v_isShared_203_ = v_isSharedCheck_208_;
goto v_resetjp_201_;
}
else
{
lean_dec(v_c_154_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_208_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_205_; 
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 1, v_fst_194_);
v___x_205_ = v___x_202_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v_decl_196_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_fst_194_);
v___x_205_ = v_reuseFailAlloc_207_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
uint8_t v___x_206_; 
v___x_206_ = lean_unbox(v_snd_195_);
lean_dec(v_snd_195_);
v___y_162_ = v___x_206_;
v___y_163_ = v___x_205_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_211_; 
lean_dec(v_fst_194_);
v___x_211_ = lean_unbox(v_snd_195_);
lean_dec(v_snd_195_);
v___y_162_ = v___x_211_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 2:
{
lean_object* v_fst_212_; lean_object* v_snd_213_; lean_object* v_decl_214_; lean_object* v_k_215_; size_t v___x_216_; size_t v___x_217_; uint8_t v___x_218_; 
v_fst_212_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_212_);
v_snd_213_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_213_);
lean_dec(v___y_174_);
v_decl_214_ = lean_ctor_get(v_c_154_, 0);
v_k_215_ = lean_ctor_get(v_c_154_, 1);
v___x_216_ = lean_ptr_addr(v_k_215_);
v___x_217_ = lean_ptr_addr(v_fst_212_);
v___x_218_ = lean_usize_dec_eq(v___x_216_, v___x_217_);
if (v___x_218_ == 0)
{
lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_226_; 
lean_inc_ref(v_decl_214_);
v_isSharedCheck_226_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; lean_object* v_unused_228_; 
v_unused_227_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_228_);
v___x_220_ = v_c_154_;
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
else
{
lean_dec(v_c_154_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_223_; 
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 1, v_fst_212_);
v___x_223_ = v___x_220_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_decl_214_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_fst_212_);
v___x_223_ = v_reuseFailAlloc_225_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
uint8_t v___x_224_; 
v___x_224_ = lean_unbox(v_snd_213_);
lean_dec(v_snd_213_);
v___y_162_ = v___x_224_;
v___y_163_ = v___x_223_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_229_; 
lean_dec(v_fst_212_);
v___x_229_ = lean_unbox(v_snd_213_);
lean_dec(v_snd_213_);
v___y_162_ = v___x_229_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 7:
{
lean_object* v_fst_230_; lean_object* v_snd_231_; lean_object* v_fvarId_232_; lean_object* v_i_233_; lean_object* v_y_234_; lean_object* v_k_235_; size_t v___x_236_; size_t v___x_237_; uint8_t v___x_238_; 
v_fst_230_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_230_);
v_snd_231_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_231_);
lean_dec(v___y_174_);
v_fvarId_232_ = lean_ctor_get(v_c_154_, 0);
v_i_233_ = lean_ctor_get(v_c_154_, 1);
v_y_234_ = lean_ctor_get(v_c_154_, 2);
v_k_235_ = lean_ctor_get(v_c_154_, 3);
v___x_236_ = lean_ptr_addr(v_k_235_);
v___x_237_ = lean_ptr_addr(v_fst_230_);
v___x_238_ = lean_usize_dec_eq(v___x_236_, v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_246_; 
lean_inc(v_y_234_);
lean_inc(v_i_233_);
lean_inc(v_fvarId_232_);
v_isSharedCheck_246_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_246_ == 0)
{
lean_object* v_unused_247_; lean_object* v_unused_248_; lean_object* v_unused_249_; lean_object* v_unused_250_; 
v_unused_247_ = lean_ctor_get(v_c_154_, 3);
lean_dec(v_unused_247_);
v_unused_248_ = lean_ctor_get(v_c_154_, 2);
lean_dec(v_unused_248_);
v_unused_249_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_250_);
v___x_240_ = v_c_154_;
v_isShared_241_ = v_isSharedCheck_246_;
goto v_resetjp_239_;
}
else
{
lean_dec(v_c_154_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_246_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_243_; 
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 3, v_fst_230_);
v___x_243_ = v___x_240_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v_fvarId_232_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_i_233_);
lean_ctor_set(v_reuseFailAlloc_245_, 2, v_y_234_);
lean_ctor_set(v_reuseFailAlloc_245_, 3, v_fst_230_);
v___x_243_ = v_reuseFailAlloc_245_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
uint8_t v___x_244_; 
v___x_244_ = lean_unbox(v_snd_231_);
lean_dec(v_snd_231_);
v___y_162_ = v___x_244_;
v___y_163_ = v___x_243_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_251_; 
lean_dec(v_fst_230_);
v___x_251_ = lean_unbox(v_snd_231_);
lean_dec(v_snd_231_);
v___y_162_ = v___x_251_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 9:
{
lean_object* v_fst_252_; lean_object* v_snd_253_; lean_object* v_fvarId_254_; lean_object* v_i_255_; lean_object* v_offset_256_; lean_object* v_y_257_; lean_object* v_ty_258_; lean_object* v_k_259_; size_t v___x_260_; size_t v___x_261_; uint8_t v___x_262_; 
v_fst_252_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_252_);
v_snd_253_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_253_);
lean_dec(v___y_174_);
v_fvarId_254_ = lean_ctor_get(v_c_154_, 0);
v_i_255_ = lean_ctor_get(v_c_154_, 1);
v_offset_256_ = lean_ctor_get(v_c_154_, 2);
v_y_257_ = lean_ctor_get(v_c_154_, 3);
v_ty_258_ = lean_ctor_get(v_c_154_, 4);
v_k_259_ = lean_ctor_get(v_c_154_, 5);
v___x_260_ = lean_ptr_addr(v_k_259_);
v___x_261_ = lean_ptr_addr(v_fst_252_);
v___x_262_ = lean_usize_dec_eq(v___x_260_, v___x_261_);
if (v___x_262_ == 0)
{
lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_270_; 
lean_inc_ref(v_ty_258_);
lean_inc(v_y_257_);
lean_inc(v_offset_256_);
lean_inc(v_i_255_);
lean_inc(v_fvarId_254_);
v_isSharedCheck_270_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; lean_object* v_unused_272_; lean_object* v_unused_273_; lean_object* v_unused_274_; lean_object* v_unused_275_; lean_object* v_unused_276_; 
v_unused_271_ = lean_ctor_get(v_c_154_, 5);
lean_dec(v_unused_271_);
v_unused_272_ = lean_ctor_get(v_c_154_, 4);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_c_154_, 3);
lean_dec(v_unused_273_);
v_unused_274_ = lean_ctor_get(v_c_154_, 2);
lean_dec(v_unused_274_);
v_unused_275_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_275_);
v_unused_276_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_276_);
v___x_264_ = v_c_154_;
v_isShared_265_ = v_isSharedCheck_270_;
goto v_resetjp_263_;
}
else
{
lean_dec(v_c_154_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_270_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v___x_267_; 
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 5, v_fst_252_);
v___x_267_ = v___x_264_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_fvarId_254_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_i_255_);
lean_ctor_set(v_reuseFailAlloc_269_, 2, v_offset_256_);
lean_ctor_set(v_reuseFailAlloc_269_, 3, v_y_257_);
lean_ctor_set(v_reuseFailAlloc_269_, 4, v_ty_258_);
lean_ctor_set(v_reuseFailAlloc_269_, 5, v_fst_252_);
v___x_267_ = v_reuseFailAlloc_269_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
uint8_t v___x_268_; 
v___x_268_ = lean_unbox(v_snd_253_);
lean_dec(v_snd_253_);
v___y_162_ = v___x_268_;
v___y_163_ = v___x_267_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_277_; 
lean_dec(v_fst_252_);
v___x_277_ = lean_unbox(v_snd_253_);
lean_dec(v_snd_253_);
v___y_162_ = v___x_277_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 8:
{
lean_object* v_fst_278_; lean_object* v_snd_279_; lean_object* v_fvarId_280_; lean_object* v_i_281_; lean_object* v_y_282_; lean_object* v_k_283_; size_t v___x_284_; size_t v___x_285_; uint8_t v___x_286_; 
v_fst_278_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_278_);
v_snd_279_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_279_);
lean_dec(v___y_174_);
v_fvarId_280_ = lean_ctor_get(v_c_154_, 0);
v_i_281_ = lean_ctor_get(v_c_154_, 1);
v_y_282_ = lean_ctor_get(v_c_154_, 2);
v_k_283_ = lean_ctor_get(v_c_154_, 3);
v___x_284_ = lean_ptr_addr(v_k_283_);
v___x_285_ = lean_ptr_addr(v_fst_278_);
v___x_286_ = lean_usize_dec_eq(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_294_; 
lean_inc(v_y_282_);
lean_inc(v_i_281_);
lean_inc(v_fvarId_280_);
v_isSharedCheck_294_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_294_ == 0)
{
lean_object* v_unused_295_; lean_object* v_unused_296_; lean_object* v_unused_297_; lean_object* v_unused_298_; 
v_unused_295_ = lean_ctor_get(v_c_154_, 3);
lean_dec(v_unused_295_);
v_unused_296_ = lean_ctor_get(v_c_154_, 2);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_297_);
v_unused_298_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_298_);
v___x_288_ = v_c_154_;
v_isShared_289_ = v_isSharedCheck_294_;
goto v_resetjp_287_;
}
else
{
lean_dec(v_c_154_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_294_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_291_; 
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 3, v_fst_278_);
v___x_291_ = v___x_288_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_fvarId_280_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_i_281_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_y_282_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_fst_278_);
v___x_291_ = v_reuseFailAlloc_293_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
uint8_t v___x_292_; 
v___x_292_ = lean_unbox(v_snd_279_);
lean_dec(v_snd_279_);
v___y_162_ = v___x_292_;
v___y_163_ = v___x_291_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_299_; 
lean_dec(v_fst_278_);
v___x_299_ = lean_unbox(v_snd_279_);
lean_dec(v_snd_279_);
v___y_162_ = v___x_299_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 10:
{
lean_object* v_fst_300_; lean_object* v_snd_301_; lean_object* v_fvarId_302_; lean_object* v_cidx_303_; lean_object* v_k_304_; size_t v___x_305_; size_t v___x_306_; uint8_t v___x_307_; 
v_fst_300_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_300_);
v_snd_301_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_301_);
lean_dec(v___y_174_);
v_fvarId_302_ = lean_ctor_get(v_c_154_, 0);
v_cidx_303_ = lean_ctor_get(v_c_154_, 1);
v_k_304_ = lean_ctor_get(v_c_154_, 2);
v___x_305_ = lean_ptr_addr(v_k_304_);
v___x_306_ = lean_ptr_addr(v_fst_300_);
v___x_307_ = lean_usize_dec_eq(v___x_305_, v___x_306_);
if (v___x_307_ == 0)
{
lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_315_; 
lean_inc(v_cidx_303_);
lean_inc(v_fvarId_302_);
v_isSharedCheck_315_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_315_ == 0)
{
lean_object* v_unused_316_; lean_object* v_unused_317_; lean_object* v_unused_318_; 
v_unused_316_ = lean_ctor_get(v_c_154_, 2);
lean_dec(v_unused_316_);
v_unused_317_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_318_);
v___x_309_ = v_c_154_;
v_isShared_310_ = v_isSharedCheck_315_;
goto v_resetjp_308_;
}
else
{
lean_dec(v_c_154_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_315_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_312_; 
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 2, v_fst_300_);
v___x_312_ = v___x_309_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_fvarId_302_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v_cidx_303_);
lean_ctor_set(v_reuseFailAlloc_314_, 2, v_fst_300_);
v___x_312_ = v_reuseFailAlloc_314_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
uint8_t v___x_313_; 
v___x_313_ = lean_unbox(v_snd_301_);
lean_dec(v_snd_301_);
v___y_162_ = v___x_313_;
v___y_163_ = v___x_312_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_319_; 
lean_dec(v_fst_300_);
v___x_319_ = lean_unbox(v_snd_301_);
lean_dec(v_snd_301_);
v___y_162_ = v___x_319_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 11:
{
lean_object* v_fst_320_; lean_object* v_snd_321_; lean_object* v_fvarId_322_; lean_object* v_n_323_; uint8_t v_check_324_; uint8_t v_persistent_325_; lean_object* v_k_326_; size_t v___x_327_; size_t v___x_328_; uint8_t v___x_329_; 
v_fst_320_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_320_);
v_snd_321_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_321_);
lean_dec(v___y_174_);
v_fvarId_322_ = lean_ctor_get(v_c_154_, 0);
v_n_323_ = lean_ctor_get(v_c_154_, 1);
v_check_324_ = lean_ctor_get_uint8(v_c_154_, sizeof(void*)*3);
v_persistent_325_ = lean_ctor_get_uint8(v_c_154_, sizeof(void*)*3 + 1);
v_k_326_ = lean_ctor_get(v_c_154_, 2);
v___x_327_ = lean_ptr_addr(v_k_326_);
v___x_328_ = lean_ptr_addr(v_fst_320_);
v___x_329_ = lean_usize_dec_eq(v___x_327_, v___x_328_);
if (v___x_329_ == 0)
{
lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_337_; 
lean_inc(v_n_323_);
lean_inc(v_fvarId_322_);
v_isSharedCheck_337_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_337_ == 0)
{
lean_object* v_unused_338_; lean_object* v_unused_339_; lean_object* v_unused_340_; 
v_unused_338_ = lean_ctor_get(v_c_154_, 2);
lean_dec(v_unused_338_);
v_unused_339_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_339_);
v_unused_340_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_340_);
v___x_331_ = v_c_154_;
v_isShared_332_ = v_isSharedCheck_337_;
goto v_resetjp_330_;
}
else
{
lean_dec(v_c_154_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_337_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_334_; 
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 2, v_fst_320_);
v___x_334_ = v___x_331_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_fvarId_322_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_n_323_);
lean_ctor_set(v_reuseFailAlloc_336_, 2, v_fst_320_);
lean_ctor_set_uint8(v_reuseFailAlloc_336_, sizeof(void*)*3, v_check_324_);
lean_ctor_set_uint8(v_reuseFailAlloc_336_, sizeof(void*)*3 + 1, v_persistent_325_);
v___x_334_ = v_reuseFailAlloc_336_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
uint8_t v___x_335_; 
v___x_335_ = lean_unbox(v_snd_321_);
lean_dec(v_snd_321_);
v___y_162_ = v___x_335_;
v___y_163_ = v___x_334_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_341_; 
lean_dec(v_fst_320_);
v___x_341_ = lean_unbox(v_snd_321_);
lean_dec(v_snd_321_);
v___y_162_ = v___x_341_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 12:
{
lean_object* v_fst_342_; lean_object* v_snd_343_; lean_object* v_fvarId_344_; lean_object* v_n_345_; uint8_t v_check_346_; uint8_t v_persistent_347_; lean_object* v_objs_x3f_348_; lean_object* v_k_349_; size_t v___x_350_; size_t v___x_351_; uint8_t v___x_352_; 
v_fst_342_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_342_);
v_snd_343_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_343_);
lean_dec(v___y_174_);
v_fvarId_344_ = lean_ctor_get(v_c_154_, 0);
v_n_345_ = lean_ctor_get(v_c_154_, 1);
v_check_346_ = lean_ctor_get_uint8(v_c_154_, sizeof(void*)*4);
v_persistent_347_ = lean_ctor_get_uint8(v_c_154_, sizeof(void*)*4 + 1);
v_objs_x3f_348_ = lean_ctor_get(v_c_154_, 2);
v_k_349_ = lean_ctor_get(v_c_154_, 3);
v___x_350_ = lean_ptr_addr(v_k_349_);
v___x_351_ = lean_ptr_addr(v_fst_342_);
v___x_352_ = lean_usize_dec_eq(v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_360_; 
lean_inc(v_objs_x3f_348_);
lean_inc(v_n_345_);
lean_inc(v_fvarId_344_);
v_isSharedCheck_360_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_360_ == 0)
{
lean_object* v_unused_361_; lean_object* v_unused_362_; lean_object* v_unused_363_; lean_object* v_unused_364_; 
v_unused_361_ = lean_ctor_get(v_c_154_, 3);
lean_dec(v_unused_361_);
v_unused_362_ = lean_ctor_get(v_c_154_, 2);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_363_);
v_unused_364_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_364_);
v___x_354_ = v_c_154_;
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
else
{
lean_dec(v_c_154_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_357_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 3, v_fst_342_);
v___x_357_ = v___x_354_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_fvarId_344_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_n_345_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_objs_x3f_348_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v_fst_342_);
lean_ctor_set_uint8(v_reuseFailAlloc_359_, sizeof(void*)*4, v_check_346_);
lean_ctor_set_uint8(v_reuseFailAlloc_359_, sizeof(void*)*4 + 1, v_persistent_347_);
v___x_357_ = v_reuseFailAlloc_359_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
uint8_t v___x_358_; 
v___x_358_ = lean_unbox(v_snd_343_);
lean_dec(v_snd_343_);
v___y_162_ = v___x_358_;
v___y_163_ = v___x_357_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_365_; 
lean_dec(v_fst_342_);
v___x_365_ = lean_unbox(v_snd_343_);
lean_dec(v_snd_343_);
v___y_162_ = v___x_365_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 14:
{
lean_object* v_fst_366_; lean_object* v_snd_367_; lean_object* v_results_368_; lean_object* v_fn_369_; lean_object* v_args_370_; lean_object* v_k_371_; size_t v___x_372_; size_t v___x_373_; uint8_t v___x_374_; 
v_fst_366_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_366_);
v_snd_367_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_367_);
lean_dec(v___y_174_);
v_results_368_ = lean_ctor_get(v_c_154_, 0);
v_fn_369_ = lean_ctor_get(v_c_154_, 1);
v_args_370_ = lean_ctor_get(v_c_154_, 2);
v_k_371_ = lean_ctor_get(v_c_154_, 3);
v___x_372_ = lean_ptr_addr(v_k_371_);
v___x_373_ = lean_ptr_addr(v_fst_366_);
v___x_374_ = lean_usize_dec_eq(v___x_372_, v___x_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_382_; 
lean_inc_ref(v_args_370_);
lean_inc(v_fn_369_);
lean_inc_ref(v_results_368_);
v_isSharedCheck_382_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_382_ == 0)
{
lean_object* v_unused_383_; lean_object* v_unused_384_; lean_object* v_unused_385_; lean_object* v_unused_386_; 
v_unused_383_ = lean_ctor_get(v_c_154_, 3);
lean_dec(v_unused_383_);
v_unused_384_ = lean_ctor_get(v_c_154_, 2);
lean_dec(v_unused_384_);
v_unused_385_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_386_);
v___x_376_ = v_c_154_;
v_isShared_377_ = v_isSharedCheck_382_;
goto v_resetjp_375_;
}
else
{
lean_dec(v_c_154_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_382_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_379_; 
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 3, v_fst_366_);
v___x_379_ = v___x_376_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_results_368_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_fn_369_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_args_370_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v_fst_366_);
v___x_379_ = v_reuseFailAlloc_381_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
uint8_t v___x_380_; 
v___x_380_ = lean_unbox(v_snd_367_);
lean_dec(v_snd_367_);
v___y_162_ = v___x_380_;
v___y_163_ = v___x_379_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_387_; 
lean_dec(v_fst_366_);
v___x_387_ = lean_unbox(v_snd_367_);
lean_dec(v_snd_367_);
v___y_162_ = v___x_387_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
case 13:
{
lean_object* v_fst_388_; lean_object* v_snd_389_; lean_object* v_fvarId_390_; lean_object* v_k_391_; size_t v___x_392_; size_t v___x_393_; uint8_t v___x_394_; 
v_fst_388_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_fst_388_);
v_snd_389_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_389_);
lean_dec(v___y_174_);
v_fvarId_390_ = lean_ctor_get(v_c_154_, 0);
v_k_391_ = lean_ctor_get(v_c_154_, 1);
v___x_392_ = lean_ptr_addr(v_k_391_);
v___x_393_ = lean_ptr_addr(v_fst_388_);
v___x_394_ = lean_usize_dec_eq(v___x_392_, v___x_393_);
if (v___x_394_ == 0)
{
lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_402_; 
lean_inc(v_fvarId_390_);
v_isSharedCheck_402_ = !lean_is_exclusive(v_c_154_);
if (v_isSharedCheck_402_ == 0)
{
lean_object* v_unused_403_; lean_object* v_unused_404_; 
v_unused_403_ = lean_ctor_get(v_c_154_, 1);
lean_dec(v_unused_403_);
v_unused_404_ = lean_ctor_get(v_c_154_, 0);
lean_dec(v_unused_404_);
v___x_396_ = v_c_154_;
v_isShared_397_ = v_isSharedCheck_402_;
goto v_resetjp_395_;
}
else
{
lean_dec(v_c_154_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_402_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v___x_399_; 
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 1, v_fst_388_);
v___x_399_ = v___x_396_;
goto v_reusejp_398_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v_fvarId_390_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_fst_388_);
v___x_399_ = v_reuseFailAlloc_401_;
goto v_reusejp_398_;
}
v_reusejp_398_:
{
uint8_t v___x_400_; 
v___x_400_ = lean_unbox(v_snd_389_);
lean_dec(v_snd_389_);
v___y_162_ = v___x_400_;
v___y_163_ = v___x_399_;
goto v___jp_161_;
}
}
}
else
{
uint8_t v___x_405_; 
lean_dec(v_fst_388_);
v___x_405_ = lean_unbox(v_snd_389_);
lean_dec(v_snd_389_);
v___y_162_ = v___x_405_;
v___y_163_ = v_c_154_;
goto v___jp_161_;
}
}
default: 
{
lean_object* v_snd_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
lean_dec_ref(v_c_154_);
v_snd_406_ = lean_ctor_get(v___y_174_, 1);
lean_inc(v_snd_406_);
lean_dec(v___y_174_);
v___x_407_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3);
v___x_408_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0(v___x_407_);
v___x_409_ = lean_unbox(v_snd_406_);
lean_dec(v_snd_406_);
v___y_162_ = v___x_409_;
v___y_163_ = v___x_408_;
goto v___jp_161_;
}
}
}
else
{
lean_dec_ref(v_c_154_);
struct lean_results_1 _res = {v___y_174_, v___y_175_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(lean_object* v_info_568_, lean_object* v_w_569_, size_t v_sz_570_, size_t v_i_571_, lean_object* v_bs_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
uint8_t v___x_579_; 
v___x_579_ = lean_usize_dec_lt(v_i_571_, v_sz_570_);
if (v___x_579_ == 0)
{
uint8_t v_tag_580_; 
lean_dec(v_w_569_);
v_tag_580_ = 0;
struct lean_results_1 _res = {v_bs_572_, v_tag_580_};
return _res;
}
else
{
lean_object* v_v_581_; lean_object* v___x_582_; lean_object* v_bs_x27_583_; lean_object* v___y_585_; 
v_v_581_ = lean_array_uget(v_bs_572_, v_i_571_);
v___x_582_ = lean_unsigned_to_nat(0u);
v_bs_x27_583_ = lean_array_uset(v_bs_572_, v_i_571_, v___x_582_);
switch(lean_obj_tag(v_v_581_))
{
case 0:
{
lean_object* v_code_604_; 
v_code_604_ = lean_ctor_get(v_v_581_, 2);
lean_inc_ref(v_code_604_);
v___y_585_ = v_code_604_;
goto v___jp_584_;
}
case 1:
{
lean_object* v_code_605_; 
v_code_605_ = lean_ctor_get(v_v_581_, 1);
lean_inc_ref(v_code_605_);
v___y_585_ = v_code_605_;
goto v___jp_584_;
}
case 2:
{
lean_object* v_code_606_; 
v_code_606_ = lean_ctor_get(v_v_581_, 0);
lean_inc_ref(v_code_606_);
v___y_585_ = v_code_606_;
goto v___jp_584_;
}
default: LEAN_UNREACHABLE();
}
v___jp_584_:
{
lean_object* v___y_586_; uint8_t v___y_587_; 
lean_inc(v_w_569_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_568_, v_w_569_, v___y_585_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
lean_object* v_fst_588_; lean_object* v_snd_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_602_; 
v_fst_588_ = lean_ctor_get(v___y_586_, 0);
v_snd_589_ = lean_ctor_get(v___y_586_, 1);
v_isSharedCheck_602_ = !lean_is_exclusive(v___y_586_);
if (v_isSharedCheck_602_ == 0)
{
v___x_591_ = v___y_586_;
v_isShared_592_ = v_isSharedCheck_602_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_snd_589_);
lean_inc(v_fst_588_);
lean_dec(v___y_586_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_602_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_593_; lean_object* v___x_595_; 
v___x_593_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_581_, v_fst_588_);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 0, v___x_593_);
v___x_595_ = v___x_591_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v___x_593_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v_snd_589_);
v___x_595_ = v_reuseFailAlloc_601_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
size_t v___x_596_; size_t v___x_597_; lean_object* v___x_598_; 
v___x_596_ = ((size_t)1ULL);
v___x_597_ = lean_usize_add(v_i_571_, v___x_596_);
v___x_598_ = lean_array_uset(v_bs_x27_583_, v_i_571_, v___x_595_);
v_i_571_ = v___x_597_;
v_bs_572_ = v___x_598_;
goto _start;
}
}
}
else
{
uint8_t v_tag_603_; 
lean_dec_ref(v_bs_x27_583_);
lean_dec(v_v_581_);
lean_dec(v_w_569_);
v_tag_603_ = 1;
struct lean_results_1 _res = {v___y_586_, v_tag_603_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1___boxed(lean_object* v_info_607_, lean_object* v_w_608_, lean_object* v_sz_609_, lean_object* v_i_610_, lean_object* v_bs_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
size_t v_sz_boxed_618_; size_t v_i_boxed_619_; lean_object* v_res_620_; 
v_sz_boxed_618_ = lean_unbox_usize(v_sz_609_);
lean_dec(v_sz_609_);
v_i_boxed_619_ = lean_unbox_usize(v_i_610_);
lean_dec(v_i_610_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(v_info_607_, v_w_608_, v_sz_boxed_618_, v_i_boxed_619_, v_bs_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
v_res_620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_620_, 0, _res.v0);
}
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec_ref(v_info_607_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___boxed(lean_object* v_info_621_, lean_object* v_w_622_, lean_object* v_c_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_){
_start:
{
lean_object* v_res_630_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_621_, v_w_622_, v_c_623_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_);
v_res_630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_630_, 0, _res.v0);
}
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
lean_dec(v_a_626_);
lean_dec_ref(v_a_625_);
lean_dec_ref(v_a_624_);
lean_dec_ref(v_info_621_);
return v_res_630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(lean_object* v___y_631_){
_start:
{
lean_object* v___x_633_; lean_object* v_ngen_634_; lean_object* v_namePrefix_635_; lean_object* v_idx_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_666_; 
v___x_633_ = lean_st_ref_get(v___y_631_);
v_ngen_634_ = lean_ctor_get(v___x_633_, 2);
lean_inc_ref(v_ngen_634_);
lean_dec(v___x_633_);
v_namePrefix_635_ = lean_ctor_get(v_ngen_634_, 0);
v_idx_636_ = lean_ctor_get(v_ngen_634_, 1);
v_isSharedCheck_666_ = !lean_is_exclusive(v_ngen_634_);
if (v_isSharedCheck_666_ == 0)
{
v___x_638_ = v_ngen_634_;
v_isShared_639_ = v_isSharedCheck_666_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_idx_636_);
lean_inc(v_namePrefix_635_);
lean_dec(v_ngen_634_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_666_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v_r_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_644_; 
lean_inc(v_idx_636_);
lean_inc(v_namePrefix_635_);
v_r_640_ = l_Lean_Name_num___override(v_namePrefix_635_, v_idx_636_);
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_add(v_idx_636_, v___x_641_);
lean_dec(v_idx_636_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 1, v___x_642_);
v___x_644_ = v___x_638_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_namePrefix_635_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v___x_642_);
v___x_644_ = v_reuseFailAlloc_665_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_645_; lean_object* v_env_646_; lean_object* v_nextMacroScope_647_; lean_object* v_auxDeclNGen_648_; lean_object* v_traceState_649_; lean_object* v_cache_650_; lean_object* v_recordedDeps_651_; lean_object* v_messages_652_; lean_object* v_infoState_653_; lean_object* v_snapshotTasks_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_663_; 
v___x_645_ = lean_st_ref_take(v___y_631_);
v_env_646_ = lean_ctor_get(v___x_645_, 0);
v_nextMacroScope_647_ = lean_ctor_get(v___x_645_, 1);
v_auxDeclNGen_648_ = lean_ctor_get(v___x_645_, 3);
v_traceState_649_ = lean_ctor_get(v___x_645_, 4);
v_cache_650_ = lean_ctor_get(v___x_645_, 5);
v_recordedDeps_651_ = lean_ctor_get(v___x_645_, 6);
v_messages_652_ = lean_ctor_get(v___x_645_, 7);
v_infoState_653_ = lean_ctor_get(v___x_645_, 8);
v_snapshotTasks_654_ = lean_ctor_get(v___x_645_, 9);
v_isSharedCheck_663_ = !lean_is_exclusive(v___x_645_);
if (v_isSharedCheck_663_ == 0)
{
lean_object* v_unused_664_; 
v_unused_664_ = lean_ctor_get(v___x_645_, 2);
lean_dec(v_unused_664_);
v___x_656_ = v___x_645_;
v_isShared_657_ = v_isSharedCheck_663_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_snapshotTasks_654_);
lean_inc(v_infoState_653_);
lean_inc(v_messages_652_);
lean_inc(v_recordedDeps_651_);
lean_inc(v_cache_650_);
lean_inc(v_traceState_649_);
lean_inc(v_auxDeclNGen_648_);
lean_inc(v_nextMacroScope_647_);
lean_inc(v_env_646_);
lean_dec(v___x_645_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_663_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_659_; 
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 2, v___x_644_);
v___x_659_ = v___x_656_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_env_646_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_nextMacroScope_647_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v___x_644_);
lean_ctor_set(v_reuseFailAlloc_662_, 3, v_auxDeclNGen_648_);
lean_ctor_set(v_reuseFailAlloc_662_, 4, v_traceState_649_);
lean_ctor_set(v_reuseFailAlloc_662_, 5, v_cache_650_);
lean_ctor_set(v_reuseFailAlloc_662_, 6, v_recordedDeps_651_);
lean_ctor_set(v_reuseFailAlloc_662_, 7, v_messages_652_);
lean_ctor_set(v_reuseFailAlloc_662_, 8, v_infoState_653_);
lean_ctor_set(v_reuseFailAlloc_662_, 9, v_snapshotTasks_654_);
v___x_659_ = v_reuseFailAlloc_662_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_660_; uint8_t v_tag_661_; 
v___x_660_ = lean_st_ref_put(v___y_631_, v___x_659_);
v_tag_661_ = 0;
struct lean_results_1 _res = {v_r_640_, v_tag_661_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg___boxed(lean_object* v___y_667_, lean_object* v___y_668_){
_start:
{
lean_object* v_res_669_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_667_);
v_res_669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_669_, 0, _res.v0);
}
lean_dec(v___y_667_);
return v_res_669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
lean_object* v___y_676_; uint8_t v___y_677_; uint8_t v_tag_678_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_674_);
v___y_676_ = _res.v0;
v___y_677_ = _res.v1;
}
v_tag_678_ = 0;
struct lean_results_1 _res = {v___y_676_, v_tag_678_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0___boxed(lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_){
_start:
{
lean_object* v_res_685_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec_ref(v___y_679_);
return v_res_685_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4(void){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_692_ = lean_box(0);
v___x_693_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__3));
v___x_694_ = l_Lean_Expr_const___override(v___x_693_, v___x_692_);
return v___x_694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(lean_object* v_x_695_, lean_object* v_info_696_, lean_object* v_c_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_){
_start:
{
lean_object* v___y_704_; uint8_t v___y_705_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v___y_706_; uint8_t v___y_707_; 
lean_inc(v___y_704_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_696_, v___y_704_, v_c_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_);
v___y_706_ = _res.v0;
v___y_707_ = _res.v1;
}
if (v___y_707_ == 0)
{
lean_object* v_snd_708_; uint8_t v___x_709_; 
v_snd_708_ = lean_ctor_get(v___y_706_, 1);
v___x_709_ = lean_unbox(v_snd_708_);
if (v___x_709_ == 0)
{
lean_object* v_fst_710_; uint8_t v_tag_711_; 
lean_dec(v___y_704_);
lean_dec(v_x_695_);
v_fst_710_ = lean_ctor_get(v___y_706_, 0);
lean_inc(v_fst_710_);
lean_dec(v___y_706_);
v_tag_711_ = 0;
struct lean_results_1 _res = {v_fst_710_, v_tag_711_};
return _res;
}
else
{
lean_object* v_fst_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_741_; 
v_fst_712_ = lean_ctor_get(v___y_706_, 0);
v_isSharedCheck_741_ = !lean_is_exclusive(v___y_706_);
if (v_isSharedCheck_741_ == 0)
{
lean_object* v_unused_742_; 
v_unused_742_ = lean_ctor_get(v___y_706_, 1);
lean_dec(v_unused_742_);
v___x_714_ = v___y_706_;
v_isShared_715_ = v_isSharedCheck_741_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_fst_712_);
lean_dec(v___y_706_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_741_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___x_716_; lean_object* v___y_717_; uint8_t v___y_718_; 
v___x_716_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_716_, v_a_700_);
v___y_717_ = _res.v0;
v___y_718_ = _res.v1;
}
if (v___y_718_ == 0)
{
lean_object* v_size_719_; uint8_t v___x_720_; lean_object* v___x_721_; lean_object* v___x_723_; 
v_size_719_ = lean_ctor_get(v_info_696_, 2);
v___x_720_ = 1;
v___x_721_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4);
lean_inc(v_size_719_);
if (v_isShared_715_ == 0)
{
lean_ctor_set_tag(v___x_714_, 11);
lean_ctor_set(v___x_714_, 1, v_x_695_);
lean_ctor_set(v___x_714_, 0, v_size_719_);
v___x_723_ = v___x_714_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_size_719_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_x_695_);
v___x_723_ = v_reuseFailAlloc_739_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v_lctx_726_; lean_object* v_nextIdx_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_738_; 
v___x_724_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_724_, 0, v___y_704_);
lean_ctor_set(v___x_724_, 1, v___y_717_);
lean_ctor_set(v___x_724_, 2, v___x_721_);
lean_ctor_set(v___x_724_, 3, v___x_723_);
v___x_725_ = lean_st_ref_take(v_a_700_);
v_lctx_726_ = lean_ctor_get(v___x_725_, 0);
v_nextIdx_727_ = lean_ctor_get(v___x_725_, 1);
v_isSharedCheck_738_ = !lean_is_exclusive(v___x_725_);
if (v_isSharedCheck_738_ == 0)
{
v___x_729_ = v___x_725_;
v_isShared_730_ = v_isSharedCheck_738_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_nextIdx_727_);
lean_inc(v_lctx_726_);
lean_dec(v___x_725_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_738_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_731_; lean_object* v___x_733_; 
lean_inc_ref(v___x_724_);
v___x_731_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_720_, v_lctx_726_, v___x_724_);
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 0, v___x_731_);
v___x_733_ = v___x_729_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_731_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_nextIdx_727_);
v___x_733_ = v_reuseFailAlloc_737_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_object* v___x_734_; lean_object* v___x_735_; uint8_t v_tag_736_; 
v___x_734_ = lean_st_ref_put(v_a_700_, v___x_733_);
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v___x_724_);
lean_ctor_set(v___x_735_, 1, v_fst_712_);
v_tag_736_ = 0;
struct lean_results_1 _res = {v___x_735_, v_tag_736_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_740_; 
lean_del_object(v___x_714_);
lean_dec(v_fst_712_);
lean_dec(v___y_704_);
lean_dec(v_x_695_);
v_tag_740_ = 1;
struct lean_results_1 _res = {v___y_717_, v_tag_740_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_743_; 
lean_dec(v___y_704_);
lean_dec(v_x_695_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_706_, v_tag_743_};
return _res;
}
}
else
{
uint8_t v_tag_744_; 
lean_dec_ref(v_c_697_);
lean_dec(v_x_695_);
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_744_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___boxed(lean_object* v_x_745_, lean_object* v_info_746_, lean_object* v_c_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_745_, v_info_746_, v_c_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec_ref(v_a_748_);
lean_dec_ref(v_info_746_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_759_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___boxed(lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
lean_object* v_res_769_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(v___y_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v_res_769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_769_, 0, _res.v0);
}
lean_dec(v___y_767_);
lean_dec_ref(v___y_766_);
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
lean_dec_ref(v___y_763_);
return v_res_769_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(lean_object* v_x_770_, lean_object* v_as_771_, size_t v_i_772_, size_t v_stop_773_){
_start:
{
uint8_t v___x_774_; 
v___x_774_ = lean_usize_dec_eq(v_i_772_, v_stop_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; uint8_t v___x_776_; lean_object* v___x_777_; uint8_t v___x_778_; 
v___x_775_ = lean_array_uget_borrowed(v_as_771_, v_i_772_);
v___x_776_ = 1;
lean_inc(v_x_770_);
v___x_777_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_770_);
v___x_778_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn(v___x_776_, v___x_775_, v___x_777_);
lean_dec(v___x_777_);
if (v___x_778_ == 0)
{
size_t v___x_779_; size_t v___x_780_; 
v___x_779_ = ((size_t)1ULL);
v___x_780_ = lean_usize_add(v_i_772_, v___x_779_);
v_i_772_ = v___x_780_;
goto _start;
}
else
{
lean_dec(v_x_770_);
return v___x_778_;
}
}
else
{
uint8_t v___x_782_; 
lean_dec(v_x_770_);
v___x_782_ = 0;
return v___x_782_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0___boxed(lean_object* v_x_783_, lean_object* v_as_784_, lean_object* v_i_785_, lean_object* v_stop_786_){
_start:
{
size_t v_i_boxed_787_; size_t v_stop_boxed_788_; uint8_t v_res_789_; lean_object* v_r_790_; 
v_i_boxed_787_ = lean_unbox_usize(v_i_785_);
lean_dec(v_i_785_);
v_stop_boxed_788_ = lean_unbox_usize(v_stop_786_);
lean_dec(v_stop_786_);
v_res_789_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_783_, v_as_784_, v_i_boxed_787_, v_stop_boxed_788_);
lean_dec_ref(v_as_784_);
v_r_790_ = lean_box(v_res_789_);
return v_r_790_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(lean_object* v_instr_791_, lean_object* v_x_792_){
_start:
{
if (lean_ptr_tag(v_instr_791_) == 0)
{
lean_object* v_decl_793_; lean_object* v_value_794_; 
v_decl_793_ = lean_ctor_get(v_instr_791_, 0);
v_value_794_ = lean_ctor_get(v_decl_793_, 3);
switch(lean_obj_tag(v_value_794_))
{
case 5:
{
lean_object* v_args_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v___x_798_; 
v_args_795_ = lean_ctor_get(v_value_794_, 1);
v___x_796_ = lean_unsigned_to_nat(0u);
v___x_797_ = lean_array_get_size(v_args_795_);
v___x_798_ = lean_nat_dec_lt(v___x_796_, v___x_797_);
if (v___x_798_ == 0)
{
lean_dec(v_x_792_);
return v___x_798_;
}
else
{
if (v___x_798_ == 0)
{
lean_dec(v_x_792_);
return v___x_798_;
}
else
{
size_t v___x_799_; size_t v___x_800_; uint8_t v___x_801_; 
v___x_799_ = ((size_t)0ULL);
v___x_800_ = lean_usize_of_nat(v___x_797_);
v___x_801_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_792_, v_args_795_, v___x_799_, v___x_800_);
return v___x_801_;
}
}
}
case 12:
{
lean_object* v_args_802_; lean_object* v___x_803_; lean_object* v___x_804_; uint8_t v___x_805_; 
v_args_802_ = lean_ctor_get(v_value_794_, 2);
v___x_803_ = lean_unsigned_to_nat(0u);
v___x_804_ = lean_array_get_size(v_args_802_);
v___x_805_ = lean_nat_dec_lt(v___x_803_, v___x_804_);
if (v___x_805_ == 0)
{
lean_dec(v_x_792_);
return v___x_805_;
}
else
{
if (v___x_805_ == 0)
{
lean_dec(v_x_792_);
return v___x_805_;
}
else
{
size_t v___x_806_; size_t v___x_807_; uint8_t v___x_808_; 
v___x_806_ = ((size_t)0ULL);
v___x_807_ = lean_usize_of_nat(v___x_804_);
v___x_808_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_792_, v_args_802_, v___x_806_, v___x_807_);
return v___x_808_;
}
}
}
default: 
{
uint8_t v___x_809_; 
lean_dec(v_x_792_);
v___x_809_ = 0;
return v___x_809_;
}
}
}
else
{
uint8_t v___x_810_; 
lean_dec(v_x_792_);
v___x_810_ = 0;
return v___x_810_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing___boxed(lean_object* v_instr_811_, lean_object* v_x_812_){
_start:
{
uint8_t v_res_813_; lean_object* v_r_814_; 
v_res_813_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_811_, v_x_812_);
lean_dec_ref(v_instr_811_);
v_r_814_ = lean_box(v_res_813_);
return v_r_814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl(uint8_t v_x_815_){
_start:
{
lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_816_ = lean_box(v_x_815_);
v___x_817_ = lean_obj_tag_nat(v___x_816_);
lean_dec(v___x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl___boxed(lean_object* v_x_818_){
_start:
{
uint8_t v_x_4__boxed_819_; lean_object* v_res_820_; 
v_x_4__boxed_819_ = lean_unbox(v_x_818_);
v_res_820_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl(v_x_4__boxed_819_);
return v_res_820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg(lean_object* v_k_821_){
_start:
{
lean_inc(v_k_821_);
return v_k_821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg___boxed(lean_object* v_k_822_){
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg(v_k_822_);
lean_dec(v_k_822_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim(lean_object* v_motive_824_, lean_object* v_ctorIdx_825_, uint8_t v_t_826_, lean_object* v_h_827_, lean_object* v_k_828_){
_start:
{
lean_inc(v_k_828_);
return v_k_828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___boxed(lean_object* v_motive_829_, lean_object* v_ctorIdx_830_, lean_object* v_t_831_, lean_object* v_h_832_, lean_object* v_k_833_){
_start:
{
uint8_t v_t_boxed_834_; lean_object* v_res_835_; 
v_t_boxed_834_ = lean_unbox(v_t_831_);
v_res_835_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim(v_motive_829_, v_ctorIdx_830_, v_t_boxed_834_, v_h_832_, v_k_833_);
lean_dec(v_k_833_);
lean_dec(v_ctorIdx_830_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg(lean_object* v_ownedArg_836_){
_start:
{
lean_inc(v_ownedArg_836_);
return v_ownedArg_836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg___boxed(lean_object* v_ownedArg_837_){
_start:
{
lean_object* v_res_838_; 
v_res_838_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg(v_ownedArg_837_);
lean_dec(v_ownedArg_837_);
return v_res_838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim(lean_object* v_motive_839_, uint8_t v_t_840_, lean_object* v_h_841_, lean_object* v_ownedArg_842_){
_start:
{
lean_inc(v_ownedArg_842_);
return v_ownedArg_842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___boxed(lean_object* v_motive_843_, lean_object* v_t_844_, lean_object* v_h_845_, lean_object* v_ownedArg_846_){
_start:
{
uint8_t v_t_boxed_847_; lean_object* v_res_848_; 
v_t_boxed_847_ = lean_unbox(v_t_844_);
v_res_848_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim(v_motive_843_, v_t_boxed_847_, v_h_845_, v_ownedArg_846_);
lean_dec(v_ownedArg_846_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg(lean_object* v_other_849_){
_start:
{
lean_inc(v_other_849_);
return v_other_849_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg___boxed(lean_object* v_other_850_){
_start:
{
lean_object* v_res_851_; 
v_res_851_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg(v_other_850_);
lean_dec(v_other_850_);
return v_res_851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim(lean_object* v_motive_852_, uint8_t v_t_853_, lean_object* v_h_854_, lean_object* v_other_855_){
_start:
{
lean_inc(v_other_855_);
return v_other_855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___boxed(lean_object* v_motive_856_, lean_object* v_t_857_, lean_object* v_h_858_, lean_object* v_other_859_){
_start:
{
uint8_t v_t_boxed_860_; lean_object* v_res_861_; 
v_t_boxed_860_ = lean_unbox(v_t_857_);
v_res_861_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim(v_motive_856_, v_t_boxed_860_, v_h_858_, v_other_859_);
lean_dec(v_other_859_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg(lean_object* v_none_862_){
_start:
{
lean_inc(v_none_862_);
return v_none_862_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg___boxed(lean_object* v_none_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg(v_none_863_);
lean_dec(v_none_863_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim(lean_object* v_motive_865_, uint8_t v_t_866_, lean_object* v_h_867_, lean_object* v_none_868_){
_start:
{
lean_inc(v_none_868_);
return v_none_868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___boxed(lean_object* v_motive_869_, lean_object* v_t_870_, lean_object* v_h_871_, lean_object* v_none_872_){
_start:
{
uint8_t v_t_boxed_873_; lean_object* v_res_874_; 
v_t_boxed_873_ = lean_unbox(v_t_870_);
v_res_874_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim(v_motive_869_, v_t_boxed_873_, v_h_871_, v_none_872_);
lean_dec(v_none_872_);
return v_res_874_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(lean_object* v_x_875_, lean_object* v_as_876_, size_t v_sz_877_, size_t v_i_878_, lean_object* v_b_879_){
_start:
{
lean_object* v_a_882_; uint8_t v___x_887_; 
v___x_887_ = lean_usize_dec_lt(v_i_878_, v_sz_877_);
if (v___x_887_ == 0)
{
uint8_t v_tag_888_; 
v_tag_888_ = 0;
struct lean_results_1 _res = {v_b_879_, v_tag_888_};
return _res;
}
else
{
lean_object* v_snd_889_; lean_object* v_fst_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_934_; 
v_snd_889_ = lean_ctor_get(v_b_879_, 1);
v_fst_890_ = lean_ctor_get(v_b_879_, 0);
v_isSharedCheck_934_ = !lean_is_exclusive(v_b_879_);
if (v_isSharedCheck_934_ == 0)
{
v___x_892_ = v_b_879_;
v_isShared_893_ = v_isSharedCheck_934_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_snd_889_);
lean_inc(v_fst_890_);
lean_dec(v_b_879_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_934_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v_array_894_; lean_object* v_start_895_; lean_object* v_stop_896_; uint8_t v___x_897_; 
v_array_894_ = lean_ctor_get(v_snd_889_, 0);
v_start_895_ = lean_ctor_get(v_snd_889_, 1);
v_stop_896_ = lean_ctor_get(v_snd_889_, 2);
v___x_897_ = lean_nat_dec_lt(v_start_895_, v_stop_896_);
if (v___x_897_ == 0)
{
lean_object* v___x_899_; 
if (v_isShared_893_ == 0)
{
v___x_899_ = v___x_892_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_fst_890_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_snd_889_);
v___x_899_ = v_reuseFailAlloc_901_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
uint8_t v_tag_900_; 
v_tag_900_ = 0;
struct lean_results_1 _res = {v___x_899_, v_tag_900_};
return _res;
}
}
else
{
lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_930_; 
lean_inc(v_stop_896_);
lean_inc(v_start_895_);
lean_inc_ref(v_array_894_);
v_isSharedCheck_930_ = !lean_is_exclusive(v_snd_889_);
if (v_isSharedCheck_930_ == 0)
{
lean_object* v_unused_931_; lean_object* v_unused_932_; lean_object* v_unused_933_; 
v_unused_931_ = lean_ctor_get(v_snd_889_, 2);
lean_dec(v_unused_931_);
v_unused_932_ = lean_ctor_get(v_snd_889_, 1);
lean_dec(v_unused_932_);
v_unused_933_ = lean_ctor_get(v_snd_889_, 0);
lean_dec(v_unused_933_);
v___x_903_ = v_snd_889_;
v_isShared_904_ = v_isSharedCheck_930_;
goto v_resetjp_902_;
}
else
{
lean_dec(v_snd_889_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_930_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v_a_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_910_; 
v_a_905_ = lean_array_uget_borrowed(v_as_876_, v_i_878_);
v___x_906_ = lean_array_fget(v_array_894_, v_start_895_);
v___x_907_ = lean_unsigned_to_nat(1u);
v___x_908_ = lean_nat_add(v_start_895_, v___x_907_);
lean_dec(v_start_895_);
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 1, v___x_908_);
v___x_910_ = v___x_903_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_array_894_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v___x_908_);
lean_ctor_set(v_reuseFailAlloc_929_, 2, v_stop_896_);
v___x_910_ = v_reuseFailAlloc_929_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
uint8_t v___y_912_; 
if (lean_obj_tag(v_a_905_) == 1)
{
lean_object* v_fvarId_917_; uint8_t v___x_918_; 
v_fvarId_917_ = lean_ctor_get(v_a_905_, 0);
v___x_918_ = l_Lean_instBEqFVarId_beq(v_fvarId_917_, v_x_875_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; 
lean_dec(v___x_906_);
lean_del_object(v___x_892_);
v___x_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_919_, 0, v_fst_890_);
lean_ctor_set(v___x_919_, 1, v___x_910_);
v_a_882_ = v___x_919_;
goto v___jp_881_;
}
else
{
uint8_t v___x_920_; 
v___x_920_ = lean_unbox(v_fst_890_);
switch(v___x_920_)
{
case 0:
{
uint8_t v_borrow_921_; 
v_borrow_921_ = lean_ctor_get_uint8(v___x_906_, sizeof(void*)*3);
lean_dec(v___x_906_);
if (v_borrow_921_ == 0)
{
uint8_t v___x_922_; 
v___x_922_ = lean_unbox(v_fst_890_);
lean_dec(v_fst_890_);
v___y_912_ = v___x_922_;
goto v___jp_911_;
}
else
{
uint8_t v___x_923_; 
lean_dec(v_fst_890_);
v___x_923_ = 1;
v___y_912_ = v___x_923_;
goto v___jp_911_;
}
}
case 1:
{
uint8_t v___x_924_; 
lean_dec(v___x_906_);
v___x_924_ = lean_unbox(v_fst_890_);
lean_dec(v_fst_890_);
v___y_912_ = v___x_924_;
goto v___jp_911_;
}
case 2:
{
uint8_t v_borrow_925_; 
lean_dec(v_fst_890_);
v_borrow_925_ = lean_ctor_get_uint8(v___x_906_, sizeof(void*)*3);
lean_dec(v___x_906_);
if (v_borrow_925_ == 0)
{
uint8_t v___x_926_; 
v___x_926_ = 0;
v___y_912_ = v___x_926_;
goto v___jp_911_;
}
else
{
uint8_t v___x_927_; 
v___x_927_ = 1;
v___y_912_ = v___x_927_;
goto v___jp_911_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_928_; 
lean_dec(v___x_906_);
lean_del_object(v___x_892_);
v___x_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_928_, 0, v_fst_890_);
lean_ctor_set(v___x_928_, 1, v___x_910_);
v_a_882_ = v___x_928_;
goto v___jp_881_;
}
v___jp_911_:
{
lean_object* v___x_913_; lean_object* v___x_915_; 
v___x_913_ = lean_box(v___y_912_);
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 1, v___x_910_);
lean_ctor_set(v___x_892_, 0, v___x_913_);
v___x_915_ = v___x_892_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_913_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v___x_910_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
v_a_882_ = v___x_915_;
goto v___jp_881_;
}
}
}
}
}
}
}
v___jp_881_:
{
size_t v___x_883_; size_t v___x_884_; 
v___x_883_ = ((size_t)1ULL);
v___x_884_ = lean_usize_add(v_i_878_, v___x_883_);
v_i_878_ = v___x_884_;
v_b_879_ = v_a_882_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg___boxed(lean_object* v_x_935_, lean_object* v_as_936_, lean_object* v_sz_937_, lean_object* v_i_938_, lean_object* v_b_939_, lean_object* v___y_940_){
_start:
{
size_t v_sz_boxed_941_; size_t v_i_boxed_942_; lean_object* v_res_943_; 
v_sz_boxed_941_ = lean_unbox_usize(v_sz_937_);
lean_dec(v_sz_937_);
v_i_boxed_942_ = lean_unbox_usize(v_i_938_);
lean_dec(v_i_938_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_935_, v_as_936_, v_sz_boxed_941_, v_i_boxed_942_, v_b_939_);
v_res_943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_943_, 0, _res.v0);
}
lean_dec_ref(v_as_936_);
lean_dec(v_x_935_);
return v_res_943_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(lean_object* v_instr_944_, lean_object* v_x_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
switch(lean_ptr_tag(v_instr_944_))
{
case 0:
{
lean_object* v_decl_962_; lean_object* v_value_963_; 
v_decl_962_ = lean_ctor_get(v_instr_944_, 0);
v_value_963_ = lean_ctor_get(v_decl_962_, 3);
lean_inc(v_value_963_);
switch(lean_obj_tag(v_value_963_))
{
case 9:
{
lean_object* v_fn_964_; lean_object* v_args_965_; lean_object* v___y_966_; uint8_t v___y_967_; 
lean_dec_ref_known(v_instr_944_, 1);
v_fn_964_ = lean_ctor_get(v_value_963_, 0);
lean_inc(v_fn_964_);
v_args_965_ = lean_ctor_get(v_value_963_, 1);
lean_inc_ref(v_args_965_);
lean_dec_ref_known(v_value_963_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_964_, v_a_950_);
v___y_966_ = _res.v0;
v___y_967_ = _res.v1;
}
if (v___y_967_ == 0)
{
if (lean_obj_tag(v___y_966_) == 1)
{
lean_object* v_val_972_; lean_object* v_params_973_; uint8_t v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; size_t v_sz_980_; size_t v___x_981_; lean_object* v___y_982_; uint8_t v___y_983_; 
v_val_972_ = lean_ctor_get(v___y_966_, 0);
lean_inc(v_val_972_);
lean_dec_ref_known(v___y_966_, 1);
v_params_973_ = lean_ctor_get(v_val_972_, 3);
lean_inc_ref(v_params_973_);
lean_dec(v_val_972_);
v___x_974_ = 2;
v___x_975_ = lean_unsigned_to_nat(0u);
v___x_976_ = lean_array_get_size(v_params_973_);
v___x_977_ = l_Array_toSubarray___redArg(v_params_973_, v___x_975_, v___x_976_);
v___x_978_ = lean_box(v___x_974_);
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v___x_978_);
lean_ctor_set(v___x_979_, 1, v___x_977_);
v_sz_980_ = lean_array_size(v_args_965_);
v___x_981_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_945_, v_args_965_, v_sz_980_, v___x_981_, v___x_979_);
v___y_982_ = _res.v0;
v___y_983_ = _res.v1;
}
lean_dec_ref(v_args_965_);
lean_dec(v_x_945_);
if (v___y_983_ == 0)
{
lean_object* v_fst_984_; uint8_t v_tag_985_; 
v_fst_984_ = lean_ctor_get(v___y_982_, 0);
lean_inc(v_fst_984_);
lean_dec(v___y_982_);
v_tag_985_ = 0;
struct lean_results_1 _res = {v_fst_984_, v_tag_985_};
return _res;
}
else
{
uint8_t v_tag_986_; 
v_tag_986_ = 1;
struct lean_results_1 _res = {v___y_982_, v_tag_986_};
return _res;
}
}
else
{
lean_object* v___x_987_; lean_object* v___x_988_; uint8_t v___x_989_; 
lean_dec(v___y_966_);
v___x_987_ = lean_unsigned_to_nat(0u);
v___x_988_ = lean_array_get_size(v_args_965_);
v___x_989_ = lean_nat_dec_lt(v___x_987_, v___x_988_);
if (v___x_989_ == 0)
{
lean_dec_ref(v_args_965_);
lean_dec(v_x_945_);
goto v___jp_968_;
}
else
{
if (v___x_989_ == 0)
{
lean_dec_ref(v_args_965_);
lean_dec(v_x_945_);
goto v___jp_968_;
}
else
{
size_t v___x_990_; size_t v___x_991_; uint8_t v___x_992_; 
v___x_990_ = ((size_t)0ULL);
v___x_991_ = lean_usize_of_nat(v___x_988_);
v___x_992_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_945_, v_args_965_, v___x_990_, v___x_991_);
lean_dec_ref(v_args_965_);
if (v___x_992_ == 0)
{
goto v___jp_968_;
}
else
{
uint8_t v___x_993_; uint8_t v_tag_994_; lean_object* v___x_995_; 
v___x_993_ = 0;
v_tag_994_ = 0;
v___x_995_ = lean_box(v___x_993_);
struct lean_results_1 _res = {v___x_995_, v_tag_994_};
return _res;
}
}
}
}
v___jp_968_:
{
uint8_t v___x_969_; uint8_t v_tag_970_; lean_object* v___x_971_; 
v___x_969_ = 2;
v_tag_970_ = 0;
v___x_971_ = lean_box(v___x_969_);
struct lean_results_1 _res = {v___x_971_, v_tag_970_};
return _res;
}
}
else
{
uint8_t v_tag_996_; 
lean_dec_ref(v_args_965_);
lean_dec(v_x_945_);
v_tag_996_ = 1;
struct lean_results_1 _res = {v___y_966_, v_tag_996_};
return _res;
}
}
case 10:
{
lean_object* v_fn_997_; lean_object* v_args_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1014_; 
lean_dec_ref_known(v_instr_944_, 1);
v_fn_997_ = lean_ctor_get(v_value_963_, 0);
v_args_998_ = lean_ctor_get(v_value_963_, 1);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_value_963_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_1000_ = v_value_963_;
v_isShared_1001_ = v_isSharedCheck_1014_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_args_998_);
lean_inc(v_fn_997_);
lean_dec(v_value_963_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1014_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
uint8_t v___x_1002_; lean_object* v___x_1004_; 
v___x_1002_ = 1;
if (v_isShared_1001_ == 0)
{
v___x_1004_ = v___x_1000_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v_fn_997_);
lean_ctor_set(v_reuseFailAlloc_1013_, 1, v_args_998_);
v___x_1004_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
lean_object* v___x_1005_; uint8_t v___x_1006_; 
v___x_1005_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_945_);
v___x_1006_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v___x_1002_, v___x_1004_, v___x_1005_);
lean_dec(v___x_1005_);
lean_dec_ref(v___x_1004_);
if (v___x_1006_ == 0)
{
uint8_t v___x_1007_; uint8_t v_tag_1008_; lean_object* v___x_1009_; 
v___x_1007_ = 2;
v_tag_1008_ = 0;
v___x_1009_ = lean_box(v___x_1007_);
struct lean_results_1 _res = {v___x_1009_, v_tag_1008_};
return _res;
}
else
{
uint8_t v___x_1010_; uint8_t v_tag_1011_; lean_object* v___x_1012_; 
v___x_1010_ = 0;
v_tag_1011_ = 0;
v___x_1012_ = lean_box(v___x_1010_);
struct lean_results_1 _res = {v___x_1012_, v_tag_1011_};
return _res;
}
}
}
}
case 4:
{
lean_object* v_fvarId_1015_; lean_object* v_args_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1032_; 
lean_dec_ref_known(v_instr_944_, 1);
v_fvarId_1015_ = lean_ctor_get(v_value_963_, 0);
v_args_1016_ = lean_ctor_get(v_value_963_, 1);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_value_963_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1018_ = v_value_963_;
v_isShared_1019_ = v_isSharedCheck_1032_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_args_1016_);
lean_inc(v_fvarId_1015_);
lean_dec(v_value_963_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1032_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
uint8_t v___x_1020_; lean_object* v___x_1022_; 
v___x_1020_ = 1;
if (v_isShared_1019_ == 0)
{
v___x_1022_ = v___x_1018_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_fvarId_1015_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v_args_1016_);
v___x_1022_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_object* v___x_1023_; uint8_t v___x_1024_; 
v___x_1023_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_945_);
v___x_1024_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v___x_1020_, v___x_1022_, v___x_1023_);
lean_dec(v___x_1023_);
lean_dec_ref(v___x_1022_);
if (v___x_1024_ == 0)
{
uint8_t v___x_1025_; uint8_t v_tag_1026_; lean_object* v___x_1027_; 
v___x_1025_ = 2;
v_tag_1026_ = 0;
v___x_1027_ = lean_box(v___x_1025_);
struct lean_results_1 _res = {v___x_1027_, v_tag_1026_};
return _res;
}
else
{
uint8_t v___x_1028_; uint8_t v_tag_1029_; lean_object* v___x_1030_; 
v___x_1028_ = 0;
v_tag_1029_ = 0;
v___x_1030_ = lean_box(v___x_1028_);
struct lean_results_1 _res = {v___x_1030_, v_tag_1029_};
return _res;
}
}
}
}
default: 
{
lean_dec(v_value_963_);
goto v___jp_952_;
}
}
}
case 10:
{
lean_object* v_fn_1033_; lean_object* v_args_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v_fn_1033_ = lean_ctor_get(v_instr_944_, 1);
lean_inc(v_fn_1033_);
v_args_1034_ = lean_ctor_get(v_instr_944_, 2);
lean_inc_ref(v_args_1034_);
lean_dec_ref_known(v_instr_944_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1033_, v_a_950_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
if (lean_obj_tag(v___y_1035_) == 1)
{
lean_object* v_val_1041_; lean_object* v_params_1042_; uint8_t v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; size_t v_sz_1049_; size_t v___x_1050_; lean_object* v___y_1051_; uint8_t v___y_1052_; 
v_val_1041_ = lean_ctor_get(v___y_1035_, 0);
lean_inc(v_val_1041_);
lean_dec_ref_known(v___y_1035_, 1);
v_params_1042_ = lean_ctor_get(v_val_1041_, 3);
lean_inc_ref(v_params_1042_);
lean_dec(v_val_1041_);
v___x_1043_ = 2;
v___x_1044_ = lean_unsigned_to_nat(0u);
v___x_1045_ = lean_array_get_size(v_params_1042_);
v___x_1046_ = l_Array_toSubarray___redArg(v_params_1042_, v___x_1044_, v___x_1045_);
v___x_1047_ = lean_box(v___x_1043_);
v___x_1048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
lean_ctor_set(v___x_1048_, 1, v___x_1046_);
v_sz_1049_ = lean_array_size(v_args_1034_);
v___x_1050_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_945_, v_args_1034_, v_sz_1049_, v___x_1050_, v___x_1048_);
v___y_1051_ = _res.v0;
v___y_1052_ = _res.v1;
}
lean_dec_ref(v_args_1034_);
lean_dec(v_x_945_);
if (v___y_1052_ == 0)
{
lean_object* v_fst_1053_; uint8_t v_tag_1054_; 
v_fst_1053_ = lean_ctor_get(v___y_1051_, 0);
lean_inc(v_fst_1053_);
lean_dec(v___y_1051_);
v_tag_1054_ = 0;
struct lean_results_1 _res = {v_fst_1053_, v_tag_1054_};
return _res;
}
else
{
uint8_t v_tag_1055_; 
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1051_, v_tag_1055_};
return _res;
}
}
else
{
lean_object* v___x_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
lean_dec(v___y_1035_);
v___x_1056_ = lean_unsigned_to_nat(0u);
v___x_1057_ = lean_array_get_size(v_args_1034_);
v___x_1058_ = lean_nat_dec_lt(v___x_1056_, v___x_1057_);
if (v___x_1058_ == 0)
{
lean_dec_ref(v_args_1034_);
lean_dec(v_x_945_);
goto v___jp_1037_;
}
else
{
if (v___x_1058_ == 0)
{
lean_dec_ref(v_args_1034_);
lean_dec(v_x_945_);
goto v___jp_1037_;
}
else
{
size_t v___x_1059_; size_t v___x_1060_; uint8_t v___x_1061_; 
v___x_1059_ = ((size_t)0ULL);
v___x_1060_ = lean_usize_of_nat(v___x_1057_);
v___x_1061_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_945_, v_args_1034_, v___x_1059_, v___x_1060_);
lean_dec_ref(v_args_1034_);
if (v___x_1061_ == 0)
{
goto v___jp_1037_;
}
else
{
uint8_t v___x_1062_; uint8_t v_tag_1063_; lean_object* v___x_1064_; 
v___x_1062_ = 0;
v_tag_1063_ = 0;
v___x_1064_ = lean_box(v___x_1062_);
struct lean_results_1 _res = {v___x_1064_, v_tag_1063_};
return _res;
}
}
}
}
v___jp_1037_:
{
uint8_t v___x_1038_; uint8_t v_tag_1039_; lean_object* v___x_1040_; 
v___x_1038_ = 2;
v_tag_1039_ = 0;
v___x_1040_ = lean_box(v___x_1038_);
struct lean_results_1 _res = {v___x_1040_, v_tag_1039_};
return _res;
}
}
else
{
uint8_t v_tag_1065_; 
lean_dec_ref(v_args_1034_);
lean_dec(v_x_945_);
v_tag_1065_ = 1;
struct lean_results_1 _res = {v___y_1035_, v_tag_1065_};
return _res;
}
}
default: 
{
goto v___jp_952_;
}
}
v___jp_952_:
{
uint8_t v___x_953_; lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_953_ = 1;
v___x_954_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_945_);
v___x_955_ = l_Lean_Compiler_LCNF_CodeDecl_dependsOn(v___x_953_, v_instr_944_, v___x_954_);
lean_dec(v___x_954_);
lean_dec_ref(v_instr_944_);
if (v___x_955_ == 0)
{
uint8_t v___x_956_; uint8_t v_tag_957_; lean_object* v___x_958_; 
v___x_956_ = 2;
v_tag_957_ = 0;
v___x_958_ = lean_box(v___x_956_);
struct lean_results_1 _res = {v___x_958_, v_tag_957_};
return _res;
}
else
{
uint8_t v___x_959_; uint8_t v_tag_960_; lean_object* v___x_961_; 
v___x_959_ = 1;
v_tag_960_ = 0;
v___x_961_ = lean_box(v___x_959_);
struct lean_results_1 _res = {v___x_961_, v_tag_960_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse___boxed(lean_object* v_instr_1066_, lean_object* v_x_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v_res_1074_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1066_, v_x_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v_a_1072_);
lean_dec_ref(v_a_1071_);
lean_dec(v_a_1070_);
lean_dec_ref(v_a_1069_);
lean_dec_ref(v_a_1068_);
return v_res_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(lean_object* v_x_1075_, lean_object* v_as_1076_, size_t v_sz_1077_, size_t v_i_1078_, lean_object* v_b_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1075_, v_as_1076_, v_sz_1077_, v_i_1078_, v_b_1079_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___boxed(lean_object* v_x_1088_, lean_object* v_as_1089_, lean_object* v_sz_1090_, lean_object* v_i_1091_, lean_object* v_b_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
size_t v_sz_boxed_1099_; size_t v_i_boxed_1100_; lean_object* v_res_1101_; 
v_sz_boxed_1099_ = lean_unbox_usize(v_sz_1090_);
lean_dec(v_sz_1090_);
v_i_boxed_1100_ = lean_unbox_usize(v_i_1091_);
lean_dec(v_i_1091_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(v_x_1088_, v_as_1089_, v_sz_boxed_1099_, v_i_boxed_1100_, v_b_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
v_res_1101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1101_, 0, _res.v0);
}
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec_ref(v_as_1089_);
lean_dec(v_x_1088_);
return v_res_1101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(lean_object* v_alt_1102_, lean_object* v_f_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v___y_1111_; 
switch(lean_ptr_tag(v_alt_1102_))
{
case 0:
{
lean_object* v_code_1118_; 
v_code_1118_ = lean_ctor_get(v_alt_1102_, 2);
lean_inc_ref(v_code_1118_);
v___y_1111_ = v_code_1118_;
goto v___jp_1110_;
}
case 1:
{
lean_object* v_code_1119_; 
v_code_1119_ = lean_ctor_get(v_alt_1102_, 1);
lean_inc_ref(v_code_1119_);
v___y_1111_ = v_code_1119_;
goto v___jp_1110_;
}
case 2:
{
lean_object* v_code_1120_; 
v_code_1120_ = lean_ctor_get(v_alt_1102_, 0);
lean_inc_ref(v_code_1120_);
v___y_1111_ = v_code_1120_;
goto v___jp_1110_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1110_:
{
lean_object* v___x_1112_; 
lean_inc(v___y_1108_);
lean_inc_ref(v___y_1107_);
lean_inc(v___y_1106_);
lean_inc_ref(v___y_1105_);
lean_inc_ref(v___y_1104_);
v___x_1112_ = lean_apply_7(v_f_1103_, v___y_1111_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, lean_box(0));
if (lean_ptr_tag(v___x_1112_) == 0)
{
lean_object* v_a_1113_; lean_object* v___x_1114_; uint8_t v_tag_1115_; 
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
lean_inc(v_a_1113_);
lean_dec_ref_known(v___x_1112_, 1);
v___x_1114_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_1102_, v_a_1113_);
v_tag_1115_ = 0;
struct lean_results_1 _res = {v___x_1114_, v_tag_1115_};
return _res;
}
else
{
lean_object* v_a_1116_; uint8_t v_tag_1117_; 
lean_dec_ref(v_alt_1102_);
v_a_1116_ = lean_ctor_get(v___x_1112_, 0);
lean_inc(v_a_1116_);
lean_dec_ref_known(v___x_1112_, 1);
v_tag_1117_ = 1;
struct lean_results_1 _res = {v_a_1116_, v_tag_1117_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg___boxed(lean_object* v_alt_1121_, lean_object* v_f_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v_res_1129_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_alt_1121_, v_f_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
v_res_1129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1129_, 0, _res.v0);
}
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec_ref(v___y_1123_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed(lean_object* v_x_1130_, lean_object* v_info_1131_, lean_object* v_c_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v_res_1139_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(v_x_1130_, v_info_1131_, v_c_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
lean_dec_ref(v_a_1133_);
return v_res_1139_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(lean_object* v_x_1140_, lean_object* v_info_1141_, lean_object* v_i_1142_, lean_object* v_as_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___x_1150_ = lean_array_get_size(v_as_1143_);
v___x_1151_ = lean_nat_dec_lt(v_i_1142_, v___x_1150_);
if (v___x_1151_ == 0)
{
uint8_t v_tag_1152_; 
lean_dec(v_i_1142_);
lean_dec_ref(v_info_1141_);
lean_dec(v_x_1140_);
v_tag_1152_ = 0;
struct lean_results_1 _res = {v_as_1143_, v_tag_1152_};
return _res;
}
else
{
lean_object* v_a_1153_; lean_object* v___x_1154_; lean_object* v___y_1155_; uint8_t v___y_1156_; 
v_a_1153_ = lean_array_fget_borrowed(v_as_1143_, v_i_1142_);
lean_inc_ref(v_info_1141_);
lean_inc(v_x_1140_);
v___x_1154_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed), 9, 2);
lean_closure_set(v___x_1154_, 0, v_x_1140_);
lean_closure_set(v___x_1154_, 1, v_info_1141_);
lean_inc(v_a_1153_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_a_1153_, v___x_1154_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
size_t v___x_1157_; size_t v___x_1158_; uint8_t v___x_1159_; 
v___x_1157_ = lean_ptr_addr(v_a_1153_);
v___x_1158_ = lean_ptr_addr(v___y_1155_);
v___x_1159_ = lean_usize_dec_eq(v___x_1157_, v___x_1158_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1160_ = lean_unsigned_to_nat(1u);
v___x_1161_ = lean_nat_add(v_i_1142_, v___x_1160_);
v___x_1162_ = lean_array_fset(v_as_1143_, v_i_1142_, v___y_1155_);
lean_dec(v_i_1142_);
v_i_1142_ = v___x_1161_;
v_as_1143_ = v___x_1162_;
goto _start;
}
else
{
lean_object* v___x_1165_; lean_object* v___x_1166_; 
lean_dec(v___y_1155_);
v___x_1165_ = lean_unsigned_to_nat(1u);
v___x_1166_ = lean_nat_add(v_i_1142_, v___x_1165_);
lean_dec(v_i_1142_);
v_i_1142_ = v___x_1166_;
goto _start;
}
}
else
{
uint8_t v_tag_1169_; 
lean_dec_ref(v_as_1143_);
lean_dec(v_i_1142_);
lean_dec_ref(v_info_1141_);
lean_dec(v_x_1140_);
v_tag_1169_ = 1;
struct lean_results_1 _res = {v___y_1155_, v_tag_1169_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1171_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_1172_ = lean_unsigned_to_nat(61u);
v___x_1173_ = lean_unsigned_to_nat(248u);
v___x_1174_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0));
v___x_1175_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_1176_ = l_mkPanicMessageWithDecl(v___x_1175_, v___x_1174_, v___x_1173_, v___x_1172_, v___x_1171_);
return v___x_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(lean_object* v_x_1177_, lean_object* v_info_1178_, lean_object* v_c_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_){
_start:
{
switch(lean_ptr_tag(v_c_1179_))
{
case 0:
{
lean_object* v_decl_1186_; lean_object* v_k_1187_; uint8_t v___x_1188_; lean_object* v_instr_1189_; uint8_t v___x_1190_; uint8_t v___x_1191_; 
v_decl_1186_ = lean_ctor_get(v_c_1179_, 0);
v_k_1187_ = lean_ctor_get(v_c_1179_, 1);
v___x_1188_ = 1;
v_instr_1189_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1188_, v_c_1179_);
lean_inc(v_x_1177_);
v___x_1190_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1189_, v_x_1177_);
v___x_1191_ = 1;
if (v___x_1190_ == 0)
{
lean_object* v___y_1192_; uint8_t v___y_1193_; 
lean_inc_ref(v_k_1187_);
lean_inc_ref(v_info_1178_);
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1177_, v_info_1178_, v_k_1187_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1192_ = _res.v0;
v___y_1193_ = _res.v1;
}
if (v___y_1193_ == 0)
{
lean_object* v___y_1195_; lean_object* v_snd_1199_; uint8_t v___x_1200_; 
v_snd_1199_ = lean_ctor_get(v___y_1192_, 1);
v___x_1200_ = lean_unbox(v_snd_1199_);
if (v___x_1200_ == 0)
{
lean_object* v_fst_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1264_; 
lean_inc(v_snd_1199_);
v_fst_1201_ = lean_ctor_get(v___y_1192_, 0);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___y_1192_);
if (v_isSharedCheck_1264_ == 0)
{
lean_object* v_unused_1265_; 
v_unused_1265_ = lean_ctor_get(v___y_1192_, 1);
lean_dec(v_unused_1265_);
v___x_1203_ = v___y_1192_;
v_isShared_1204_ = v_isSharedCheck_1264_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_fst_1201_);
lean_dec(v___y_1192_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1264_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___y_1205_; uint8_t v___y_1206_; 
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1189_, v_x_1177_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1205_ = _res.v0;
v___y_1206_ = _res.v1;
}
if (v___y_1206_ == 0)
{
lean_object* v___y_1208_; lean_object* v___y_1214_; uint8_t v___x_1218_; 
v___x_1218_ = lean_unbox(v___y_1205_);
lean_dec(v___y_1205_);
switch(v___x_1218_)
{
case 0:
{
size_t v___x_1219_; size_t v___x_1220_; uint8_t v___x_1221_; 
lean_del_object(v___x_1203_);
lean_dec(v_snd_1199_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1219_ = lean_ptr_addr(v_k_1187_);
v___x_1220_ = lean_ptr_addr(v_fst_1201_);
v___x_1221_ = lean_usize_dec_eq(v___x_1219_, v___x_1220_);
if (v___x_1221_ == 0)
{
lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1228_; 
lean_inc_ref(v_decl_1186_);
v_isSharedCheck_1228_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1228_ == 0)
{
lean_object* v_unused_1229_; lean_object* v_unused_1230_; 
v_unused_1229_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1229_);
v_unused_1230_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1230_);
v___x_1223_ = v_c_1179_;
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
else
{
lean_dec(v_c_1179_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1226_; 
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 1, v_fst_1201_);
v___x_1226_ = v___x_1223_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_decl_1186_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v_fst_1201_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
v___y_1214_ = v___x_1226_;
goto v___jp_1213_;
}
}
}
else
{
lean_dec(v_fst_1201_);
v___y_1214_ = v_c_1179_;
goto v___jp_1213_;
}
}
case 1:
{
lean_object* v___y_1231_; uint8_t v___y_1232_; 
lean_del_object(v___x_1203_);
lean_dec(v_snd_1199_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1177_, v_info_1178_, v_fst_1201_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1231_ = _res.v0;
v___y_1232_ = _res.v1;
}
lean_dec_ref(v_info_1178_);
if (v___y_1232_ == 0)
{
lean_object* v___y_1234_; size_t v___x_1238_; size_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1238_ = lean_ptr_addr(v_k_1187_);
v___x_1239_ = lean_ptr_addr(v___y_1231_);
v___x_1240_ = lean_usize_dec_eq(v___x_1238_, v___x_1239_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1247_; 
lean_inc_ref(v_decl_1186_);
v_isSharedCheck_1247_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1247_ == 0)
{
lean_object* v_unused_1248_; lean_object* v_unused_1249_; 
v_unused_1248_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1248_);
v_unused_1249_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1249_);
v___x_1242_ = v_c_1179_;
v_isShared_1243_ = v_isSharedCheck_1247_;
goto v_resetjp_1241_;
}
else
{
lean_dec(v_c_1179_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1247_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1245_; 
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 1, v___y_1231_);
v___x_1245_ = v___x_1242_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_decl_1186_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v___y_1231_);
v___x_1245_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
v___y_1234_ = v___x_1245_;
goto v___jp_1233_;
}
}
}
else
{
lean_dec(v___y_1231_);
v___y_1234_ = v_c_1179_;
goto v___jp_1233_;
}
v___jp_1233_:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; uint8_t v_tag_1237_; 
v___x_1235_ = lean_box(v___x_1191_);
v___x_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___y_1234_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
v_tag_1237_ = 0;
struct lean_results_1 _res = {v___x_1236_, v_tag_1237_};
return _res;
}
}
else
{
uint8_t v_tag_1250_; 
lean_dec_ref_known(v_c_1179_, 2);
v_tag_1250_ = 1;
struct lean_results_1 _res = {v___y_1231_, v_tag_1250_};
return _res;
}
}
case 2:
{
size_t v___x_1251_; size_t v___x_1252_; uint8_t v___x_1253_; 
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1251_ = lean_ptr_addr(v_k_1187_);
v___x_1252_ = lean_ptr_addr(v_fst_1201_);
v___x_1253_ = lean_usize_dec_eq(v___x_1251_, v___x_1252_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1260_; 
lean_inc_ref(v_decl_1186_);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1260_ == 0)
{
lean_object* v_unused_1261_; lean_object* v_unused_1262_; 
v_unused_1261_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1261_);
v_unused_1262_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1262_);
v___x_1255_ = v_c_1179_;
v_isShared_1256_ = v_isSharedCheck_1260_;
goto v_resetjp_1254_;
}
else
{
lean_dec(v_c_1179_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1260_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___x_1258_; 
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 1, v_fst_1201_);
v___x_1258_ = v___x_1255_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_decl_1186_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v_fst_1201_);
v___x_1258_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
v___y_1208_ = v___x_1258_;
goto v___jp_1207_;
}
}
}
else
{
lean_dec(v_fst_1201_);
v___y_1208_ = v_c_1179_;
goto v___jp_1207_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1207_:
{
lean_object* v___x_1210_; 
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 0, v___y_1208_);
v___x_1210_ = v___x_1203_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___y_1208_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v_snd_1199_);
v___x_1210_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
uint8_t v_tag_1211_; 
v_tag_1211_ = 0;
struct lean_results_1 _res = {v___x_1210_, v_tag_1211_};
return _res;
}
}
v___jp_1213_:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; uint8_t v_tag_1217_; 
v___x_1215_ = lean_box(v___x_1191_);
v___x_1216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1216_, 0, v___y_1214_);
lean_ctor_set(v___x_1216_, 1, v___x_1215_);
v_tag_1217_ = 0;
struct lean_results_1 _res = {v___x_1216_, v_tag_1217_};
return _res;
}
}
else
{
uint8_t v_tag_1263_; 
lean_del_object(v___x_1203_);
lean_dec(v_fst_1201_);
lean_dec(v_snd_1199_);
lean_dec_ref_known(v_c_1179_, 2);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_tag_1263_ = 1;
struct lean_results_1 _res = {v___y_1205_, v_tag_1263_};
return _res;
}
}
}
else
{
lean_object* v_fst_1266_; size_t v___x_1267_; size_t v___x_1268_; uint8_t v___x_1269_; 
lean_dec_ref(v_instr_1189_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_fst_1266_ = lean_ctor_get(v___y_1192_, 0);
lean_inc(v_fst_1266_);
lean_dec(v___y_1192_);
v___x_1267_ = lean_ptr_addr(v_k_1187_);
v___x_1268_ = lean_ptr_addr(v_fst_1266_);
v___x_1269_ = lean_usize_dec_eq(v___x_1267_, v___x_1268_);
if (v___x_1269_ == 0)
{
lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1276_; 
lean_inc_ref(v_decl_1186_);
v_isSharedCheck_1276_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1276_ == 0)
{
lean_object* v_unused_1277_; lean_object* v_unused_1278_; 
v_unused_1277_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1277_);
v_unused_1278_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1278_);
v___x_1271_ = v_c_1179_;
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
else
{
lean_dec(v_c_1179_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1274_; 
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 1, v_fst_1266_);
v___x_1274_ = v___x_1271_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_decl_1186_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v_fst_1266_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
v___y_1195_ = v___x_1274_;
goto v___jp_1194_;
}
}
}
else
{
lean_dec(v_fst_1266_);
v___y_1195_ = v_c_1179_;
goto v___jp_1194_;
}
}
v___jp_1194_:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; uint8_t v_tag_1198_; 
v___x_1196_ = lean_box(v___x_1191_);
v___x_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___y_1195_);
lean_ctor_set(v___x_1197_, 1, v___x_1196_);
v_tag_1198_ = 0;
struct lean_results_1 _res = {v___x_1197_, v_tag_1198_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1189_);
lean_dec_ref_known(v_c_1179_, 2);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
struct lean_results_1 _res = {v___y_1192_, v___y_1193_};
return _res;
}
}
else
{
lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v_tag_1281_; 
lean_dec_ref(v_instr_1189_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1279_ = lean_box(v___x_1191_);
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v_c_1179_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v_tag_1281_ = 0;
struct lean_results_1 _res = {v___x_1280_, v_tag_1281_};
return _res;
}
}
case 2:
{
lean_object* v_decl_1282_; lean_object* v_k_1283_; lean_object* v___y_1284_; uint8_t v___y_1285_; 
v_decl_1282_ = lean_ctor_get(v_c_1179_, 0);
v_k_1283_ = lean_ctor_get(v_c_1179_, 1);
lean_inc_ref(v_k_1283_);
lean_inc_ref(v_info_1178_);
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1177_, v_info_1178_, v_k_1283_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
if (v___y_1285_ == 0)
{
lean_object* v_fst_1286_; lean_object* v_snd_1287_; lean_object* v_params_1288_; lean_object* v_type_1289_; lean_object* v_value_1290_; uint8_t v___x_1291_; lean_object* v___y_1292_; uint8_t v___y_1293_; 
v_fst_1286_ = lean_ctor_get(v___y_1284_, 0);
lean_inc(v_fst_1286_);
v_snd_1287_ = lean_ctor_get(v___y_1284_, 1);
lean_inc(v_snd_1287_);
lean_dec(v___y_1284_);
v_params_1288_ = lean_ctor_get(v_decl_1282_, 2);
v_type_1289_ = lean_ctor_get(v_decl_1282_, 3);
v_value_1290_ = lean_ctor_get(v_decl_1282_, 4);
v___x_1291_ = 1;
lean_inc_ref(v_value_1290_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1177_, v_info_1178_, v_value_1290_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1292_ = _res.v0;
v___y_1293_ = _res.v1;
}
if (v___y_1293_ == 0)
{
lean_object* v_fst_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1331_; 
v_fst_1294_ = lean_ctor_get(v___y_1292_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v___y_1292_);
if (v_isSharedCheck_1331_ == 0)
{
lean_object* v_unused_1332_; 
v_unused_1332_ = lean_ctor_get(v___y_1292_, 1);
lean_dec(v_unused_1332_);
v___x_1296_ = v___y_1292_;
v_isShared_1297_ = v_isSharedCheck_1331_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_fst_1294_);
lean_dec(v___y_1292_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1331_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v___y_1298_; uint8_t v___y_1299_; 
lean_inc_ref(v_params_1288_);
lean_inc_ref(v_type_1289_);
lean_inc_ref(v_decl_1282_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1291_, v_decl_1282_, v_type_1289_, v_params_1288_, v_fst_1294_, v_a_1182_);
v___y_1298_ = _res.v0;
v___y_1299_ = _res.v1;
}
if (v___y_1299_ == 0)
{
lean_object* v___y_1301_; size_t v___x_1306_; size_t v___x_1307_; uint8_t v___x_1308_; 
v___x_1306_ = lean_ptr_addr(v_k_1283_);
v___x_1307_ = lean_ptr_addr(v_fst_1286_);
v___x_1308_ = lean_usize_dec_eq(v___x_1306_, v___x_1307_);
if (v___x_1308_ == 0)
{
lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1315_; 
v_isSharedCheck_1315_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1315_ == 0)
{
lean_object* v_unused_1316_; lean_object* v_unused_1317_; 
v_unused_1316_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1316_);
v_unused_1317_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1317_);
v___x_1310_ = v_c_1179_;
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
else
{
lean_dec(v_c_1179_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1313_; 
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 1, v_fst_1286_);
lean_ctor_set(v___x_1310_, 0, v___y_1298_);
v___x_1313_ = v___x_1310_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___y_1298_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_fst_1286_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
v___y_1301_ = v___x_1313_;
goto v___jp_1300_;
}
}
}
else
{
size_t v___x_1318_; size_t v___x_1319_; uint8_t v___x_1320_; 
v___x_1318_ = lean_ptr_addr(v_decl_1282_);
v___x_1319_ = lean_ptr_addr(v___y_1298_);
v___x_1320_ = lean_usize_dec_eq(v___x_1318_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1327_; 
v_isSharedCheck_1327_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1327_ == 0)
{
lean_object* v_unused_1328_; lean_object* v_unused_1329_; 
v_unused_1328_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1328_);
v_unused_1329_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1329_);
v___x_1322_ = v_c_1179_;
v_isShared_1323_ = v_isSharedCheck_1327_;
goto v_resetjp_1321_;
}
else
{
lean_dec(v_c_1179_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1327_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1325_; 
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 1, v_fst_1286_);
lean_ctor_set(v___x_1322_, 0, v___y_1298_);
v___x_1325_ = v___x_1322_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v___y_1298_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v_fst_1286_);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
v___y_1301_ = v___x_1325_;
goto v___jp_1300_;
}
}
}
else
{
lean_dec(v___y_1298_);
lean_dec(v_fst_1286_);
v___y_1301_ = v_c_1179_;
goto v___jp_1300_;
}
}
v___jp_1300_:
{
lean_object* v___x_1303_; 
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 1, v_snd_1287_);
lean_ctor_set(v___x_1296_, 0, v___y_1301_);
v___x_1303_ = v___x_1296_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v___y_1301_);
lean_ctor_set(v_reuseFailAlloc_1305_, 1, v_snd_1287_);
v___x_1303_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
uint8_t v_tag_1304_; 
v_tag_1304_ = 0;
struct lean_results_1 _res = {v___x_1303_, v_tag_1304_};
return _res;
}
}
}
else
{
uint8_t v_tag_1330_; 
lean_del_object(v___x_1296_);
lean_dec(v_snd_1287_);
lean_dec(v_fst_1286_);
lean_dec_ref_known(v_c_1179_, 2);
v_tag_1330_ = 1;
struct lean_results_1 _res = {v___y_1298_, v_tag_1330_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1287_);
lean_dec(v_fst_1286_);
lean_dec_ref_known(v_c_1179_, 2);
struct lean_results_1 _res = {v___y_1292_, v___y_1293_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_1179_, 2);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
struct lean_results_1 _res = {v___y_1284_, v___y_1285_};
return _res;
}
}
case 3:
{
lean_object* v___y_1333_; uint8_t v___y_1334_; 
lean_dec_ref(v_info_1178_);
lean_inc_ref(v_c_1179_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1179_, v_x_1177_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
lean_object* v___x_1335_; uint8_t v_tag_1336_; 
v___x_1335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1335_, 0, v_c_1179_);
lean_ctor_set(v___x_1335_, 1, v___y_1333_);
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1335_, v_tag_1336_};
return _res;
}
else
{
uint8_t v_tag_1337_; 
lean_dec_ref_known(v_c_1179_, 2);
v_tag_1337_ = 1;
struct lean_results_1 _res = {v___y_1333_, v_tag_1337_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1338_; lean_object* v___y_1339_; uint8_t v___y_1340_; 
v_cases_1338_ = lean_ctor_get(v_c_1179_, 0);
lean_inc_ref(v_cases_1338_);
lean_inc(v_x_1177_);
lean_inc_ref(v_c_1179_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1179_, v_x_1177_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
if (v___y_1340_ == 0)
{
uint8_t v___x_1341_; 
v___x_1341_ = lean_unbox(v___y_1339_);
if (v___x_1341_ == 0)
{
lean_object* v___x_1342_; uint8_t v_tag_1343_; 
lean_dec_ref(v_cases_1338_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1342_, 0, v_c_1179_);
lean_ctor_set(v___x_1342_, 1, v___y_1339_);
v_tag_1343_ = 0;
struct lean_results_1 _res = {v___x_1342_, v_tag_1343_};
return _res;
}
else
{
lean_object* v_typeName_1344_; lean_object* v_resultType_1345_; lean_object* v_discr_1346_; lean_object* v_alts_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1373_; 
v_typeName_1344_ = lean_ctor_get(v_cases_1338_, 0);
v_resultType_1345_ = lean_ctor_get(v_cases_1338_, 1);
v_discr_1346_ = lean_ctor_get(v_cases_1338_, 2);
v_alts_1347_ = lean_ctor_get(v_cases_1338_, 3);
v_isSharedCheck_1373_ = !lean_is_exclusive(v_cases_1338_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1349_ = v_cases_1338_;
v_isShared_1350_ = v_isSharedCheck_1373_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_alts_1347_);
lean_inc(v_discr_1346_);
lean_inc(v_resultType_1345_);
lean_inc(v_typeName_1344_);
lean_dec(v_cases_1338_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1373_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1351_; lean_object* v___y_1352_; uint8_t v___y_1353_; 
v___x_1351_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1347_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(v_x_1177_, v_info_1178_, v___x_1351_, v_alts_1347_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1352_ = _res.v0;
v___y_1353_ = _res.v1;
}
if (v___y_1353_ == 0)
{
lean_object* v___y_1355_; size_t v___x_1358_; size_t v___x_1359_; uint8_t v___x_1360_; 
v___x_1358_ = lean_ptr_addr(v_alts_1347_);
lean_dec_ref(v_alts_1347_);
v___x_1359_ = lean_ptr_addr(v___y_1352_);
v___x_1360_ = lean_usize_dec_eq(v___x_1358_, v___x_1359_);
if (v___x_1360_ == 0)
{
lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1370_; 
v_isSharedCheck_1370_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1370_ == 0)
{
lean_object* v_unused_1371_; 
v_unused_1371_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1371_);
v___x_1362_ = v_c_1179_;
v_isShared_1363_ = v_isSharedCheck_1370_;
goto v_resetjp_1361_;
}
else
{
lean_dec(v_c_1179_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1370_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v___x_1365_; 
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 3, v___y_1352_);
v___x_1365_ = v___x_1349_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_typeName_1344_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_resultType_1345_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v_discr_1346_);
lean_ctor_set(v_reuseFailAlloc_1369_, 3, v___y_1352_);
v___x_1365_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1367_; 
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 0, v___x_1365_);
v___x_1367_ = v___x_1362_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v___x_1365_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
v___y_1355_ = v___x_1367_;
goto v___jp_1354_;
}
}
}
}
else
{
lean_dec(v___y_1352_);
lean_del_object(v___x_1349_);
lean_dec(v_discr_1346_);
lean_dec_ref(v_resultType_1345_);
lean_dec(v_typeName_1344_);
v___y_1355_ = v_c_1179_;
goto v___jp_1354_;
}
v___jp_1354_:
{
lean_object* v___x_1356_; uint8_t v_tag_1357_; 
v___x_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1356_, 0, v___y_1355_);
lean_ctor_set(v___x_1356_, 1, v___y_1339_);
v_tag_1357_ = 0;
struct lean_results_1 _res = {v___x_1356_, v_tag_1357_};
return _res;
}
}
else
{
uint8_t v_tag_1372_; 
lean_del_object(v___x_1349_);
lean_dec_ref(v_alts_1347_);
lean_dec(v_discr_1346_);
lean_dec_ref(v_resultType_1345_);
lean_dec(v_typeName_1344_);
lean_dec(v___y_1339_);
lean_dec_ref_known(v_c_1179_, 1);
v_tag_1372_ = 1;
struct lean_results_1 _res = {v___y_1352_, v_tag_1372_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1374_; 
lean_dec_ref_known(v_c_1179_, 1);
lean_dec_ref(v_cases_1338_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_tag_1374_ = 1;
struct lean_results_1 _res = {v___y_1339_, v_tag_1374_};
return _res;
}
}
case 5:
{
lean_object* v___y_1375_; uint8_t v___y_1376_; 
lean_dec_ref(v_info_1178_);
lean_inc_ref(v_c_1179_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1179_, v_x_1177_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1375_ = _res.v0;
v___y_1376_ = _res.v1;
}
if (v___y_1376_ == 0)
{
lean_object* v___x_1377_; uint8_t v_tag_1378_; 
v___x_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1377_, 0, v_c_1179_);
lean_ctor_set(v___x_1377_, 1, v___y_1375_);
v_tag_1378_ = 0;
struct lean_results_1 _res = {v___x_1377_, v_tag_1378_};
return _res;
}
else
{
uint8_t v_tag_1379_; 
lean_dec_ref_known(v_c_1179_, 1);
v_tag_1379_ = 1;
struct lean_results_1 _res = {v___y_1375_, v_tag_1379_};
return _res;
}
}
case 6:
{
lean_object* v___y_1380_; uint8_t v___y_1381_; 
lean_dec_ref(v_info_1178_);
lean_inc_ref(v_c_1179_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1179_, v_x_1177_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
if (v___y_1381_ == 0)
{
lean_object* v___x_1382_; uint8_t v_tag_1383_; 
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v_c_1179_);
lean_ctor_set(v___x_1382_, 1, v___y_1380_);
v_tag_1383_ = 0;
struct lean_results_1 _res = {v___x_1382_, v_tag_1383_};
return _res;
}
else
{
uint8_t v_tag_1384_; 
lean_dec_ref_known(v_c_1179_, 1);
v_tag_1384_ = 1;
struct lean_results_1 _res = {v___y_1380_, v_tag_1384_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_1385_; lean_object* v_i_1386_; lean_object* v_y_1387_; lean_object* v_k_1388_; uint8_t v___x_1389_; lean_object* v_instr_1390_; uint8_t v___x_1391_; uint8_t v___x_1392_; 
v_fvarId_1385_ = lean_ctor_get(v_c_1179_, 0);
v_i_1386_ = lean_ctor_get(v_c_1179_, 1);
v_y_1387_ = lean_ctor_get(v_c_1179_, 2);
v_k_1388_ = lean_ctor_get(v_c_1179_, 3);
v___x_1389_ = 1;
v_instr_1390_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1389_, v_c_1179_);
lean_inc(v_x_1177_);
v___x_1391_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1390_, v_x_1177_);
v___x_1392_ = 1;
if (v___x_1391_ == 0)
{
lean_object* v___y_1393_; uint8_t v___y_1394_; 
lean_inc_ref(v_k_1388_);
lean_inc_ref(v_info_1178_);
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1177_, v_info_1178_, v_k_1388_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1393_ = _res.v0;
v___y_1394_ = _res.v1;
}
if (v___y_1394_ == 0)
{
lean_object* v___y_1396_; lean_object* v_snd_1400_; uint8_t v___x_1401_; 
v_snd_1400_ = lean_ctor_get(v___y_1393_, 1);
v___x_1401_ = lean_unbox(v_snd_1400_);
if (v___x_1401_ == 0)
{
lean_object* v_fst_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1471_; 
lean_inc(v_snd_1400_);
v_fst_1402_ = lean_ctor_get(v___y_1393_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___y_1393_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; 
v_unused_1472_ = lean_ctor_get(v___y_1393_, 1);
lean_dec(v_unused_1472_);
v___x_1404_ = v___y_1393_;
v_isShared_1405_ = v_isSharedCheck_1471_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_fst_1402_);
lean_dec(v___y_1393_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1471_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___y_1406_; uint8_t v___y_1407_; 
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1390_, v_x_1177_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
lean_object* v___y_1409_; lean_object* v___y_1415_; uint8_t v___x_1419_; 
v___x_1419_ = lean_unbox(v___y_1406_);
lean_dec(v___y_1406_);
switch(v___x_1419_)
{
case 0:
{
size_t v___x_1420_; size_t v___x_1421_; uint8_t v___x_1422_; 
lean_del_object(v___x_1404_);
lean_dec(v_snd_1400_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1420_ = lean_ptr_addr(v_k_1388_);
v___x_1421_ = lean_ptr_addr(v_fst_1402_);
v___x_1422_ = lean_usize_dec_eq(v___x_1420_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1429_; 
lean_inc(v_y_1387_);
lean_inc(v_i_1386_);
lean_inc(v_fvarId_1385_);
v_isSharedCheck_1429_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1429_ == 0)
{
lean_object* v_unused_1430_; lean_object* v_unused_1431_; lean_object* v_unused_1432_; lean_object* v_unused_1433_; 
v_unused_1430_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1430_);
v_unused_1431_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1431_);
v_unused_1432_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1432_);
v_unused_1433_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1433_);
v___x_1424_ = v_c_1179_;
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
else
{
lean_dec(v_c_1179_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___x_1427_; 
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 3, v_fst_1402_);
v___x_1427_ = v___x_1424_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v_fvarId_1385_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v_i_1386_);
lean_ctor_set(v_reuseFailAlloc_1428_, 2, v_y_1387_);
lean_ctor_set(v_reuseFailAlloc_1428_, 3, v_fst_1402_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
v___y_1415_ = v___x_1427_;
goto v___jp_1414_;
}
}
}
else
{
lean_dec(v_fst_1402_);
v___y_1415_ = v_c_1179_;
goto v___jp_1414_;
}
}
case 1:
{
lean_object* v___y_1434_; uint8_t v___y_1435_; 
lean_del_object(v___x_1404_);
lean_dec(v_snd_1400_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1177_, v_info_1178_, v_fst_1402_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1434_ = _res.v0;
v___y_1435_ = _res.v1;
}
lean_dec_ref(v_info_1178_);
if (v___y_1435_ == 0)
{
lean_object* v___y_1437_; size_t v___x_1441_; size_t v___x_1442_; uint8_t v___x_1443_; 
v___x_1441_ = lean_ptr_addr(v_k_1388_);
v___x_1442_ = lean_ptr_addr(v___y_1434_);
v___x_1443_ = lean_usize_dec_eq(v___x_1441_, v___x_1442_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1450_; 
lean_inc(v_y_1387_);
lean_inc(v_i_1386_);
lean_inc(v_fvarId_1385_);
v_isSharedCheck_1450_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1450_ == 0)
{
lean_object* v_unused_1451_; lean_object* v_unused_1452_; lean_object* v_unused_1453_; lean_object* v_unused_1454_; 
v_unused_1451_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1451_);
v_unused_1452_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1452_);
v_unused_1453_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1453_);
v_unused_1454_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1454_);
v___x_1445_ = v_c_1179_;
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
else
{
lean_dec(v_c_1179_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___x_1448_; 
if (v_isShared_1446_ == 0)
{
lean_ctor_set(v___x_1445_, 3, v___y_1434_);
v___x_1448_ = v___x_1445_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v_fvarId_1385_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v_i_1386_);
lean_ctor_set(v_reuseFailAlloc_1449_, 2, v_y_1387_);
lean_ctor_set(v_reuseFailAlloc_1449_, 3, v___y_1434_);
v___x_1448_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
v___y_1437_ = v___x_1448_;
goto v___jp_1436_;
}
}
}
else
{
lean_dec(v___y_1434_);
v___y_1437_ = v_c_1179_;
goto v___jp_1436_;
}
v___jp_1436_:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; uint8_t v_tag_1440_; 
v___x_1438_ = lean_box(v___x_1392_);
v___x_1439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1439_, 0, v___y_1437_);
lean_ctor_set(v___x_1439_, 1, v___x_1438_);
v_tag_1440_ = 0;
struct lean_results_1 _res = {v___x_1439_, v_tag_1440_};
return _res;
}
}
else
{
uint8_t v_tag_1455_; 
lean_dec_ref_known(v_c_1179_, 4);
v_tag_1455_ = 1;
struct lean_results_1 _res = {v___y_1434_, v_tag_1455_};
return _res;
}
}
case 2:
{
size_t v___x_1456_; size_t v___x_1457_; uint8_t v___x_1458_; 
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1456_ = lean_ptr_addr(v_k_1388_);
v___x_1457_ = lean_ptr_addr(v_fst_1402_);
v___x_1458_ = lean_usize_dec_eq(v___x_1456_, v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1465_; 
lean_inc(v_y_1387_);
lean_inc(v_i_1386_);
lean_inc(v_fvarId_1385_);
v_isSharedCheck_1465_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1465_ == 0)
{
lean_object* v_unused_1466_; lean_object* v_unused_1467_; lean_object* v_unused_1468_; lean_object* v_unused_1469_; 
v_unused_1466_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1466_);
v_unused_1467_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1467_);
v_unused_1468_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1468_);
v_unused_1469_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1469_);
v___x_1460_ = v_c_1179_;
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
else
{
lean_dec(v_c_1179_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
lean_ctor_set(v___x_1460_, 3, v_fst_1402_);
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_fvarId_1385_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v_i_1386_);
lean_ctor_set(v_reuseFailAlloc_1464_, 2, v_y_1387_);
lean_ctor_set(v_reuseFailAlloc_1464_, 3, v_fst_1402_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
v___y_1409_ = v___x_1463_;
goto v___jp_1408_;
}
}
}
else
{
lean_dec(v_fst_1402_);
v___y_1409_ = v_c_1179_;
goto v___jp_1408_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1408_:
{
lean_object* v___x_1411_; 
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 0, v___y_1409_);
v___x_1411_ = v___x_1404_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___y_1409_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v_snd_1400_);
v___x_1411_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
uint8_t v_tag_1412_; 
v_tag_1412_ = 0;
struct lean_results_1 _res = {v___x_1411_, v_tag_1412_};
return _res;
}
}
v___jp_1414_:
{
lean_object* v___x_1416_; lean_object* v___x_1417_; uint8_t v_tag_1418_; 
v___x_1416_ = lean_box(v___x_1392_);
v___x_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1417_, 0, v___y_1415_);
lean_ctor_set(v___x_1417_, 1, v___x_1416_);
v_tag_1418_ = 0;
struct lean_results_1 _res = {v___x_1417_, v_tag_1418_};
return _res;
}
}
else
{
uint8_t v_tag_1470_; 
lean_del_object(v___x_1404_);
lean_dec(v_fst_1402_);
lean_dec(v_snd_1400_);
lean_dec_ref_known(v_c_1179_, 4);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v___y_1406_, v_tag_1470_};
return _res;
}
}
}
else
{
lean_object* v_fst_1473_; size_t v___x_1474_; size_t v___x_1475_; uint8_t v___x_1476_; 
lean_dec_ref(v_instr_1390_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_fst_1473_ = lean_ctor_get(v___y_1393_, 0);
lean_inc(v_fst_1473_);
lean_dec(v___y_1393_);
v___x_1474_ = lean_ptr_addr(v_k_1388_);
v___x_1475_ = lean_ptr_addr(v_fst_1473_);
v___x_1476_ = lean_usize_dec_eq(v___x_1474_, v___x_1475_);
if (v___x_1476_ == 0)
{
lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1483_; 
lean_inc(v_y_1387_);
lean_inc(v_i_1386_);
lean_inc(v_fvarId_1385_);
v_isSharedCheck_1483_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1483_ == 0)
{
lean_object* v_unused_1484_; lean_object* v_unused_1485_; lean_object* v_unused_1486_; lean_object* v_unused_1487_; 
v_unused_1484_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1484_);
v_unused_1485_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1485_);
v_unused_1486_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1486_);
v_unused_1487_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1487_);
v___x_1478_ = v_c_1179_;
v_isShared_1479_ = v_isSharedCheck_1483_;
goto v_resetjp_1477_;
}
else
{
lean_dec(v_c_1179_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1483_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
lean_object* v___x_1481_; 
if (v_isShared_1479_ == 0)
{
lean_ctor_set(v___x_1478_, 3, v_fst_1473_);
v___x_1481_ = v___x_1478_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v_fvarId_1385_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_i_1386_);
lean_ctor_set(v_reuseFailAlloc_1482_, 2, v_y_1387_);
lean_ctor_set(v_reuseFailAlloc_1482_, 3, v_fst_1473_);
v___x_1481_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
v___y_1396_ = v___x_1481_;
goto v___jp_1395_;
}
}
}
else
{
lean_dec(v_fst_1473_);
v___y_1396_ = v_c_1179_;
goto v___jp_1395_;
}
}
v___jp_1395_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; uint8_t v_tag_1399_; 
v___x_1397_ = lean_box(v___x_1392_);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___y_1396_);
lean_ctor_set(v___x_1398_, 1, v___x_1397_);
v_tag_1399_ = 0;
struct lean_results_1 _res = {v___x_1398_, v_tag_1399_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1390_);
lean_dec_ref_known(v_c_1179_, 4);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
struct lean_results_1 _res = {v___y_1393_, v___y_1394_};
return _res;
}
}
else
{
lean_object* v___x_1488_; lean_object* v___x_1489_; uint8_t v_tag_1490_; 
lean_dec_ref(v_instr_1390_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1488_ = lean_box(v___x_1392_);
v___x_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1489_, 0, v_c_1179_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
v_tag_1490_ = 0;
struct lean_results_1 _res = {v___x_1489_, v_tag_1490_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_1491_; lean_object* v_i_1492_; lean_object* v_offset_1493_; lean_object* v_y_1494_; lean_object* v_ty_1495_; lean_object* v_k_1496_; uint8_t v___x_1497_; lean_object* v_instr_1498_; uint8_t v___x_1499_; uint8_t v___x_1500_; 
v_fvarId_1491_ = lean_ctor_get(v_c_1179_, 0);
v_i_1492_ = lean_ctor_get(v_c_1179_, 1);
v_offset_1493_ = lean_ctor_get(v_c_1179_, 2);
v_y_1494_ = lean_ctor_get(v_c_1179_, 3);
v_ty_1495_ = lean_ctor_get(v_c_1179_, 4);
v_k_1496_ = lean_ctor_get(v_c_1179_, 5);
v___x_1497_ = 1;
v_instr_1498_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1497_, v_c_1179_);
lean_inc(v_x_1177_);
v___x_1499_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1498_, v_x_1177_);
v___x_1500_ = 1;
if (v___x_1499_ == 0)
{
lean_object* v___y_1501_; uint8_t v___y_1502_; 
lean_inc_ref(v_k_1496_);
lean_inc_ref(v_info_1178_);
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1177_, v_info_1178_, v_k_1496_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
if (v___y_1502_ == 0)
{
lean_object* v___y_1504_; lean_object* v_snd_1508_; uint8_t v___x_1509_; 
v_snd_1508_ = lean_ctor_get(v___y_1501_, 1);
v___x_1509_ = lean_unbox(v_snd_1508_);
if (v___x_1509_ == 0)
{
lean_object* v_fst_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1585_; 
lean_inc(v_snd_1508_);
v_fst_1510_ = lean_ctor_get(v___y_1501_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___y_1501_);
if (v_isSharedCheck_1585_ == 0)
{
lean_object* v_unused_1586_; 
v_unused_1586_ = lean_ctor_get(v___y_1501_, 1);
lean_dec(v_unused_1586_);
v___x_1512_ = v___y_1501_;
v_isShared_1513_ = v_isSharedCheck_1585_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_fst_1510_);
lean_dec(v___y_1501_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1585_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v___y_1514_; uint8_t v___y_1515_; 
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1498_, v_x_1177_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
if (v___y_1515_ == 0)
{
lean_object* v___y_1517_; lean_object* v___y_1523_; uint8_t v___x_1527_; 
v___x_1527_ = lean_unbox(v___y_1514_);
lean_dec(v___y_1514_);
switch(v___x_1527_)
{
case 0:
{
size_t v___x_1528_; size_t v___x_1529_; uint8_t v___x_1530_; 
lean_del_object(v___x_1512_);
lean_dec(v_snd_1508_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1528_ = lean_ptr_addr(v_k_1496_);
v___x_1529_ = lean_ptr_addr(v_fst_1510_);
v___x_1530_ = lean_usize_dec_eq(v___x_1528_, v___x_1529_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1537_; 
lean_inc_ref(v_ty_1495_);
lean_inc(v_y_1494_);
lean_inc(v_offset_1493_);
lean_inc(v_i_1492_);
lean_inc(v_fvarId_1491_);
v_isSharedCheck_1537_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1537_ == 0)
{
lean_object* v_unused_1538_; lean_object* v_unused_1539_; lean_object* v_unused_1540_; lean_object* v_unused_1541_; lean_object* v_unused_1542_; lean_object* v_unused_1543_; 
v_unused_1538_ = lean_ctor_get(v_c_1179_, 5);
lean_dec(v_unused_1538_);
v_unused_1539_ = lean_ctor_get(v_c_1179_, 4);
lean_dec(v_unused_1539_);
v_unused_1540_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1540_);
v_unused_1541_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1541_);
v_unused_1542_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1542_);
v_unused_1543_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1543_);
v___x_1532_ = v_c_1179_;
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
else
{
lean_dec(v_c_1179_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v___x_1535_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 5, v_fst_1510_);
v___x_1535_ = v___x_1532_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v_fvarId_1491_);
lean_ctor_set(v_reuseFailAlloc_1536_, 1, v_i_1492_);
lean_ctor_set(v_reuseFailAlloc_1536_, 2, v_offset_1493_);
lean_ctor_set(v_reuseFailAlloc_1536_, 3, v_y_1494_);
lean_ctor_set(v_reuseFailAlloc_1536_, 4, v_ty_1495_);
lean_ctor_set(v_reuseFailAlloc_1536_, 5, v_fst_1510_);
v___x_1535_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
v___y_1523_ = v___x_1535_;
goto v___jp_1522_;
}
}
}
else
{
lean_dec(v_fst_1510_);
v___y_1523_ = v_c_1179_;
goto v___jp_1522_;
}
}
case 1:
{
lean_object* v___y_1544_; uint8_t v___y_1545_; 
lean_del_object(v___x_1512_);
lean_dec(v_snd_1508_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1177_, v_info_1178_, v_fst_1510_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1544_ = _res.v0;
v___y_1545_ = _res.v1;
}
lean_dec_ref(v_info_1178_);
if (v___y_1545_ == 0)
{
lean_object* v___y_1547_; size_t v___x_1551_; size_t v___x_1552_; uint8_t v___x_1553_; 
v___x_1551_ = lean_ptr_addr(v_k_1496_);
v___x_1552_ = lean_ptr_addr(v___y_1544_);
v___x_1553_ = lean_usize_dec_eq(v___x_1551_, v___x_1552_);
if (v___x_1553_ == 0)
{
lean_object* v___x_1555_; uint8_t v_isShared_1556_; uint8_t v_isSharedCheck_1560_; 
lean_inc_ref(v_ty_1495_);
lean_inc(v_y_1494_);
lean_inc(v_offset_1493_);
lean_inc(v_i_1492_);
lean_inc(v_fvarId_1491_);
v_isSharedCheck_1560_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1560_ == 0)
{
lean_object* v_unused_1561_; lean_object* v_unused_1562_; lean_object* v_unused_1563_; lean_object* v_unused_1564_; lean_object* v_unused_1565_; lean_object* v_unused_1566_; 
v_unused_1561_ = lean_ctor_get(v_c_1179_, 5);
lean_dec(v_unused_1561_);
v_unused_1562_ = lean_ctor_get(v_c_1179_, 4);
lean_dec(v_unused_1562_);
v_unused_1563_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1563_);
v_unused_1564_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1564_);
v_unused_1565_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1565_);
v_unused_1566_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1566_);
v___x_1555_ = v_c_1179_;
v_isShared_1556_ = v_isSharedCheck_1560_;
goto v_resetjp_1554_;
}
else
{
lean_dec(v_c_1179_);
v___x_1555_ = lean_box(0);
v_isShared_1556_ = v_isSharedCheck_1560_;
goto v_resetjp_1554_;
}
v_resetjp_1554_:
{
lean_object* v___x_1558_; 
if (v_isShared_1556_ == 0)
{
lean_ctor_set(v___x_1555_, 5, v___y_1544_);
v___x_1558_ = v___x_1555_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v_fvarId_1491_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_i_1492_);
lean_ctor_set(v_reuseFailAlloc_1559_, 2, v_offset_1493_);
lean_ctor_set(v_reuseFailAlloc_1559_, 3, v_y_1494_);
lean_ctor_set(v_reuseFailAlloc_1559_, 4, v_ty_1495_);
lean_ctor_set(v_reuseFailAlloc_1559_, 5, v___y_1544_);
v___x_1558_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
v___y_1547_ = v___x_1558_;
goto v___jp_1546_;
}
}
}
else
{
lean_dec(v___y_1544_);
v___y_1547_ = v_c_1179_;
goto v___jp_1546_;
}
v___jp_1546_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v_tag_1550_; 
v___x_1548_ = lean_box(v___x_1500_);
v___x_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___y_1547_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
v_tag_1550_ = 0;
struct lean_results_1 _res = {v___x_1549_, v_tag_1550_};
return _res;
}
}
else
{
uint8_t v_tag_1567_; 
lean_dec_ref_known(v_c_1179_, 6);
v_tag_1567_ = 1;
struct lean_results_1 _res = {v___y_1544_, v_tag_1567_};
return _res;
}
}
case 2:
{
size_t v___x_1568_; size_t v___x_1569_; uint8_t v___x_1570_; 
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1568_ = lean_ptr_addr(v_k_1496_);
v___x_1569_ = lean_ptr_addr(v_fst_1510_);
v___x_1570_ = lean_usize_dec_eq(v___x_1568_, v___x_1569_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1577_; 
lean_inc_ref(v_ty_1495_);
lean_inc(v_y_1494_);
lean_inc(v_offset_1493_);
lean_inc(v_i_1492_);
lean_inc(v_fvarId_1491_);
v_isSharedCheck_1577_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1577_ == 0)
{
lean_object* v_unused_1578_; lean_object* v_unused_1579_; lean_object* v_unused_1580_; lean_object* v_unused_1581_; lean_object* v_unused_1582_; lean_object* v_unused_1583_; 
v_unused_1578_ = lean_ctor_get(v_c_1179_, 5);
lean_dec(v_unused_1578_);
v_unused_1579_ = lean_ctor_get(v_c_1179_, 4);
lean_dec(v_unused_1579_);
v_unused_1580_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1580_);
v_unused_1581_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1581_);
v_unused_1582_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1582_);
v_unused_1583_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1583_);
v___x_1572_ = v_c_1179_;
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
else
{
lean_dec(v_c_1179_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
if (v_isShared_1573_ == 0)
{
lean_ctor_set(v___x_1572_, 5, v_fst_1510_);
v___x_1575_ = v___x_1572_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_fvarId_1491_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_i_1492_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v_offset_1493_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v_y_1494_);
lean_ctor_set(v_reuseFailAlloc_1576_, 4, v_ty_1495_);
lean_ctor_set(v_reuseFailAlloc_1576_, 5, v_fst_1510_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
v___y_1517_ = v___x_1575_;
goto v___jp_1516_;
}
}
}
else
{
lean_dec(v_fst_1510_);
v___y_1517_ = v_c_1179_;
goto v___jp_1516_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1516_:
{
lean_object* v___x_1519_; 
if (v_isShared_1513_ == 0)
{
lean_ctor_set(v___x_1512_, 0, v___y_1517_);
v___x_1519_ = v___x_1512_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___y_1517_);
lean_ctor_set(v_reuseFailAlloc_1521_, 1, v_snd_1508_);
v___x_1519_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
uint8_t v_tag_1520_; 
v_tag_1520_ = 0;
struct lean_results_1 _res = {v___x_1519_, v_tag_1520_};
return _res;
}
}
v___jp_1522_:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; uint8_t v_tag_1526_; 
v___x_1524_ = lean_box(v___x_1500_);
v___x_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___y_1523_);
lean_ctor_set(v___x_1525_, 1, v___x_1524_);
v_tag_1526_ = 0;
struct lean_results_1 _res = {v___x_1525_, v_tag_1526_};
return _res;
}
}
else
{
uint8_t v_tag_1584_; 
lean_del_object(v___x_1512_);
lean_dec(v_fst_1510_);
lean_dec(v_snd_1508_);
lean_dec_ref_known(v_c_1179_, 6);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_tag_1584_ = 1;
struct lean_results_1 _res = {v___y_1514_, v_tag_1584_};
return _res;
}
}
}
else
{
lean_object* v_fst_1587_; size_t v___x_1588_; size_t v___x_1589_; uint8_t v___x_1590_; 
lean_dec_ref(v_instr_1498_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_fst_1587_ = lean_ctor_get(v___y_1501_, 0);
lean_inc(v_fst_1587_);
lean_dec(v___y_1501_);
v___x_1588_ = lean_ptr_addr(v_k_1496_);
v___x_1589_ = lean_ptr_addr(v_fst_1587_);
v___x_1590_ = lean_usize_dec_eq(v___x_1588_, v___x_1589_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1597_; 
lean_inc_ref(v_ty_1495_);
lean_inc(v_y_1494_);
lean_inc(v_offset_1493_);
lean_inc(v_i_1492_);
lean_inc(v_fvarId_1491_);
v_isSharedCheck_1597_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1597_ == 0)
{
lean_object* v_unused_1598_; lean_object* v_unused_1599_; lean_object* v_unused_1600_; lean_object* v_unused_1601_; lean_object* v_unused_1602_; lean_object* v_unused_1603_; 
v_unused_1598_ = lean_ctor_get(v_c_1179_, 5);
lean_dec(v_unused_1598_);
v_unused_1599_ = lean_ctor_get(v_c_1179_, 4);
lean_dec(v_unused_1599_);
v_unused_1600_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1600_);
v_unused_1601_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1601_);
v_unused_1602_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1602_);
v_unused_1603_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1603_);
v___x_1592_ = v_c_1179_;
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
else
{
lean_dec(v_c_1179_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v___x_1595_; 
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 5, v_fst_1587_);
v___x_1595_ = v___x_1592_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_fvarId_1491_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v_i_1492_);
lean_ctor_set(v_reuseFailAlloc_1596_, 2, v_offset_1493_);
lean_ctor_set(v_reuseFailAlloc_1596_, 3, v_y_1494_);
lean_ctor_set(v_reuseFailAlloc_1596_, 4, v_ty_1495_);
lean_ctor_set(v_reuseFailAlloc_1596_, 5, v_fst_1587_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
v___y_1504_ = v___x_1595_;
goto v___jp_1503_;
}
}
}
else
{
lean_dec(v_fst_1587_);
v___y_1504_ = v_c_1179_;
goto v___jp_1503_;
}
}
v___jp_1503_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; uint8_t v_tag_1507_; 
v___x_1505_ = lean_box(v___x_1500_);
v___x_1506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1506_, 0, v___y_1504_);
lean_ctor_set(v___x_1506_, 1, v___x_1505_);
v_tag_1507_ = 0;
struct lean_results_1 _res = {v___x_1506_, v_tag_1507_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1498_);
lean_dec_ref_known(v_c_1179_, 6);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
struct lean_results_1 _res = {v___y_1501_, v___y_1502_};
return _res;
}
}
else
{
lean_object* v___x_1604_; lean_object* v___x_1605_; uint8_t v_tag_1606_; 
lean_dec_ref(v_instr_1498_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1604_ = lean_box(v___x_1500_);
v___x_1605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1605_, 0, v_c_1179_);
lean_ctor_set(v___x_1605_, 1, v___x_1604_);
v_tag_1606_ = 0;
struct lean_results_1 _res = {v___x_1605_, v_tag_1606_};
return _res;
}
}
case 14:
{
lean_object* v_results_1607_; lean_object* v_fn_1608_; lean_object* v_args_1609_; lean_object* v_k_1610_; uint8_t v___x_1611_; lean_object* v_instr_1612_; uint8_t v___x_1613_; uint8_t v___x_1614_; 
v_results_1607_ = lean_ctor_get(v_c_1179_, 0);
v_fn_1608_ = lean_ctor_get(v_c_1179_, 1);
v_args_1609_ = lean_ctor_get(v_c_1179_, 2);
v_k_1610_ = lean_ctor_get(v_c_1179_, 3);
v___x_1611_ = 1;
v_instr_1612_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1611_, v_c_1179_);
lean_inc(v_x_1177_);
v___x_1613_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1612_, v_x_1177_);
v___x_1614_ = 1;
if (v___x_1613_ == 0)
{
lean_object* v___y_1615_; uint8_t v___y_1616_; 
lean_inc_ref(v_k_1610_);
lean_inc_ref(v_info_1178_);
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1177_, v_info_1178_, v_k_1610_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1615_ = _res.v0;
v___y_1616_ = _res.v1;
}
if (v___y_1616_ == 0)
{
lean_object* v___y_1618_; lean_object* v_snd_1622_; uint8_t v___x_1623_; 
v_snd_1622_ = lean_ctor_get(v___y_1615_, 1);
v___x_1623_ = lean_unbox(v_snd_1622_);
if (v___x_1623_ == 0)
{
lean_object* v_fst_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1693_; 
lean_inc(v_snd_1622_);
v_fst_1624_ = lean_ctor_get(v___y_1615_, 0);
v_isSharedCheck_1693_ = !lean_is_exclusive(v___y_1615_);
if (v_isSharedCheck_1693_ == 0)
{
lean_object* v_unused_1694_; 
v_unused_1694_ = lean_ctor_get(v___y_1615_, 1);
lean_dec(v_unused_1694_);
v___x_1626_ = v___y_1615_;
v_isShared_1627_ = v_isSharedCheck_1693_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_fst_1624_);
lean_dec(v___y_1615_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1693_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___y_1628_; uint8_t v___y_1629_; 
lean_inc(v_x_1177_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1612_, v_x_1177_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1628_ = _res.v0;
v___y_1629_ = _res.v1;
}
if (v___y_1629_ == 0)
{
lean_object* v___y_1631_; lean_object* v___y_1637_; uint8_t v___x_1641_; 
v___x_1641_ = lean_unbox(v___y_1628_);
lean_dec(v___y_1628_);
switch(v___x_1641_)
{
case 0:
{
size_t v___x_1642_; size_t v___x_1643_; uint8_t v___x_1644_; 
lean_del_object(v___x_1626_);
lean_dec(v_snd_1622_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1642_ = lean_ptr_addr(v_k_1610_);
v___x_1643_ = lean_ptr_addr(v_fst_1624_);
v___x_1644_ = lean_usize_dec_eq(v___x_1642_, v___x_1643_);
if (v___x_1644_ == 0)
{
lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1651_; 
lean_inc_ref(v_args_1609_);
lean_inc(v_fn_1608_);
lean_inc_ref(v_results_1607_);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1651_ == 0)
{
lean_object* v_unused_1652_; lean_object* v_unused_1653_; lean_object* v_unused_1654_; lean_object* v_unused_1655_; 
v_unused_1652_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1652_);
v_unused_1653_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1653_);
v_unused_1654_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1654_);
v_unused_1655_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1655_);
v___x_1646_ = v_c_1179_;
v_isShared_1647_ = v_isSharedCheck_1651_;
goto v_resetjp_1645_;
}
else
{
lean_dec(v_c_1179_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1651_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___x_1649_; 
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 3, v_fst_1624_);
v___x_1649_ = v___x_1646_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v_results_1607_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_fn_1608_);
lean_ctor_set(v_reuseFailAlloc_1650_, 2, v_args_1609_);
lean_ctor_set(v_reuseFailAlloc_1650_, 3, v_fst_1624_);
v___x_1649_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
v___y_1637_ = v___x_1649_;
goto v___jp_1636_;
}
}
}
else
{
lean_dec(v_fst_1624_);
v___y_1637_ = v_c_1179_;
goto v___jp_1636_;
}
}
case 1:
{
lean_object* v___y_1656_; uint8_t v___y_1657_; 
lean_del_object(v___x_1626_);
lean_dec(v_snd_1622_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1177_, v_info_1178_, v_fst_1624_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1656_ = _res.v0;
v___y_1657_ = _res.v1;
}
lean_dec_ref(v_info_1178_);
if (v___y_1657_ == 0)
{
lean_object* v___y_1659_; size_t v___x_1663_; size_t v___x_1664_; uint8_t v___x_1665_; 
v___x_1663_ = lean_ptr_addr(v_k_1610_);
v___x_1664_ = lean_ptr_addr(v___y_1656_);
v___x_1665_ = lean_usize_dec_eq(v___x_1663_, v___x_1664_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1672_; 
lean_inc_ref(v_args_1609_);
lean_inc(v_fn_1608_);
lean_inc_ref(v_results_1607_);
v_isSharedCheck_1672_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1672_ == 0)
{
lean_object* v_unused_1673_; lean_object* v_unused_1674_; lean_object* v_unused_1675_; lean_object* v_unused_1676_; 
v_unused_1673_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1673_);
v_unused_1674_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1674_);
v_unused_1675_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1675_);
v_unused_1676_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1676_);
v___x_1667_ = v_c_1179_;
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
else
{
lean_dec(v_c_1179_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1670_; 
if (v_isShared_1668_ == 0)
{
lean_ctor_set(v___x_1667_, 3, v___y_1656_);
v___x_1670_ = v___x_1667_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_results_1607_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_fn_1608_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_args_1609_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v___y_1656_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
v___y_1659_ = v___x_1670_;
goto v___jp_1658_;
}
}
}
else
{
lean_dec(v___y_1656_);
v___y_1659_ = v_c_1179_;
goto v___jp_1658_;
}
v___jp_1658_:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v_tag_1662_; 
v___x_1660_ = lean_box(v___x_1614_);
v___x_1661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1661_, 0, v___y_1659_);
lean_ctor_set(v___x_1661_, 1, v___x_1660_);
v_tag_1662_ = 0;
struct lean_results_1 _res = {v___x_1661_, v_tag_1662_};
return _res;
}
}
else
{
uint8_t v_tag_1677_; 
lean_dec_ref_known(v_c_1179_, 4);
v_tag_1677_ = 1;
struct lean_results_1 _res = {v___y_1656_, v_tag_1677_};
return _res;
}
}
case 2:
{
size_t v___x_1678_; size_t v___x_1679_; uint8_t v___x_1680_; 
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1678_ = lean_ptr_addr(v_k_1610_);
v___x_1679_ = lean_ptr_addr(v_fst_1624_);
v___x_1680_ = lean_usize_dec_eq(v___x_1678_, v___x_1679_);
if (v___x_1680_ == 0)
{
lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1687_; 
lean_inc_ref(v_args_1609_);
lean_inc(v_fn_1608_);
lean_inc_ref(v_results_1607_);
v_isSharedCheck_1687_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1687_ == 0)
{
lean_object* v_unused_1688_; lean_object* v_unused_1689_; lean_object* v_unused_1690_; lean_object* v_unused_1691_; 
v_unused_1688_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1688_);
v_unused_1689_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1689_);
v_unused_1690_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1690_);
v_unused_1691_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1691_);
v___x_1682_ = v_c_1179_;
v_isShared_1683_ = v_isSharedCheck_1687_;
goto v_resetjp_1681_;
}
else
{
lean_dec(v_c_1179_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1687_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___x_1685_; 
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 3, v_fst_1624_);
v___x_1685_ = v___x_1682_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v_results_1607_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v_fn_1608_);
lean_ctor_set(v_reuseFailAlloc_1686_, 2, v_args_1609_);
lean_ctor_set(v_reuseFailAlloc_1686_, 3, v_fst_1624_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
v___y_1631_ = v___x_1685_;
goto v___jp_1630_;
}
}
}
else
{
lean_dec(v_fst_1624_);
v___y_1631_ = v_c_1179_;
goto v___jp_1630_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1630_:
{
lean_object* v___x_1633_; 
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 0, v___y_1631_);
v___x_1633_ = v___x_1626_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___y_1631_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_snd_1622_);
v___x_1633_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
uint8_t v_tag_1634_; 
v_tag_1634_ = 0;
struct lean_results_1 _res = {v___x_1633_, v_tag_1634_};
return _res;
}
}
v___jp_1636_:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; uint8_t v_tag_1640_; 
v___x_1638_ = lean_box(v___x_1614_);
v___x_1639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___y_1637_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
v_tag_1640_ = 0;
struct lean_results_1 _res = {v___x_1639_, v_tag_1640_};
return _res;
}
}
else
{
uint8_t v_tag_1692_; 
lean_del_object(v___x_1626_);
lean_dec(v_fst_1624_);
lean_dec(v_snd_1622_);
lean_dec_ref_known(v_c_1179_, 4);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_tag_1692_ = 1;
struct lean_results_1 _res = {v___y_1628_, v_tag_1692_};
return _res;
}
}
}
else
{
lean_object* v_fst_1695_; size_t v___x_1696_; size_t v___x_1697_; uint8_t v___x_1698_; 
lean_dec_ref(v_instr_1612_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v_fst_1695_ = lean_ctor_get(v___y_1615_, 0);
lean_inc(v_fst_1695_);
lean_dec(v___y_1615_);
v___x_1696_ = lean_ptr_addr(v_k_1610_);
v___x_1697_ = lean_ptr_addr(v_fst_1695_);
v___x_1698_ = lean_usize_dec_eq(v___x_1696_, v___x_1697_);
if (v___x_1698_ == 0)
{
lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1705_; 
lean_inc_ref(v_args_1609_);
lean_inc(v_fn_1608_);
lean_inc_ref(v_results_1607_);
v_isSharedCheck_1705_ = !lean_is_exclusive(v_c_1179_);
if (v_isSharedCheck_1705_ == 0)
{
lean_object* v_unused_1706_; lean_object* v_unused_1707_; lean_object* v_unused_1708_; lean_object* v_unused_1709_; 
v_unused_1706_ = lean_ctor_get(v_c_1179_, 3);
lean_dec(v_unused_1706_);
v_unused_1707_ = lean_ctor_get(v_c_1179_, 2);
lean_dec(v_unused_1707_);
v_unused_1708_ = lean_ctor_get(v_c_1179_, 1);
lean_dec(v_unused_1708_);
v_unused_1709_ = lean_ctor_get(v_c_1179_, 0);
lean_dec(v_unused_1709_);
v___x_1700_ = v_c_1179_;
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
else
{
lean_dec(v_c_1179_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1703_; 
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 3, v_fst_1695_);
v___x_1703_ = v___x_1700_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_results_1607_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v_fn_1608_);
lean_ctor_set(v_reuseFailAlloc_1704_, 2, v_args_1609_);
lean_ctor_set(v_reuseFailAlloc_1704_, 3, v_fst_1695_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
v___y_1618_ = v___x_1703_;
goto v___jp_1617_;
}
}
}
else
{
lean_dec(v_fst_1695_);
v___y_1618_ = v_c_1179_;
goto v___jp_1617_;
}
}
v___jp_1617_:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; uint8_t v_tag_1621_; 
v___x_1619_ = lean_box(v___x_1614_);
v___x_1620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___y_1618_);
lean_ctor_set(v___x_1620_, 1, v___x_1619_);
v_tag_1621_ = 0;
struct lean_results_1 _res = {v___x_1620_, v_tag_1621_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1612_);
lean_dec_ref_known(v_c_1179_, 4);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
struct lean_results_1 _res = {v___y_1615_, v___y_1616_};
return _res;
}
}
else
{
lean_object* v___x_1710_; lean_object* v___x_1711_; uint8_t v_tag_1712_; 
lean_dec_ref(v_instr_1612_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1710_ = lean_box(v___x_1614_);
v___x_1711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1711_, 0, v_c_1179_);
lean_ctor_set(v___x_1711_, 1, v___x_1710_);
v_tag_1712_ = 0;
struct lean_results_1 _res = {v___x_1711_, v_tag_1712_};
return _res;
}
}
case 15:
{
lean_object* v___y_1713_; uint8_t v___y_1714_; 
lean_dec_ref(v_info_1178_);
lean_inc_ref(v_c_1179_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1179_, v_x_1177_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
v___y_1713_ = _res.v0;
v___y_1714_ = _res.v1;
}
if (v___y_1714_ == 0)
{
lean_object* v___x_1715_; uint8_t v_tag_1716_; 
v___x_1715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1715_, 0, v_c_1179_);
lean_ctor_set(v___x_1715_, 1, v___y_1713_);
v_tag_1716_ = 0;
struct lean_results_1 _res = {v___x_1715_, v_tag_1716_};
return _res;
}
else
{
uint8_t v_tag_1717_; 
lean_dec_ref_known(v_c_1179_, 1);
v_tag_1717_ = 1;
struct lean_results_1 _res = {v___y_1713_, v_tag_1717_};
return _res;
}
}
default: 
{
lean_object* v___x_1718_; 
lean_dec_ref(v_c_1179_);
lean_dec_ref(v_info_1178_);
lean_dec(v_x_1177_);
v___x_1718_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v___x_1718_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(lean_object* v_x_1721_, lean_object* v_info_1722_, lean_object* v_c_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_){
_start:
{
lean_object* v___y_1730_; uint8_t v___y_1731_; 
lean_inc_ref(v_info_1722_);
lean_inc(v_x_1721_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1721_, v_info_1722_, v_c_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v_snd_1732_; uint8_t v___x_1733_; 
v_snd_1732_ = lean_ctor_get(v___y_1730_, 1);
v___x_1733_ = lean_unbox(v_snd_1732_);
if (v___x_1733_ == 0)
{
lean_object* v_fst_1734_; lean_object* v___y_1735_; uint8_t v___y_1736_; 
v_fst_1734_ = lean_ctor_get(v___y_1730_, 0);
lean_inc(v_fst_1734_);
lean_dec(v___y_1730_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1721_, v_info_1722_, v_fst_1734_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_);
v___y_1735_ = _res.v0;
v___y_1736_ = _res.v1;
}
lean_dec_ref(v_info_1722_);
struct lean_results_1 _res = {v___y_1735_, v___y_1736_};
return _res;
}
else
{
lean_object* v_fst_1737_; uint8_t v_tag_1738_; 
lean_dec_ref(v_info_1722_);
lean_dec(v_x_1721_);
v_fst_1737_ = lean_ctor_get(v___y_1730_, 0);
lean_inc(v_fst_1737_);
lean_dec(v___y_1730_);
v_tag_1738_ = 0;
struct lean_results_1 _res = {v_fst_1737_, v_tag_1738_};
return _res;
}
}
else
{
uint8_t v_tag_1739_; 
lean_dec_ref(v_info_1722_);
lean_dec(v_x_1721_);
v_tag_1739_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1739_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1___boxed(lean_object* v_x_1740_, lean_object* v_info_1741_, lean_object* v_i_1742_, lean_object* v_as_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_res_1750_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(v_x_1740_, v_info_1741_, v_i_1742_, v_as_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
v_res_1750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1750_, 0, _res.v0);
}
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec_ref(v___y_1744_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___boxed(lean_object* v_x_1751_, lean_object* v_info_1752_, lean_object* v_c_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_){
_start:
{
lean_object* v_res_1760_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1751_, v_info_1752_, v_c_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_);
v_res_1760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1760_, 0, _res.v0);
}
lean_dec(v_a_1758_);
lean_dec_ref(v_a_1757_);
lean_dec(v_a_1756_);
lean_dec_ref(v_a_1755_);
lean_dec_ref(v_a_1754_);
return v_res_1760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(uint8_t v_pu_1761_, lean_object* v_alt_1762_, lean_object* v_f_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_alt_1762_, v_f_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___boxed(lean_object* v_pu_1772_, lean_object* v_alt_1773_, lean_object* v_f_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
uint8_t v_pu_boxed_1781_; lean_object* v_res_1782_; 
v_pu_boxed_1781_ = lean_unbox(v_pu_1772_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(v_pu_boxed_1781_, v_alt_1773_, v_f_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_);
v_res_1782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1782_, 0, _res.v0);
}
lean_dec(v___y_1779_);
lean_dec_ref(v___y_1778_);
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec_ref(v___y_1775_);
return v_res_1782_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(lean_object* v_msg_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v_toApplicative_1792_; lean_object* v___x_1794_; uint8_t v_isShared_1795_; uint8_t v_isSharedCheck_1826_; 
v___x_1790_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_1791_ = l_StateRefT_x27_instMonad___redArg(v___x_1790_);
v_toApplicative_1792_ = lean_ctor_get(v___x_1791_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1791_);
if (v_isSharedCheck_1826_ == 0)
{
lean_object* v_unused_1827_; 
v_unused_1827_ = lean_ctor_get(v___x_1791_, 1);
lean_dec(v_unused_1827_);
v___x_1794_ = v___x_1791_;
v_isShared_1795_ = v_isSharedCheck_1826_;
goto v_resetjp_1793_;
}
else
{
lean_inc(v_toApplicative_1792_);
lean_dec(v___x_1791_);
v___x_1794_ = lean_box(0);
v_isShared_1795_ = v_isSharedCheck_1826_;
goto v_resetjp_1793_;
}
v_resetjp_1793_:
{
lean_object* v_toFunctor_1796_; lean_object* v_toSeq_1797_; lean_object* v_toSeqLeft_1798_; lean_object* v_toSeqRight_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1824_; 
v_toFunctor_1796_ = lean_ctor_get(v_toApplicative_1792_, 0);
v_toSeq_1797_ = lean_ctor_get(v_toApplicative_1792_, 2);
v_toSeqLeft_1798_ = lean_ctor_get(v_toApplicative_1792_, 3);
v_toSeqRight_1799_ = lean_ctor_get(v_toApplicative_1792_, 4);
v_isSharedCheck_1824_ = !lean_is_exclusive(v_toApplicative_1792_);
if (v_isSharedCheck_1824_ == 0)
{
lean_object* v_unused_1825_; 
v_unused_1825_ = lean_ctor_get(v_toApplicative_1792_, 1);
lean_dec(v_unused_1825_);
v___x_1801_ = v_toApplicative_1792_;
v_isShared_1802_ = v_isSharedCheck_1824_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_toSeqRight_1799_);
lean_inc(v_toSeqLeft_1798_);
lean_inc(v_toSeq_1797_);
lean_inc(v_toFunctor_1796_);
lean_dec(v_toApplicative_1792_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1824_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___f_1803_; lean_object* v___f_1804_; lean_object* v___f_1805_; lean_object* v___f_1806_; lean_object* v___x_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___f_1810_; lean_object* v___x_1812_; 
v___f_1803_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_1804_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_1796_);
v___f_1805_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1805_, 0, v_toFunctor_1796_);
v___f_1806_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1806_, 0, v_toFunctor_1796_);
v___x_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1807_, 0, v___f_1805_);
lean_ctor_set(v___x_1807_, 1, v___f_1806_);
v___f_1808_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1808_, 0, v_toSeqRight_1799_);
v___f_1809_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1809_, 0, v_toSeqLeft_1798_);
v___f_1810_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1810_, 0, v_toSeq_1797_);
if (v_isShared_1802_ == 0)
{
lean_ctor_set(v___x_1801_, 4, v___f_1808_);
lean_ctor_set(v___x_1801_, 3, v___f_1809_);
lean_ctor_set(v___x_1801_, 2, v___f_1810_);
lean_ctor_set(v___x_1801_, 1, v___f_1803_);
lean_ctor_set(v___x_1801_, 0, v___x_1807_);
v___x_1812_ = v___x_1801_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v___x_1807_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v___f_1803_);
lean_ctor_set(v_reuseFailAlloc_1823_, 2, v___f_1810_);
lean_ctor_set(v_reuseFailAlloc_1823_, 3, v___f_1809_);
lean_ctor_set(v_reuseFailAlloc_1823_, 4, v___f_1808_);
v___x_1812_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
lean_object* v___x_1814_; 
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 1, v___f_1804_);
lean_ctor_set(v___x_1794_, 0, v___x_1812_);
v___x_1814_ = v___x_1794_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v___x_1812_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v___f_1804_);
v___x_1814_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___f_1819_; lean_object* v___x_4375__overap_1820_; lean_object* v___x_1821_; 
v___x_1815_ = l_StateRefT_x27_instMonad___redArg(v___x_1814_);
v___x_1816_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_1817_ = l_instInhabitedOfMonad___redArg(v___x_1815_, v___x_1816_);
v___f_1818_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1818_, 0, v___x_1817_);
v___f_1819_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1819_, 0, v___f_1818_);
v___x_4375__overap_1820_ = lean_panic_fn_borrowed(v___f_1819_, v_msg_1783_);
lean_dec_ref(v___f_1819_);
lean_inc(v___y_1788_);
lean_inc_ref(v___y_1787_);
lean_inc(v___y_1786_);
lean_inc_ref(v___y_1785_);
lean_inc_ref(v___y_1784_);
v___x_1821_ = lean_apply_6(v___x_4375__overap_1820_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1821_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1821_);
lean_dec_ref(v___x_1821_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4___boxed(lean_object* v_msg_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_){
_start:
{
lean_object* v_res_1835_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(v_msg_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v_res_1835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1835_, 0, _res.v0);
}
lean_dec(v___y_1833_);
lean_dec_ref(v___y_1832_);
lean_dec(v___y_1831_);
lean_dec_ref(v___y_1830_);
lean_dec_ref(v___y_1829_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(lean_object* v_a_1836_, lean_object* v_fallback_1837_, lean_object* v_x_1838_){
_start:
{
if (!lean_is_scalar(v_x_1838_))
{
lean_object* v_key_1839_; lean_object* v_value_1840_; lean_object* v_tail_1841_; uint8_t v___x_1842_; 
v_key_1839_ = lean_ctor_get(v_x_1838_, 0);
v_value_1840_ = lean_ctor_get(v_x_1838_, 1);
v_tail_1841_ = lean_ctor_get(v_x_1838_, 2);
v___x_1842_ = l_Lean_instBEqFVarId_beq(v_key_1839_, v_a_1836_);
if (v___x_1842_ == 0)
{
v_x_1838_ = v_tail_1841_;
goto _start;
}
else
{
lean_inc(v_value_1840_);
return v_value_1840_;
}
}
else
{
lean_inc(v_fallback_1837_);
return v_fallback_1837_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg___boxed(lean_object* v_a_1844_, lean_object* v_fallback_1845_, lean_object* v_x_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_1844_, v_fallback_1845_, v_x_1846_);
lean_dec(v_x_1846_);
lean_dec(v_fallback_1845_);
lean_dec(v_a_1844_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(lean_object* v_m_1848_, lean_object* v_a_1849_, lean_object* v_fallback_1850_){
_start:
{
lean_object* v_buckets_1851_; lean_object* v___x_1852_; uint64_t v___x_1853_; uint64_t v___x_1854_; uint64_t v___x_1855_; uint64_t v_fold_1856_; uint64_t v___x_1857_; uint64_t v___x_1858_; uint64_t v___x_1859_; size_t v___x_1860_; size_t v___x_1861_; size_t v___x_1862_; size_t v___x_1863_; size_t v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v_buckets_1851_ = lean_ctor_get(v_m_1848_, 1);
v___x_1852_ = lean_array_get_size(v_buckets_1851_);
v___x_1853_ = l_Lean_instHashableFVarId_hash(v_a_1849_);
v___x_1854_ = 32ULL;
v___x_1855_ = lean_uint64_shift_right(v___x_1853_, v___x_1854_);
v_fold_1856_ = lean_uint64_xor(v___x_1853_, v___x_1855_);
v___x_1857_ = 16ULL;
v___x_1858_ = lean_uint64_shift_right(v_fold_1856_, v___x_1857_);
v___x_1859_ = lean_uint64_xor(v_fold_1856_, v___x_1858_);
v___x_1860_ = lean_uint64_to_usize(v___x_1859_);
v___x_1861_ = lean_usize_of_nat(v___x_1852_);
v___x_1862_ = ((size_t)1ULL);
v___x_1863_ = lean_usize_sub(v___x_1861_, v___x_1862_);
v___x_1864_ = lean_usize_land(v___x_1860_, v___x_1863_);
v___x_1865_ = lean_array_uget_borrowed(v_buckets_1851_, v___x_1864_);
v___x_1866_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_1849_, v_fallback_1850_, v___x_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg___boxed(lean_object* v_m_1867_, lean_object* v_a_1868_, lean_object* v_fallback_1869_){
_start:
{
lean_object* v_res_1870_; 
v_res_1870_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_m_1867_, v_a_1868_, v_fallback_1869_);
lean_dec(v_fallback_1869_);
lean_dec(v_a_1868_);
lean_dec_ref(v_m_1867_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_x_1871_, lean_object* v_x_1872_, lean_object* v_x_1873_, lean_object* v_x_1874_){
_start:
{
lean_object* v_ks_1875_; lean_object* v_vs_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1900_; 
v_ks_1875_ = lean_ctor_get(v_x_1871_, 0);
v_vs_1876_ = lean_ctor_get(v_x_1871_, 1);
v_isSharedCheck_1900_ = !lean_is_exclusive(v_x_1871_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1878_ = v_x_1871_;
v_isShared_1879_ = v_isSharedCheck_1900_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_vs_1876_);
lean_inc(v_ks_1875_);
lean_dec(v_x_1871_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1900_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1880_; uint8_t v___x_1881_; 
v___x_1880_ = lean_array_get_size(v_ks_1875_);
v___x_1881_ = lean_nat_dec_lt(v_x_1872_, v___x_1880_);
if (v___x_1881_ == 0)
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1885_; 
lean_dec(v_x_1872_);
v___x_1882_ = lean_array_push(v_ks_1875_, v_x_1873_);
v___x_1883_ = lean_array_push(v_vs_1876_, v_x_1874_);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v___x_1883_);
lean_ctor_set(v___x_1878_, 0, v___x_1882_);
v___x_1885_ = v___x_1878_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1886_; 
v_reuseFailAlloc_1886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1886_, 0, v___x_1882_);
lean_ctor_set(v_reuseFailAlloc_1886_, 1, v___x_1883_);
v___x_1885_ = v_reuseFailAlloc_1886_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
return v___x_1885_;
}
}
else
{
lean_object* v_k_x27_1887_; uint8_t v___x_1888_; 
v_k_x27_1887_ = lean_array_fget_borrowed(v_ks_1875_, v_x_1872_);
v___x_1888_ = l_Lean_instBEqFVarId_beq(v_x_1873_, v_k_x27_1887_);
if (v___x_1888_ == 0)
{
lean_object* v___x_1890_; 
if (v_isShared_1879_ == 0)
{
v___x_1890_ = v___x_1878_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v_ks_1875_);
lean_ctor_set(v_reuseFailAlloc_1894_, 1, v_vs_1876_);
v___x_1890_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1891_ = lean_unsigned_to_nat(1u);
v___x_1892_ = lean_nat_add(v_x_1872_, v___x_1891_);
lean_dec(v_x_1872_);
v_x_1871_ = v___x_1890_;
v_x_1872_ = v___x_1892_;
goto _start;
}
}
else
{
lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1898_; 
v___x_1895_ = lean_array_fset(v_ks_1875_, v_x_1872_, v_x_1873_);
v___x_1896_ = lean_array_fset(v_vs_1876_, v_x_1872_, v_x_1874_);
lean_dec(v_x_1872_);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v___x_1896_);
lean_ctor_set(v___x_1878_, 0, v___x_1895_);
v___x_1898_ = v___x_1878_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1895_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v___x_1896_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(lean_object* v_n_1901_, lean_object* v_k_1902_, lean_object* v_v_1903_){
_start:
{
lean_object* v___x_1904_; lean_object* v___x_1905_; 
v___x_1904_ = lean_unsigned_to_nat(0u);
v___x_1905_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(v_n_1901_, v___x_1904_, v_k_1902_, v_v_1903_);
return v___x_1905_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(lean_object* v_x_1907_, size_t v_x_1908_, size_t v_x_1909_, lean_object* v_x_1910_, lean_object* v_x_1911_){
_start:
{
if (lean_ptr_tag(v_x_1907_) == 0)
{
lean_object* v_es_1912_; size_t v___x_1913_; size_t v___x_1914_; lean_object* v_j_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
v_es_1912_ = lean_ctor_get(v_x_1907_, 0);
v___x_1913_ = ((size_t)31ULL);
v___x_1914_ = lean_usize_land(v_x_1908_, v___x_1913_);
v_j_1915_ = lean_usize_to_nat(v___x_1914_);
v___x_1916_ = lean_array_get_size(v_es_1912_);
v___x_1917_ = lean_nat_dec_lt(v_j_1915_, v___x_1916_);
if (v___x_1917_ == 0)
{
lean_dec(v_j_1915_);
lean_dec(v_x_1911_);
lean_dec(v_x_1910_);
return v_x_1907_;
}
else
{
lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1957_; 
lean_inc_ref(v_es_1912_);
v_isSharedCheck_1957_ = !lean_is_exclusive(v_x_1907_);
if (v_isSharedCheck_1957_ == 0)
{
lean_object* v_unused_1958_; 
v_unused_1958_ = lean_ctor_get(v_x_1907_, 0);
lean_dec(v_unused_1958_);
v___x_1919_ = v_x_1907_;
v_isShared_1920_ = v_isSharedCheck_1957_;
goto v_resetjp_1918_;
}
else
{
lean_dec(v_x_1907_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1957_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v_xs_1921_; lean_object* v_v_1922_; lean_object* v___x_1923_; lean_object* v_xs_x27_1924_; lean_object* v___y_1926_; 
v_xs_1921_ = lean_ensure_exclusive_array(v_es_1912_);
v_v_1922_ = lean_array_fget_borrowed(v_xs_1921_, v_j_1915_);
v___x_1923_ = lean_box(0);
v_xs_x27_1924_ = lean_array_fset_exclusive_no_dec(v_xs_1921_, v_j_1915_, v___x_1923_);
switch(lean_obj_tag(v_v_1922_))
{
case 0:
{
lean_object* v_key_1931_; lean_object* v_val_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1942_; 
v_key_1931_ = lean_ctor_get(v_v_1922_, 0);
v_val_1932_ = lean_ctor_get(v_v_1922_, 1);
v_isSharedCheck_1942_ = !lean_is_exclusive(v_v_1922_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1934_ = v_v_1922_;
v_isShared_1935_ = v_isSharedCheck_1942_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_val_1932_);
lean_inc(v_key_1931_);
lean_dec(v_v_1922_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1942_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
uint8_t v___x_1936_; 
v___x_1936_ = l_Lean_instBEqFVarId_beq(v_x_1910_, v_key_1931_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
lean_del_object(v___x_1934_);
v___x_1937_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1931_, v_val_1932_, v_x_1910_, v_x_1911_);
v___x_1938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1937_);
v___y_1926_ = v___x_1938_;
goto v___jp_1925_;
}
else
{
lean_object* v___x_1940_; 
lean_dec(v_val_1932_);
lean_dec(v_key_1931_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 1, v_x_1911_);
lean_ctor_set(v___x_1934_, 0, v_x_1910_);
v___x_1940_ = v___x_1934_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v_x_1910_);
lean_ctor_set(v_reuseFailAlloc_1941_, 1, v_x_1911_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
v___y_1926_ = v___x_1940_;
goto v___jp_1925_;
}
}
}
}
case 1:
{
lean_object* v_node_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1955_; 
v_node_1943_ = lean_ctor_get(v_v_1922_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_v_1922_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1945_ = v_v_1922_;
v_isShared_1946_ = v_isSharedCheck_1955_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_node_1943_);
lean_dec(v_v_1922_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1955_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
size_t v___x_1947_; size_t v___x_1948_; size_t v___x_1949_; size_t v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1953_; 
v___x_1947_ = ((size_t)5ULL);
v___x_1948_ = lean_usize_shift_right(v_x_1908_, v___x_1947_);
v___x_1949_ = ((size_t)1ULL);
v___x_1950_ = lean_usize_add(v_x_1909_, v___x_1949_);
v___x_1951_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_node_1943_, v___x_1948_, v___x_1950_, v_x_1910_, v_x_1911_);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 0, v___x_1951_);
v___x_1953_ = v___x_1945_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
v___y_1926_ = v___x_1953_;
goto v___jp_1925_;
}
}
}
case 2:
{
lean_object* v___x_1956_; 
v___x_1956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1956_, 0, v_x_1910_);
lean_ctor_set(v___x_1956_, 1, v_x_1911_);
v___y_1926_ = v___x_1956_;
goto v___jp_1925_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1925_:
{
lean_object* v___x_1927_; lean_object* v___x_1929_; 
v___x_1927_ = lean_array_fset(v_xs_x27_1924_, v_j_1915_, v___y_1926_);
lean_dec(v_j_1915_);
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 0, v___x_1927_);
v___x_1929_ = v___x_1919_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v___x_1927_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
return v___x_1929_;
}
}
}
}
}
else
{
lean_object* v_ks_1959_; lean_object* v_vs_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1978_; 
v_ks_1959_ = lean_ctor_get(v_x_1907_, 0);
v_vs_1960_ = lean_ctor_get(v_x_1907_, 1);
v_isSharedCheck_1978_ = !lean_is_exclusive(v_x_1907_);
if (v_isSharedCheck_1978_ == 0)
{
v___x_1962_ = v_x_1907_;
v_isShared_1963_ = v_isSharedCheck_1978_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_vs_1960_);
lean_inc(v_ks_1959_);
lean_dec(v_x_1907_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1978_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v___x_1965_; 
if (v_isShared_1963_ == 0)
{
v___x_1965_ = v___x_1962_;
goto v_reusejp_1964_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v_ks_1959_);
lean_ctor_set(v_reuseFailAlloc_1977_, 1, v_vs_1960_);
v___x_1965_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1964_;
}
v_reusejp_1964_:
{
lean_object* v_newNode_1966_; size_t v___x_1967_; uint8_t v___x_1968_; 
v_newNode_1966_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(v___x_1965_, v_x_1910_, v_x_1911_);
v___x_1967_ = ((size_t)7ULL);
v___x_1968_ = lean_usize_dec_le(v___x_1967_, v_x_1909_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; lean_object* v___x_1970_; uint8_t v___x_1971_; 
v___x_1969_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1966_);
v___x_1970_ = lean_unsigned_to_nat(4u);
v___x_1971_ = lean_nat_dec_lt(v___x_1969_, v___x_1970_);
lean_dec(v___x_1969_);
if (v___x_1971_ == 0)
{
lean_object* v_ks_1972_; lean_object* v_vs_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; 
v_ks_1972_ = lean_ctor_get(v_newNode_1966_, 0);
lean_inc_ref(v_ks_1972_);
v_vs_1973_ = lean_ctor_get(v_newNode_1966_, 1);
lean_inc_ref(v_vs_1973_);
lean_dec_ref(v_newNode_1966_);
v___x_1974_ = lean_unsigned_to_nat(0u);
v___x_1975_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0);
v___x_1976_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_x_1909_, v_ks_1972_, v_vs_1973_, v___x_1974_, v___x_1975_);
lean_dec_ref(v_vs_1973_);
lean_dec_ref(v_ks_1972_);
return v___x_1976_;
}
else
{
return v_newNode_1966_;
}
}
else
{
return v_newNode_1966_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(size_t v_depth_1979_, lean_object* v_keys_1980_, lean_object* v_vals_1981_, lean_object* v_i_1982_, lean_object* v_entries_1983_){
_start:
{
lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1984_ = lean_array_get_size(v_keys_1980_);
v___x_1985_ = lean_nat_dec_lt(v_i_1982_, v___x_1984_);
if (v___x_1985_ == 0)
{
lean_dec(v_i_1982_);
return v_entries_1983_;
}
else
{
lean_object* v_k_1986_; lean_object* v_v_1987_; uint64_t v___x_1988_; size_t v_h_1989_; size_t v___x_1990_; lean_object* v___x_1991_; size_t v___x_1992_; size_t v___x_1993_; size_t v___x_1994_; size_t v_h_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v_k_1986_ = lean_array_fget_borrowed(v_keys_1980_, v_i_1982_);
v_v_1987_ = lean_array_fget_borrowed(v_vals_1981_, v_i_1982_);
v___x_1988_ = l_Lean_instHashableFVarId_hash(v_k_1986_);
v_h_1989_ = lean_uint64_to_usize(v___x_1988_);
v___x_1990_ = ((size_t)5ULL);
v___x_1991_ = lean_unsigned_to_nat(1u);
v___x_1992_ = ((size_t)1ULL);
v___x_1993_ = lean_usize_sub(v_depth_1979_, v___x_1992_);
v___x_1994_ = lean_usize_mul(v___x_1990_, v___x_1993_);
v_h_1995_ = lean_usize_shift_right(v_h_1989_, v___x_1994_);
v___x_1996_ = lean_nat_add(v_i_1982_, v___x_1991_);
lean_dec(v_i_1982_);
lean_inc(v_v_1987_);
lean_inc(v_k_1986_);
v___x_1997_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_entries_1983_, v_h_1995_, v_depth_1979_, v_k_1986_, v_v_1987_);
v_i_1982_ = v___x_1996_;
v_entries_1983_ = v___x_1997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg___boxed(lean_object* v_depth_1999_, lean_object* v_keys_2000_, lean_object* v_vals_2001_, lean_object* v_i_2002_, lean_object* v_entries_2003_){
_start:
{
size_t v_depth_boxed_2004_; lean_object* v_res_2005_; 
v_depth_boxed_2004_ = lean_unbox_usize(v_depth_1999_);
lean_dec(v_depth_1999_);
v_res_2005_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_depth_boxed_2004_, v_keys_2000_, v_vals_2001_, v_i_2002_, v_entries_2003_);
lean_dec_ref(v_vals_2001_);
lean_dec_ref(v_keys_2000_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___boxed(lean_object* v_x_2006_, lean_object* v_x_2007_, lean_object* v_x_2008_, lean_object* v_x_2009_, lean_object* v_x_2010_){
_start:
{
size_t v_x_5053__boxed_2011_; size_t v_x_5054__boxed_2012_; lean_object* v_res_2013_; 
v_x_5053__boxed_2011_ = lean_unbox_usize(v_x_2007_);
lean_dec(v_x_2007_);
v_x_5054__boxed_2012_ = lean_unbox_usize(v_x_2008_);
lean_dec(v_x_2008_);
v_res_2013_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2006_, v_x_5053__boxed_2011_, v_x_5054__boxed_2012_, v_x_2009_, v_x_2010_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(lean_object* v_x_2014_, lean_object* v_x_2015_, lean_object* v_x_2016_){
_start:
{
uint64_t v___x_2017_; size_t v___x_2018_; size_t v___x_2019_; lean_object* v___x_2020_; 
v___x_2017_ = l_Lean_instHashableFVarId_hash(v_x_2015_);
v___x_2018_ = lean_uint64_to_usize(v___x_2017_);
v___x_2019_ = ((size_t)1ULL);
v___x_2020_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2014_, v___x_2018_, v___x_2019_, v_x_2015_, v_x_2016_);
return v___x_2020_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_2021_, lean_object* v_k_2022_, uint8_t v_miss_2023_, size_t v_i_2024_){
_start:
{
size_t v___x_2025_; uint8_t v___x_2026_; 
v___x_2025_ = lean_array_size(v_keys_2021_);
v___x_2026_ = lean_usize_dec_lt(v_i_2024_, v___x_2025_);
if (v___x_2026_ == 0)
{
return v_miss_2023_;
}
else
{
lean_object* v_key_2027_; uint8_t v___x_2028_; 
v_key_2027_ = lean_array_uget_borrowed(v_keys_2021_, v_i_2024_);
v___x_2028_ = l_Lean_instBEqFVarId_beq(v_k_2022_, v_key_2027_);
if (v___x_2028_ == 0)
{
size_t v___x_2029_; size_t v___x_2030_; 
v___x_2029_ = ((size_t)1ULL);
v___x_2030_ = lean_usize_add(v_i_2024_, v___x_2029_);
v_i_2024_ = v___x_2030_;
goto _start;
}
else
{
return v___x_2028_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_2032_, lean_object* v_k_2033_, lean_object* v_miss_2034_, lean_object* v_i_2035_){
_start:
{
uint8_t v_miss_boxed_2036_; size_t v_i_boxed_2037_; uint8_t v_res_2038_; lean_object* v_r_2039_; 
v_miss_boxed_2036_ = lean_unbox(v_miss_2034_);
v_i_boxed_2037_ = lean_unbox_usize(v_i_2035_);
lean_dec(v_i_2035_);
v_res_2038_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_keys_2032_, v_k_2033_, v_miss_boxed_2036_, v_i_boxed_2037_);
lean_dec(v_k_2033_);
lean_dec_ref(v_keys_2032_);
v_r_2039_ = lean_box(v_res_2038_);
return v_r_2039_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(lean_object* v_x_2040_, size_t v_x_2041_, lean_object* v_x_2042_){
_start:
{
if (lean_ptr_tag(v_x_2040_) == 0)
{
lean_object* v_es_2043_; lean_object* v___x_2044_; size_t v___x_2045_; size_t v___x_2046_; lean_object* v_j_2047_; lean_object* v___x_2048_; 
v_es_2043_ = lean_ctor_get(v_x_2040_, 0);
v___x_2044_ = lean_box(2);
v___x_2045_ = ((size_t)31ULL);
v___x_2046_ = lean_usize_land(v_x_2041_, v___x_2045_);
v_j_2047_ = lean_usize_to_nat(v___x_2046_);
v___x_2048_ = lean_array_get_borrowed(v___x_2044_, v_es_2043_, v_j_2047_);
lean_dec(v_j_2047_);
switch(lean_obj_tag(v___x_2048_))
{
case 0:
{
lean_object* v_key_2049_; uint8_t v___x_2050_; 
v_key_2049_ = lean_ctor_get(v___x_2048_, 0);
v___x_2050_ = l_Lean_instBEqFVarId_beq(v_x_2042_, v_key_2049_);
return v___x_2050_;
}
case 1:
{
lean_object* v_node_2051_; size_t v___x_2052_; size_t v___x_2053_; 
v_node_2051_ = lean_ctor_get(v___x_2048_, 0);
v___x_2052_ = ((size_t)5ULL);
v___x_2053_ = lean_usize_shift_right(v_x_2041_, v___x_2052_);
v_x_2040_ = v_node_2051_;
v_x_2041_ = v___x_2053_;
goto _start;
}
case 2:
{
uint8_t v___x_2055_; 
v___x_2055_ = 0;
return v___x_2055_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2056_; uint8_t v___x_2057_; size_t v_i_2058_; uint8_t v___x_2059_; 
v_ks_2056_ = lean_ctor_get(v_x_2040_, 0);
v___x_2057_ = 0;
v_i_2058_ = ((size_t)0ULL);
v___x_2059_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_ks_2056_, v_x_2042_, v___x_2057_, v_i_2058_);
return v___x_2059_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg___boxed(lean_object* v_x_2060_, lean_object* v_x_2061_, lean_object* v_x_2062_){
_start:
{
size_t v_x_5233__boxed_2063_; uint8_t v_res_2064_; lean_object* v_r_2065_; 
v_x_5233__boxed_2063_ = lean_unbox_usize(v_x_2061_);
lean_dec(v_x_2061_);
v_res_2064_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2060_, v_x_5233__boxed_2063_, v_x_2062_);
lean_dec(v_x_2062_);
lean_dec_ref(v_x_2060_);
v_r_2065_ = lean_box(v_res_2064_);
return v_r_2065_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(lean_object* v_x_2066_, lean_object* v_x_2067_){
_start:
{
uint64_t v___x_2068_; size_t v___x_2069_; uint8_t v___x_2070_; 
v___x_2068_ = l_Lean_instHashableFVarId_hash(v_x_2067_);
v___x_2069_ = lean_uint64_to_usize(v___x_2068_);
v___x_2070_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2066_, v___x_2069_, v_x_2067_);
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg___boxed(lean_object* v_x_2071_, lean_object* v_x_2072_){
_start:
{
uint8_t v_res_2073_; lean_object* v_r_2074_; 
v_res_2073_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_x_2071_, v_x_2072_);
lean_dec(v_x_2072_);
lean_dec_ref(v_x_2071_);
v_r_2074_ = lean_box(v_res_2073_);
return v_r_2074_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1(void){
_start:
{
lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2076_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_2077_ = lean_unsigned_to_nat(59u);
v___x_2078_ = lean_unsigned_to_nat(282u);
v___x_2079_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__0));
v___x_2080_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_2081_ = l_mkPanicMessageWithDecl(v___x_2080_, v___x_2079_, v___x_2078_, v___x_2077_, v___x_2076_);
return v___x_2081_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(lean_object* v_c_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_){
_start:
{
switch(lean_ptr_tag(v_c_2082_))
{
case 0:
{
lean_object* v_decl_2089_; lean_object* v_k_2090_; lean_object* v___y_2091_; uint8_t v___y_2092_; 
v_decl_2089_ = lean_ctor_get(v_c_2082_, 0);
v_k_2090_ = lean_ctor_get(v_c_2082_, 1);
lean_inc_ref(v_k_2090_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2090_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2091_ = _res.v0;
v___y_2092_ = _res.v1;
}
if (v___y_2092_ == 0)
{
size_t v___x_2093_; size_t v___x_2094_; uint8_t v___x_2095_; 
v___x_2093_ = lean_ptr_addr(v_k_2090_);
v___x_2094_ = lean_ptr_addr(v___y_2091_);
v___x_2095_ = lean_usize_dec_eq(v___x_2093_, v___x_2094_);
if (v___x_2095_ == 0)
{
lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2103_; 
lean_inc_ref(v_decl_2089_);
v_isSharedCheck_2103_ = !lean_is_exclusive(v_c_2082_);
if (v_isSharedCheck_2103_ == 0)
{
lean_object* v_unused_2104_; lean_object* v_unused_2105_; 
v_unused_2104_ = lean_ctor_get(v_c_2082_, 1);
lean_dec(v_unused_2104_);
v_unused_2105_ = lean_ctor_get(v_c_2082_, 0);
lean_dec(v_unused_2105_);
v___x_2097_ = v_c_2082_;
v_isShared_2098_ = v_isSharedCheck_2103_;
goto v_resetjp_2096_;
}
else
{
lean_dec(v_c_2082_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2103_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v___x_2100_; 
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 1, v___y_2091_);
v___x_2100_ = v___x_2097_;
goto v_reusejp_2099_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v_decl_2089_);
lean_ctor_set(v_reuseFailAlloc_2102_, 1, v___y_2091_);
v___x_2100_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2099_;
}
v_reusejp_2099_:
{
uint8_t v_tag_2101_; 
v_tag_2101_ = 0;
struct lean_results_1 _res = {v___x_2100_, v_tag_2101_};
return _res;
}
}
}
else
{
uint8_t v_tag_2106_; 
lean_dec(v___y_2091_);
v_tag_2106_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2106_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2082_, 2);
struct lean_results_1 _res = {v___y_2091_, v___y_2092_};
return _res;
}
}
case 2:
{
lean_object* v_decl_2107_; lean_object* v_k_2108_; lean_object* v_params_2109_; lean_object* v_type_2110_; lean_object* v_value_2111_; uint8_t v___x_2112_; lean_object* v___y_2113_; uint8_t v___y_2114_; 
v_decl_2107_ = lean_ctor_get(v_c_2082_, 0);
v_k_2108_ = lean_ctor_get(v_c_2082_, 1);
v_params_2109_ = lean_ctor_get(v_decl_2107_, 2);
v_type_2110_ = lean_ctor_get(v_decl_2107_, 3);
v_value_2111_ = lean_ctor_get(v_decl_2107_, 4);
v___x_2112_ = 1;
lean_inc_ref(v_value_2111_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_value_2111_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
if (v___y_2114_ == 0)
{
lean_object* v___y_2115_; uint8_t v___y_2116_; 
lean_inc_ref(v_params_2109_);
lean_inc_ref(v_type_2110_);
lean_inc_ref(v_decl_2107_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2112_, v_decl_2107_, v_type_2110_, v_params_2109_, v___y_2113_, v_a_2085_);
v___y_2115_ = _res.v0;
v___y_2116_ = _res.v1;
}
if (v___y_2116_ == 0)
{
lean_object* v___y_2117_; uint8_t v___y_2118_; 
lean_inc_ref(v_k_2108_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2108_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2117_ = _res.v0;
v___y_2118_ = _res.v1;
}
if (v___y_2118_ == 0)
{
size_t v___x_2119_; size_t v___x_2120_; uint8_t v___x_2121_; 
v___x_2119_ = lean_ptr_addr(v_k_2108_);
v___x_2120_ = lean_ptr_addr(v___y_2117_);
v___x_2121_ = lean_usize_dec_eq(v___x_2119_, v___x_2120_);
if (v___x_2121_ == 0)
{
lean_object* v___x_2123_; uint8_t v_isShared_2124_; uint8_t v_isSharedCheck_2129_; 
v_isSharedCheck_2129_ = !lean_is_exclusive(v_c_2082_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; lean_object* v_unused_2131_; 
v_unused_2130_ = lean_ctor_get(v_c_2082_, 1);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_c_2082_, 0);
lean_dec(v_unused_2131_);
v___x_2123_ = v_c_2082_;
v_isShared_2124_ = v_isSharedCheck_2129_;
goto v_resetjp_2122_;
}
else
{
lean_dec(v_c_2082_);
v___x_2123_ = lean_box(0);
v_isShared_2124_ = v_isSharedCheck_2129_;
goto v_resetjp_2122_;
}
v_resetjp_2122_:
{
lean_object* v___x_2126_; 
if (v_isShared_2124_ == 0)
{
lean_ctor_set(v___x_2123_, 1, v___y_2117_);
lean_ctor_set(v___x_2123_, 0, v___y_2115_);
v___x_2126_ = v___x_2123_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v___y_2115_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v___y_2117_);
v___x_2126_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
uint8_t v_tag_2127_; 
v_tag_2127_ = 0;
struct lean_results_1 _res = {v___x_2126_, v_tag_2127_};
return _res;
}
}
}
else
{
size_t v___x_2132_; size_t v___x_2133_; uint8_t v___x_2134_; 
v___x_2132_ = lean_ptr_addr(v_decl_2107_);
v___x_2133_ = lean_ptr_addr(v___y_2115_);
v___x_2134_ = lean_usize_dec_eq(v___x_2132_, v___x_2133_);
if (v___x_2134_ == 0)
{
lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2142_; 
v_isSharedCheck_2142_ = !lean_is_exclusive(v_c_2082_);
if (v_isSharedCheck_2142_ == 0)
{
lean_object* v_unused_2143_; lean_object* v_unused_2144_; 
v_unused_2143_ = lean_ctor_get(v_c_2082_, 1);
lean_dec(v_unused_2143_);
v_unused_2144_ = lean_ctor_get(v_c_2082_, 0);
lean_dec(v_unused_2144_);
v___x_2136_ = v_c_2082_;
v_isShared_2137_ = v_isSharedCheck_2142_;
goto v_resetjp_2135_;
}
else
{
lean_dec(v_c_2082_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2142_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2139_; 
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 1, v___y_2117_);
lean_ctor_set(v___x_2136_, 0, v___y_2115_);
v___x_2139_ = v___x_2136_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___y_2115_);
lean_ctor_set(v_reuseFailAlloc_2141_, 1, v___y_2117_);
v___x_2139_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
uint8_t v_tag_2140_; 
v_tag_2140_ = 0;
struct lean_results_1 _res = {v___x_2139_, v_tag_2140_};
return _res;
}
}
}
else
{
uint8_t v_tag_2145_; 
lean_dec(v___y_2117_);
lean_dec(v___y_2115_);
v_tag_2145_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2145_};
return _res;
}
}
}
else
{
lean_dec(v___y_2115_);
lean_dec_ref_known(v_c_2082_, 2);
struct lean_results_1 _res = {v___y_2117_, v___y_2118_};
return _res;
}
}
else
{
uint8_t v_tag_2146_; 
lean_dec_ref_known(v_c_2082_, 2);
v_tag_2146_ = 1;
struct lean_results_1 _res = {v___y_2115_, v_tag_2146_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2082_, 2);
struct lean_results_1 _res = {v___y_2113_, v___y_2114_};
return _res;
}
}
case 3:
{
uint8_t v_tag_2147_; 
v_tag_2147_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2147_};
return _res;
}
case 4:
{
lean_object* v_cases_2148_; lean_object* v_typeName_2149_; lean_object* v_resultType_2150_; lean_object* v_discr_2151_; lean_object* v_alts_2152_; lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2190_; 
v_cases_2148_ = lean_ctor_get(v_c_2082_, 0);
lean_inc_ref(v_cases_2148_);
v_typeName_2149_ = lean_ctor_get(v_cases_2148_, 0);
v_resultType_2150_ = lean_ctor_get(v_cases_2148_, 1);
v_discr_2151_ = lean_ctor_get(v_cases_2148_, 2);
v_alts_2152_ = lean_ctor_get(v_cases_2148_, 3);
v_isSharedCheck_2190_ = !lean_is_exclusive(v_cases_2148_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2154_ = v_cases_2148_;
v_isShared_2155_ = v_isSharedCheck_2190_;
goto v_resetjp_2153_;
}
else
{
lean_inc(v_alts_2152_);
lean_inc(v_discr_2151_);
lean_inc(v_resultType_2150_);
lean_inc(v_typeName_2149_);
lean_dec(v_cases_2148_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2190_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
lean_object* v_alreadyFound_2156_; uint8_t v_relaxedReuse_2157_; lean_object* v_ownedness_2158_; uint8_t v___x_2159_; uint8_t v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; uint8_t v___x_2163_; uint8_t v___x_2164_; uint8_t v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; size_t v_sz_2169_; size_t v___x_2170_; lean_object* v___y_2171_; uint8_t v___y_2172_; 
v_alreadyFound_2156_ = lean_ctor_get(v_a_2083_, 0);
v_relaxedReuse_2157_ = lean_ctor_get_uint8(v_a_2083_, sizeof(void*)*2);
v_ownedness_2158_ = lean_ctor_get(v_a_2083_, 1);
v___x_2159_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_alreadyFound_2156_, v_discr_2151_);
v___x_2160_ = 0;
v___x_2161_ = lean_box(v___x_2160_);
v___x_2162_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_ownedness_2158_, v_discr_2151_, v___x_2161_);
lean_dec(v___x_2161_);
v___x_2163_ = 1;
v___x_2164_ = lean_unbox(v___x_2162_);
lean_dec(v___x_2162_);
v___x_2165_ = l_Lean_Compiler_LCNF_instBEqOwnedness_beq(v___x_2164_, v___x_2163_);
v___x_2166_ = lean_box(0);
lean_inc_n(v_discr_2151_, 2);
lean_inc_ref(v_alreadyFound_2156_);
v___x_2167_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v_alreadyFound_2156_, v_discr_2151_, v___x_2166_);
lean_inc_ref(v_ownedness_2158_);
v___x_2168_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2168_, 0, v___x_2167_);
lean_ctor_set(v___x_2168_, 1, v_ownedness_2158_);
lean_ctor_set_uint8(v___x_2168_, sizeof(void*)*2, v_relaxedReuse_2157_);
v_sz_2169_ = lean_array_size(v_alts_2152_);
v___x_2170_ = ((size_t)0ULL);
lean_inc_ref(v_alts_2152_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(v___x_2159_, v___x_2165_, v_discr_2151_, v_sz_2169_, v___x_2170_, v_alts_2152_, v___x_2168_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2171_ = _res.v0;
v___y_2172_ = _res.v1;
}
lean_dec_ref_known(v___x_2168_, 2);
if (v___y_2172_ == 0)
{
size_t v___x_2173_; size_t v___x_2174_; uint8_t v___x_2175_; 
v___x_2173_ = lean_ptr_addr(v_alts_2152_);
lean_dec_ref(v_alts_2152_);
v___x_2174_ = lean_ptr_addr(v___y_2171_);
v___x_2175_ = lean_usize_dec_eq(v___x_2173_, v___x_2174_);
if (v___x_2175_ == 0)
{
lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2186_; 
v_isSharedCheck_2186_ = !lean_is_exclusive(v_c_2082_);
if (v_isSharedCheck_2186_ == 0)
{
lean_object* v_unused_2187_; 
v_unused_2187_ = lean_ctor_get(v_c_2082_, 0);
lean_dec(v_unused_2187_);
v___x_2177_ = v_c_2082_;
v_isShared_2178_ = v_isSharedCheck_2186_;
goto v_resetjp_2176_;
}
else
{
lean_dec(v_c_2082_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2186_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v___x_2180_; 
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 3, v___y_2171_);
v___x_2180_ = v___x_2154_;
goto v_reusejp_2179_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v_typeName_2149_);
lean_ctor_set(v_reuseFailAlloc_2185_, 1, v_resultType_2150_);
lean_ctor_set(v_reuseFailAlloc_2185_, 2, v_discr_2151_);
lean_ctor_set(v_reuseFailAlloc_2185_, 3, v___y_2171_);
v___x_2180_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2179_;
}
v_reusejp_2179_:
{
lean_object* v___x_2182_; 
if (v_isShared_2178_ == 0)
{
lean_ctor_set(v___x_2177_, 0, v___x_2180_);
v___x_2182_ = v___x_2177_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2184_; 
v_reuseFailAlloc_2184_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2184_, 0, v___x_2180_);
v___x_2182_ = v_reuseFailAlloc_2184_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
uint8_t v_tag_2183_; 
v_tag_2183_ = 0;
struct lean_results_1 _res = {v___x_2182_, v_tag_2183_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2188_; 
lean_dec(v___y_2171_);
lean_del_object(v___x_2154_);
lean_dec(v_discr_2151_);
lean_dec_ref(v_resultType_2150_);
lean_dec(v_typeName_2149_);
v_tag_2188_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2188_};
return _res;
}
}
else
{
uint8_t v_tag_2189_; 
lean_del_object(v___x_2154_);
lean_dec_ref(v_alts_2152_);
lean_dec(v_discr_2151_);
lean_dec_ref(v_resultType_2150_);
lean_dec(v_typeName_2149_);
lean_dec_ref_known(v_c_2082_, 1);
v_tag_2189_ = 1;
struct lean_results_1 _res = {v___y_2171_, v_tag_2189_};
return _res;
}
}
}
case 5:
{
uint8_t v_tag_2191_; 
v_tag_2191_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2191_};
return _res;
}
case 6:
{
uint8_t v_tag_2192_; 
v_tag_2192_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2192_};
return _res;
}
case 8:
{
lean_object* v_fvarId_2193_; lean_object* v_i_2194_; lean_object* v_y_2195_; lean_object* v_k_2196_; lean_object* v___y_2197_; uint8_t v___y_2198_; 
v_fvarId_2193_ = lean_ctor_get(v_c_2082_, 0);
v_i_2194_ = lean_ctor_get(v_c_2082_, 1);
v_y_2195_ = lean_ctor_get(v_c_2082_, 2);
v_k_2196_ = lean_ctor_get(v_c_2082_, 3);
lean_inc_ref(v_k_2196_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2196_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2197_ = _res.v0;
v___y_2198_ = _res.v1;
}
if (v___y_2198_ == 0)
{
size_t v___x_2199_; size_t v___x_2200_; uint8_t v___x_2201_; 
v___x_2199_ = lean_ptr_addr(v_k_2196_);
v___x_2200_ = lean_ptr_addr(v___y_2197_);
v___x_2201_ = lean_usize_dec_eq(v___x_2199_, v___x_2200_);
if (v___x_2201_ == 0)
{
lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2209_; 
lean_inc(v_y_2195_);
lean_inc(v_i_2194_);
lean_inc(v_fvarId_2193_);
v_isSharedCheck_2209_ = !lean_is_exclusive(v_c_2082_);
if (v_isSharedCheck_2209_ == 0)
{
lean_object* v_unused_2210_; lean_object* v_unused_2211_; lean_object* v_unused_2212_; lean_object* v_unused_2213_; 
v_unused_2210_ = lean_ctor_get(v_c_2082_, 3);
lean_dec(v_unused_2210_);
v_unused_2211_ = lean_ctor_get(v_c_2082_, 2);
lean_dec(v_unused_2211_);
v_unused_2212_ = lean_ctor_get(v_c_2082_, 1);
lean_dec(v_unused_2212_);
v_unused_2213_ = lean_ctor_get(v_c_2082_, 0);
lean_dec(v_unused_2213_);
v___x_2203_ = v_c_2082_;
v_isShared_2204_ = v_isSharedCheck_2209_;
goto v_resetjp_2202_;
}
else
{
lean_dec(v_c_2082_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2209_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2206_; 
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 3, v___y_2197_);
v___x_2206_ = v___x_2203_;
goto v_reusejp_2205_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v_fvarId_2193_);
lean_ctor_set(v_reuseFailAlloc_2208_, 1, v_i_2194_);
lean_ctor_set(v_reuseFailAlloc_2208_, 2, v_y_2195_);
lean_ctor_set(v_reuseFailAlloc_2208_, 3, v___y_2197_);
v___x_2206_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2205_;
}
v_reusejp_2205_:
{
uint8_t v_tag_2207_; 
v_tag_2207_ = 0;
struct lean_results_1 _res = {v___x_2206_, v_tag_2207_};
return _res;
}
}
}
else
{
uint8_t v_tag_2214_; 
lean_dec(v___y_2197_);
v_tag_2214_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2214_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2082_, 4);
struct lean_results_1 _res = {v___y_2197_, v___y_2198_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_2215_; lean_object* v_i_2216_; lean_object* v_offset_2217_; lean_object* v_y_2218_; lean_object* v_ty_2219_; lean_object* v_k_2220_; lean_object* v___y_2221_; uint8_t v___y_2222_; 
v_fvarId_2215_ = lean_ctor_get(v_c_2082_, 0);
v_i_2216_ = lean_ctor_get(v_c_2082_, 1);
v_offset_2217_ = lean_ctor_get(v_c_2082_, 2);
v_y_2218_ = lean_ctor_get(v_c_2082_, 3);
v_ty_2219_ = lean_ctor_get(v_c_2082_, 4);
v_k_2220_ = lean_ctor_get(v_c_2082_, 5);
lean_inc_ref(v_k_2220_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2220_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2221_ = _res.v0;
v___y_2222_ = _res.v1;
}
if (v___y_2222_ == 0)
{
size_t v___x_2223_; size_t v___x_2224_; uint8_t v___x_2225_; 
v___x_2223_ = lean_ptr_addr(v_k_2220_);
v___x_2224_ = lean_ptr_addr(v___y_2221_);
v___x_2225_ = lean_usize_dec_eq(v___x_2223_, v___x_2224_);
if (v___x_2225_ == 0)
{
lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2233_; 
lean_inc_ref(v_ty_2219_);
lean_inc(v_y_2218_);
lean_inc(v_offset_2217_);
lean_inc(v_i_2216_);
lean_inc(v_fvarId_2215_);
v_isSharedCheck_2233_ = !lean_is_exclusive(v_c_2082_);
if (v_isSharedCheck_2233_ == 0)
{
lean_object* v_unused_2234_; lean_object* v_unused_2235_; lean_object* v_unused_2236_; lean_object* v_unused_2237_; lean_object* v_unused_2238_; lean_object* v_unused_2239_; 
v_unused_2234_ = lean_ctor_get(v_c_2082_, 5);
lean_dec(v_unused_2234_);
v_unused_2235_ = lean_ctor_get(v_c_2082_, 4);
lean_dec(v_unused_2235_);
v_unused_2236_ = lean_ctor_get(v_c_2082_, 3);
lean_dec(v_unused_2236_);
v_unused_2237_ = lean_ctor_get(v_c_2082_, 2);
lean_dec(v_unused_2237_);
v_unused_2238_ = lean_ctor_get(v_c_2082_, 1);
lean_dec(v_unused_2238_);
v_unused_2239_ = lean_ctor_get(v_c_2082_, 0);
lean_dec(v_unused_2239_);
v___x_2227_ = v_c_2082_;
v_isShared_2228_ = v_isSharedCheck_2233_;
goto v_resetjp_2226_;
}
else
{
lean_dec(v_c_2082_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2233_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v___x_2230_; 
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 5, v___y_2221_);
v___x_2230_ = v___x_2227_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v_fvarId_2215_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_i_2216_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v_offset_2217_);
lean_ctor_set(v_reuseFailAlloc_2232_, 3, v_y_2218_);
lean_ctor_set(v_reuseFailAlloc_2232_, 4, v_ty_2219_);
lean_ctor_set(v_reuseFailAlloc_2232_, 5, v___y_2221_);
v___x_2230_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
uint8_t v_tag_2231_; 
v_tag_2231_ = 0;
struct lean_results_1 _res = {v___x_2230_, v_tag_2231_};
return _res;
}
}
}
else
{
uint8_t v_tag_2240_; 
lean_dec(v___y_2221_);
v_tag_2240_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2240_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2082_, 6);
struct lean_results_1 _res = {v___y_2221_, v___y_2222_};
return _res;
}
}
case 14:
{
lean_object* v_results_2241_; lean_object* v_fn_2242_; lean_object* v_args_2243_; lean_object* v_k_2244_; lean_object* v___y_2245_; uint8_t v___y_2246_; 
v_results_2241_ = lean_ctor_get(v_c_2082_, 0);
v_fn_2242_ = lean_ctor_get(v_c_2082_, 1);
v_args_2243_ = lean_ctor_get(v_c_2082_, 2);
v_k_2244_ = lean_ctor_get(v_c_2082_, 3);
lean_inc_ref(v_k_2244_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2244_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
v___y_2245_ = _res.v0;
v___y_2246_ = _res.v1;
}
if (v___y_2246_ == 0)
{
size_t v___x_2247_; size_t v___x_2248_; uint8_t v___x_2249_; 
v___x_2247_ = lean_ptr_addr(v_k_2244_);
v___x_2248_ = lean_ptr_addr(v___y_2245_);
v___x_2249_ = lean_usize_dec_eq(v___x_2247_, v___x_2248_);
if (v___x_2249_ == 0)
{
lean_object* v___x_2251_; uint8_t v_isShared_2252_; uint8_t v_isSharedCheck_2257_; 
lean_inc_ref(v_args_2243_);
lean_inc(v_fn_2242_);
lean_inc_ref(v_results_2241_);
v_isSharedCheck_2257_ = !lean_is_exclusive(v_c_2082_);
if (v_isSharedCheck_2257_ == 0)
{
lean_object* v_unused_2258_; lean_object* v_unused_2259_; lean_object* v_unused_2260_; lean_object* v_unused_2261_; 
v_unused_2258_ = lean_ctor_get(v_c_2082_, 3);
lean_dec(v_unused_2258_);
v_unused_2259_ = lean_ctor_get(v_c_2082_, 2);
lean_dec(v_unused_2259_);
v_unused_2260_ = lean_ctor_get(v_c_2082_, 1);
lean_dec(v_unused_2260_);
v_unused_2261_ = lean_ctor_get(v_c_2082_, 0);
lean_dec(v_unused_2261_);
v___x_2251_ = v_c_2082_;
v_isShared_2252_ = v_isSharedCheck_2257_;
goto v_resetjp_2250_;
}
else
{
lean_dec(v_c_2082_);
v___x_2251_ = lean_box(0);
v_isShared_2252_ = v_isSharedCheck_2257_;
goto v_resetjp_2250_;
}
v_resetjp_2250_:
{
lean_object* v___x_2254_; 
if (v_isShared_2252_ == 0)
{
lean_ctor_set(v___x_2251_, 3, v___y_2245_);
v___x_2254_ = v___x_2251_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v_results_2241_);
lean_ctor_set(v_reuseFailAlloc_2256_, 1, v_fn_2242_);
lean_ctor_set(v_reuseFailAlloc_2256_, 2, v_args_2243_);
lean_ctor_set(v_reuseFailAlloc_2256_, 3, v___y_2245_);
v___x_2254_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
uint8_t v_tag_2255_; 
v_tag_2255_ = 0;
struct lean_results_1 _res = {v___x_2254_, v_tag_2255_};
return _res;
}
}
}
else
{
uint8_t v_tag_2262_; 
lean_dec(v___y_2245_);
v_tag_2262_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2262_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2082_, 4);
struct lean_results_1 _res = {v___y_2245_, v___y_2246_};
return _res;
}
}
case 15:
{
uint8_t v_tag_2263_; 
v_tag_2263_ = 0;
struct lean_results_1 _res = {v_c_2082_, v_tag_2263_};
return _res;
}
default: 
{
lean_object* v___x_2264_; 
lean_dec_ref(v_c_2082_);
v___x_2264_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(v___x_2264_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed(lean_object* v_c_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_){
_start:
{
lean_object* v_res_2274_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_c_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v_res_2274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2274_, 0, _res.v0);
}
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_a_2269_);
lean_dec_ref(v_a_2268_);
return v_res_2274_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(uint8_t v___x_2275_, uint8_t v___x_2276_, lean_object* v_discr_2277_, size_t v_sz_2278_, size_t v_i_2279_, lean_object* v_bs_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_){
_start:
{
uint8_t v___x_2287_; 
v___x_2287_ = lean_usize_dec_lt(v_i_2279_, v_sz_2278_);
if (v___x_2287_ == 0)
{
uint8_t v_tag_2288_; 
lean_dec(v_discr_2277_);
v_tag_2288_ = 0;
struct lean_results_1 _res = {v_bs_2280_, v_tag_2288_};
return _res;
}
else
{
lean_object* v___f_2289_; lean_object* v_v_2290_; lean_object* v___x_2291_; lean_object* v_bs_x27_2292_; lean_object* v_a_2294_; lean_object* v___y_2300_; uint8_t v___y_2301_; 
v___f_2289_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed), 7, 0);
v_v_2290_ = lean_array_uget(v_bs_2280_, v_i_2279_);
v___x_2291_ = lean_unsigned_to_nat(0u);
v_bs_x27_2292_ = lean_array_uset(v_bs_2280_, v_i_2279_, v___x_2291_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_v_2290_, v___f_2289_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_);
v___y_2300_ = _res.v0;
v___y_2301_ = _res.v1;
}
if (v___y_2301_ == 0)
{
if (lean_obj_tag(v___y_2300_) == 1)
{
lean_object* v_info_2302_; lean_object* v_code_2303_; uint8_t v___x_2304_; 
v_info_2302_ = lean_ctor_get(v___y_2300_, 0);
v_code_2303_ = lean_ctor_get(v___y_2300_, 1);
v___x_2304_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_info_2302_);
if (v___x_2304_ == 0)
{
if (v___x_2275_ == 0)
{
if (v___x_2276_ == 0)
{
lean_object* v___y_2305_; uint8_t v___y_2306_; 
lean_inc_ref(v_code_2303_);
lean_inc_ref(v_info_2302_);
lean_inc(v_discr_2277_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(v_discr_2277_, v_info_2302_, v_code_2303_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_);
v___y_2305_ = _res.v0;
v___y_2306_ = _res.v1;
}
if (v___y_2306_ == 0)
{
lean_object* v___x_2307_; 
v___x_2307_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v___y_2300_, v___y_2305_);
v_a_2294_ = v___x_2307_;
goto v___jp_2293_;
}
else
{
uint8_t v_tag_2308_; 
lean_dec_ref_known(v___y_2300_, 2);
lean_dec_ref(v_bs_x27_2292_);
lean_dec(v_discr_2277_);
v_tag_2308_ = 1;
struct lean_results_1 _res = {v___y_2305_, v_tag_2308_};
return _res;
}
}
else
{
v_a_2294_ = v___y_2300_;
goto v___jp_2293_;
}
}
else
{
v_a_2294_ = v___y_2300_;
goto v___jp_2293_;
}
}
else
{
v_a_2294_ = v___y_2300_;
goto v___jp_2293_;
}
}
else
{
v_a_2294_ = v___y_2300_;
goto v___jp_2293_;
}
}
else
{
uint8_t v_tag_2309_; 
lean_dec_ref(v_bs_x27_2292_);
lean_dec(v_discr_2277_);
v_tag_2309_ = 1;
struct lean_results_1 _res = {v___y_2300_, v_tag_2309_};
return _res;
}
v___jp_2293_:
{
size_t v___x_2295_; size_t v___x_2296_; lean_object* v___x_2297_; 
v___x_2295_ = ((size_t)1ULL);
v___x_2296_ = lean_usize_add(v_i_2279_, v___x_2295_);
v___x_2297_ = lean_array_uset(v_bs_x27_2292_, v_i_2279_, v_a_2294_);
v_i_2279_ = v___x_2296_;
v_bs_2280_ = v___x_2297_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3___boxed(lean_object* v___x_2310_, lean_object* v___x_2311_, lean_object* v_discr_2312_, lean_object* v_sz_2313_, lean_object* v_i_2314_, lean_object* v_bs_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_){
_start:
{
uint8_t v___x_5384__boxed_2322_; uint8_t v___x_5385__boxed_2323_; size_t v_sz_boxed_2324_; size_t v_i_boxed_2325_; lean_object* v_res_2326_; 
v___x_5384__boxed_2322_ = lean_unbox(v___x_2310_);
v___x_5385__boxed_2323_ = lean_unbox(v___x_2311_);
v_sz_boxed_2324_ = lean_unbox_usize(v_sz_2313_);
lean_dec(v_sz_2313_);
v_i_boxed_2325_ = lean_unbox_usize(v_i_2314_);
lean_dec(v_i_2314_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(v___x_5384__boxed_2322_, v___x_5385__boxed_2323_, v_discr_2312_, v_sz_boxed_2324_, v_i_boxed_2325_, v_bs_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_);
v_res_2326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2326_, 0, _res.v0);
}
lean_dec(v___y_2320_);
lean_dec_ref(v___y_2319_);
lean_dec(v___y_2318_);
lean_dec_ref(v___y_2317_);
lean_dec_ref(v___y_2316_);
return v_res_2326_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0(lean_object* v_00_u03b2_2327_, lean_object* v_x_2328_, lean_object* v_x_2329_){
_start:
{
uint8_t v___x_2330_; 
v___x_2330_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_x_2328_, v_x_2329_);
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___boxed(lean_object* v_00_u03b2_2331_, lean_object* v_x_2332_, lean_object* v_x_2333_){
_start:
{
uint8_t v_res_2334_; lean_object* v_r_2335_; 
v_res_2334_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0(v_00_u03b2_2331_, v_x_2332_, v_x_2333_);
lean_dec(v_x_2333_);
lean_dec_ref(v_x_2332_);
v_r_2335_ = lean_box(v_res_2334_);
return v_r_2335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1(lean_object* v_00_u03b2_2336_, lean_object* v_m_2337_, lean_object* v_a_2338_, lean_object* v_fallback_2339_){
_start:
{
lean_object* v___x_2340_; 
v___x_2340_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_m_2337_, v_a_2338_, v_fallback_2339_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___boxed(lean_object* v_00_u03b2_2341_, lean_object* v_m_2342_, lean_object* v_a_2343_, lean_object* v_fallback_2344_){
_start:
{
lean_object* v_res_2345_; 
v_res_2345_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1(v_00_u03b2_2341_, v_m_2342_, v_a_2343_, v_fallback_2344_);
lean_dec(v_fallback_2344_);
lean_dec(v_a_2343_);
lean_dec_ref(v_m_2342_);
return v_res_2345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2(lean_object* v_00_u03b2_2346_, lean_object* v_x_2347_, lean_object* v_x_2348_, lean_object* v_x_2349_){
_start:
{
lean_object* v___x_2350_; 
v___x_2350_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v_x_2347_, v_x_2348_, v_x_2349_);
return v___x_2350_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0(lean_object* v_00_u03b2_2351_, lean_object* v_x_2352_, size_t v_x_2353_, lean_object* v_x_2354_){
_start:
{
uint8_t v___x_2355_; 
v___x_2355_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2352_, v_x_2353_, v_x_2354_);
return v___x_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2356_, lean_object* v_x_2357_, lean_object* v_x_2358_, lean_object* v_x_2359_){
_start:
{
size_t v_x_5882__boxed_2360_; uint8_t v_res_2361_; lean_object* v_r_2362_; 
v_x_5882__boxed_2360_ = lean_unbox_usize(v_x_2358_);
lean_dec(v_x_2358_);
v_res_2361_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0(v_00_u03b2_2356_, v_x_2357_, v_x_5882__boxed_2360_, v_x_2359_);
lean_dec(v_x_2359_);
lean_dec_ref(v_x_2357_);
v_r_2362_ = lean_box(v_res_2361_);
return v_r_2362_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2(lean_object* v_00_u03b2_2363_, lean_object* v_a_2364_, lean_object* v_fallback_2365_, lean_object* v_x_2366_){
_start:
{
lean_object* v___x_2367_; 
v___x_2367_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_2364_, v_fallback_2365_, v_x_2366_);
return v___x_2367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2368_, lean_object* v_a_2369_, lean_object* v_fallback_2370_, lean_object* v_x_2371_){
_start:
{
lean_object* v_res_2372_; 
v_res_2372_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2(v_00_u03b2_2368_, v_a_2369_, v_fallback_2370_, v_x_2371_);
lean_dec(v_x_2371_);
lean_dec(v_fallback_2370_);
lean_dec(v_a_2369_);
return v_res_2372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4(lean_object* v_00_u03b2_2373_, lean_object* v_x_2374_, size_t v_x_2375_, size_t v_x_2376_, lean_object* v_x_2377_, lean_object* v_x_2378_){
_start:
{
lean_object* v___x_2379_; 
v___x_2379_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2374_, v_x_2375_, v_x_2376_, v_x_2377_, v_x_2378_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___boxed(lean_object* v_00_u03b2_2380_, lean_object* v_x_2381_, lean_object* v_x_2382_, lean_object* v_x_2383_, lean_object* v_x_2384_, lean_object* v_x_2385_){
_start:
{
size_t v_x_5898__boxed_2386_; size_t v_x_5899__boxed_2387_; lean_object* v_res_2388_; 
v_x_5898__boxed_2386_ = lean_unbox_usize(v_x_2382_);
lean_dec(v_x_2382_);
v_x_5899__boxed_2387_ = lean_unbox_usize(v_x_2383_);
lean_dec(v_x_2383_);
v_res_2388_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4(v_00_u03b2_2380_, v_x_2381_, v_x_5898__boxed_2386_, v_x_5899__boxed_2387_, v_x_2384_, v_x_2385_);
return v_res_2388_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2389_, lean_object* v_keys_2390_, lean_object* v_vals_2391_, lean_object* v_heq_2392_, lean_object* v_k_2393_, uint8_t v_miss_2394_, size_t v_i_2395_){
_start:
{
uint8_t v___x_2396_; 
v___x_2396_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_keys_2390_, v_k_2393_, v_miss_2394_, v_i_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2397_, lean_object* v_keys_2398_, lean_object* v_vals_2399_, lean_object* v_heq_2400_, lean_object* v_k_2401_, lean_object* v_miss_2402_, lean_object* v_i_2403_){
_start:
{
uint8_t v_miss_boxed_2404_; size_t v_i_boxed_2405_; uint8_t v_res_2406_; lean_object* v_r_2407_; 
v_miss_boxed_2404_ = lean_unbox(v_miss_2402_);
v_i_boxed_2405_ = lean_unbox_usize(v_i_2403_);
lean_dec(v_i_2403_);
v_res_2406_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2(v_00_u03b2_2397_, v_keys_2398_, v_vals_2399_, v_heq_2400_, v_k_2401_, v_miss_boxed_2404_, v_i_boxed_2405_);
lean_dec(v_k_2401_);
lean_dec_ref(v_vals_2399_);
lean_dec_ref(v_keys_2398_);
v_r_2407_ = lean_box(v_res_2406_);
return v_r_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_2408_, lean_object* v_n_2409_, lean_object* v_k_2410_, lean_object* v_v_2411_){
_start:
{
lean_object* v___x_2412_; 
v___x_2412_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(v_n_2409_, v_k_2410_, v_v_2411_);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_2413_, size_t v_depth_2414_, lean_object* v_keys_2415_, lean_object* v_vals_2416_, lean_object* v_heq_2417_, lean_object* v_i_2418_, lean_object* v_entries_2419_){
_start:
{
lean_object* v___x_2420_; 
v___x_2420_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_depth_2414_, v_keys_2415_, v_vals_2416_, v_i_2418_, v_entries_2419_);
return v___x_2420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___boxed(lean_object* v_00_u03b2_2421_, lean_object* v_depth_2422_, lean_object* v_keys_2423_, lean_object* v_vals_2424_, lean_object* v_heq_2425_, lean_object* v_i_2426_, lean_object* v_entries_2427_){
_start:
{
size_t v_depth_boxed_2428_; lean_object* v_res_2429_; 
v_depth_boxed_2428_ = lean_unbox_usize(v_depth_2422_);
lean_dec(v_depth_2422_);
v_res_2429_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8(v_00_u03b2_2421_, v_depth_boxed_2428_, v_keys_2423_, v_vals_2424_, v_heq_2425_, v_i_2426_, v_entries_2427_);
lean_dec_ref(v_vals_2424_);
lean_dec_ref(v_keys_2423_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b2_2430_, lean_object* v_x_2431_, lean_object* v_x_2432_, lean_object* v_x_2433_, lean_object* v_x_2434_){
_start:
{
lean_object* v___x_2435_; 
v___x_2435_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(v_x_2431_, v_x_2432_, v_x_2433_, v_x_2434_);
return v___x_2435_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(lean_object* v_msg_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_){
_start:
{
lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v_toApplicative_2447_; lean_object* v___x_2449_; uint8_t v_isShared_2450_; uint8_t v_isSharedCheck_2509_; 
v___x_2445_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_2446_ = l_StateRefT_x27_instMonad___redArg(v___x_2445_);
v_toApplicative_2447_ = lean_ctor_get(v___x_2446_, 0);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2446_);
if (v_isSharedCheck_2509_ == 0)
{
lean_object* v_unused_2510_; 
v_unused_2510_ = lean_ctor_get(v___x_2446_, 1);
lean_dec(v_unused_2510_);
v___x_2449_ = v___x_2446_;
v_isShared_2450_ = v_isSharedCheck_2509_;
goto v_resetjp_2448_;
}
else
{
lean_inc(v_toApplicative_2447_);
lean_dec(v___x_2446_);
v___x_2449_ = lean_box(0);
v_isShared_2450_ = v_isSharedCheck_2509_;
goto v_resetjp_2448_;
}
v_resetjp_2448_:
{
lean_object* v_toFunctor_2451_; lean_object* v_toSeq_2452_; lean_object* v_toSeqLeft_2453_; lean_object* v_toSeqRight_2454_; lean_object* v___x_2456_; uint8_t v_isShared_2457_; uint8_t v_isSharedCheck_2507_; 
v_toFunctor_2451_ = lean_ctor_get(v_toApplicative_2447_, 0);
v_toSeq_2452_ = lean_ctor_get(v_toApplicative_2447_, 2);
v_toSeqLeft_2453_ = lean_ctor_get(v_toApplicative_2447_, 3);
v_toSeqRight_2454_ = lean_ctor_get(v_toApplicative_2447_, 4);
v_isSharedCheck_2507_ = !lean_is_exclusive(v_toApplicative_2447_);
if (v_isSharedCheck_2507_ == 0)
{
lean_object* v_unused_2508_; 
v_unused_2508_ = lean_ctor_get(v_toApplicative_2447_, 1);
lean_dec(v_unused_2508_);
v___x_2456_ = v_toApplicative_2447_;
v_isShared_2457_ = v_isSharedCheck_2507_;
goto v_resetjp_2455_;
}
else
{
lean_inc(v_toSeqRight_2454_);
lean_inc(v_toSeqLeft_2453_);
lean_inc(v_toSeq_2452_);
lean_inc(v_toFunctor_2451_);
lean_dec(v_toApplicative_2447_);
v___x_2456_ = lean_box(0);
v_isShared_2457_ = v_isSharedCheck_2507_;
goto v_resetjp_2455_;
}
v_resetjp_2455_:
{
lean_object* v___f_2458_; lean_object* v___f_2459_; lean_object* v___f_2460_; lean_object* v___f_2461_; lean_object* v___x_2462_; lean_object* v___f_2463_; lean_object* v___f_2464_; lean_object* v___f_2465_; lean_object* v___x_2467_; 
v___f_2458_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_2459_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_2451_);
v___f_2460_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2460_, 0, v_toFunctor_2451_);
v___f_2461_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2461_, 0, v_toFunctor_2451_);
v___x_2462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2462_, 0, v___f_2460_);
lean_ctor_set(v___x_2462_, 1, v___f_2461_);
v___f_2463_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2463_, 0, v_toSeqRight_2454_);
v___f_2464_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2464_, 0, v_toSeqLeft_2453_);
v___f_2465_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2465_, 0, v_toSeq_2452_);
if (v_isShared_2457_ == 0)
{
lean_ctor_set(v___x_2456_, 4, v___f_2463_);
lean_ctor_set(v___x_2456_, 3, v___f_2464_);
lean_ctor_set(v___x_2456_, 2, v___f_2465_);
lean_ctor_set(v___x_2456_, 1, v___f_2458_);
lean_ctor_set(v___x_2456_, 0, v___x_2462_);
v___x_2467_ = v___x_2456_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v___x_2462_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v___f_2458_);
lean_ctor_set(v_reuseFailAlloc_2506_, 2, v___f_2465_);
lean_ctor_set(v_reuseFailAlloc_2506_, 3, v___f_2464_);
lean_ctor_set(v_reuseFailAlloc_2506_, 4, v___f_2463_);
v___x_2467_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
lean_object* v___x_2469_; 
if (v_isShared_2450_ == 0)
{
lean_ctor_set(v___x_2449_, 1, v___f_2459_);
lean_ctor_set(v___x_2449_, 0, v___x_2467_);
v___x_2469_ = v___x_2449_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2467_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v___f_2459_);
v___x_2469_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
lean_object* v___x_2470_; lean_object* v_toApplicative_2471_; lean_object* v___x_2473_; uint8_t v_isShared_2474_; uint8_t v_isSharedCheck_2503_; 
v___x_2470_ = l_StateRefT_x27_instMonad___redArg(v___x_2469_);
v_toApplicative_2471_ = lean_ctor_get(v___x_2470_, 0);
v_isSharedCheck_2503_ = !lean_is_exclusive(v___x_2470_);
if (v_isSharedCheck_2503_ == 0)
{
lean_object* v_unused_2504_; 
v_unused_2504_ = lean_ctor_get(v___x_2470_, 1);
lean_dec(v_unused_2504_);
v___x_2473_ = v___x_2470_;
v_isShared_2474_ = v_isSharedCheck_2503_;
goto v_resetjp_2472_;
}
else
{
lean_inc(v_toApplicative_2471_);
lean_dec(v___x_2470_);
v___x_2473_ = lean_box(0);
v_isShared_2474_ = v_isSharedCheck_2503_;
goto v_resetjp_2472_;
}
v_resetjp_2472_:
{
lean_object* v_toFunctor_2475_; lean_object* v_toSeq_2476_; lean_object* v_toSeqLeft_2477_; lean_object* v_toSeqRight_2478_; lean_object* v___x_2480_; uint8_t v_isShared_2481_; uint8_t v_isSharedCheck_2501_; 
v_toFunctor_2475_ = lean_ctor_get(v_toApplicative_2471_, 0);
v_toSeq_2476_ = lean_ctor_get(v_toApplicative_2471_, 2);
v_toSeqLeft_2477_ = lean_ctor_get(v_toApplicative_2471_, 3);
v_toSeqRight_2478_ = lean_ctor_get(v_toApplicative_2471_, 4);
v_isSharedCheck_2501_ = !lean_is_exclusive(v_toApplicative_2471_);
if (v_isSharedCheck_2501_ == 0)
{
lean_object* v_unused_2502_; 
v_unused_2502_ = lean_ctor_get(v_toApplicative_2471_, 1);
lean_dec(v_unused_2502_);
v___x_2480_ = v_toApplicative_2471_;
v_isShared_2481_ = v_isSharedCheck_2501_;
goto v_resetjp_2479_;
}
else
{
lean_inc(v_toSeqRight_2478_);
lean_inc(v_toSeqLeft_2477_);
lean_inc(v_toSeq_2476_);
lean_inc(v_toFunctor_2475_);
lean_dec(v_toApplicative_2471_);
v___x_2480_ = lean_box(0);
v_isShared_2481_ = v_isSharedCheck_2501_;
goto v_resetjp_2479_;
}
v_resetjp_2479_:
{
lean_object* v___f_2482_; lean_object* v___f_2483_; lean_object* v___f_2484_; lean_object* v___f_2485_; lean_object* v___x_2486_; lean_object* v___f_2487_; lean_object* v___f_2488_; lean_object* v___f_2489_; lean_object* v___x_2491_; 
v___f_2482_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__0));
v___f_2483_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__1));
lean_inc_ref(v_toFunctor_2475_);
v___f_2484_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2484_, 0, v_toFunctor_2475_);
v___f_2485_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2485_, 0, v_toFunctor_2475_);
v___x_2486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2486_, 0, v___f_2484_);
lean_ctor_set(v___x_2486_, 1, v___f_2485_);
v___f_2487_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2487_, 0, v_toSeqRight_2478_);
v___f_2488_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2488_, 0, v_toSeqLeft_2477_);
v___f_2489_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2489_, 0, v_toSeq_2476_);
if (v_isShared_2481_ == 0)
{
lean_ctor_set(v___x_2480_, 4, v___f_2487_);
lean_ctor_set(v___x_2480_, 3, v___f_2488_);
lean_ctor_set(v___x_2480_, 2, v___f_2489_);
lean_ctor_set(v___x_2480_, 1, v___f_2482_);
lean_ctor_set(v___x_2480_, 0, v___x_2486_);
v___x_2491_ = v___x_2480_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2500_; 
v_reuseFailAlloc_2500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2500_, 0, v___x_2486_);
lean_ctor_set(v_reuseFailAlloc_2500_, 1, v___f_2482_);
lean_ctor_set(v_reuseFailAlloc_2500_, 2, v___f_2489_);
lean_ctor_set(v_reuseFailAlloc_2500_, 3, v___f_2488_);
lean_ctor_set(v_reuseFailAlloc_2500_, 4, v___f_2487_);
v___x_2491_ = v_reuseFailAlloc_2500_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2493_; 
if (v_isShared_2474_ == 0)
{
lean_ctor_set(v___x_2473_, 1, v___f_2483_);
lean_ctor_set(v___x_2473_, 0, v___x_2491_);
v___x_2493_ = v___x_2473_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v___x_2491_);
lean_ctor_set(v_reuseFailAlloc_2499_, 1, v___f_2483_);
v___x_2493_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_1829__overap_2497_; lean_object* v___x_2498_; 
v___x_2494_ = l_StateRefT_x27_instMonad___redArg(v___x_2493_);
v___x_2495_ = lean_box(0);
v___x_2496_ = l_instInhabitedOfMonad___redArg(v___x_2494_, v___x_2495_);
v___x_1829__overap_2497_ = lean_panic_fn_borrowed(v___x_2496_, v_msg_2438_);
lean_dec(v___x_2496_);
lean_inc(v___y_2443_);
lean_inc_ref(v___y_2442_);
lean_inc(v___y_2441_);
lean_inc_ref(v___y_2440_);
lean_inc(v___y_2439_);
v___x_2498_ = lean_apply_6(v___x_1829__overap_2497_, v___y_2439_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2498_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2498_);
lean_dec_ref(v___x_2498_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___boxed(lean_object* v_msg_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_){
_start:
{
lean_object* v_res_2518_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(v_msg_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_);
v_res_2518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2518_, 0, _res.v0);
}
lean_dec(v___y_2516_);
lean_dec_ref(v___y_2515_);
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec(v___y_2512_);
return v_res_2518_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1(void){
_start:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; 
v___x_2520_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_2521_ = lean_unsigned_to_nat(61u);
v___x_2522_ = lean_unsigned_to_nat(305u);
v___x_2523_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0));
v___x_2524_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_2525_ = l_mkPanicMessageWithDecl(v___x_2524_, v___x_2523_, v___x_2522_, v___x_2521_, v___x_2520_);
return v___x_2525_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(lean_object* v_c_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_){
_start:
{
switch(lean_ptr_tag(v_c_2526_))
{
case 0:
{
lean_object* v_decl_2533_; lean_object* v_value_2534_; 
v_decl_2533_ = lean_ctor_get(v_c_2526_, 0);
v_value_2534_ = lean_ctor_get(v_decl_2533_, 3);
if (lean_obj_tag(v_value_2534_) == 11)
{
lean_object* v_k_2535_; lean_object* v_var_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; 
lean_inc_ref(v_value_2534_);
v_k_2535_ = lean_ctor_get(v_c_2526_, 1);
lean_inc_ref(v_k_2535_);
lean_dec_ref_known(v_c_2526_, 2);
v_var_2536_ = lean_ctor_get(v_value_2534_, 1);
lean_inc(v_var_2536_);
lean_dec_ref_known(v_value_2534_, 2);
v___x_2537_ = lean_st_ref_take(v_a_2527_);
v___x_2538_ = lean_box(0);
v___x_2539_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v___x_2537_, v_var_2536_, v___x_2538_);
v___x_2540_ = lean_st_ref_put(v_a_2527_, v___x_2539_);
v_c_2526_ = v_k_2535_;
goto _start;
}
else
{
lean_object* v_k_2543_; 
v_k_2543_ = lean_ctor_get(v_c_2526_, 1);
lean_inc_ref(v_k_2543_);
lean_dec_ref_known(v_c_2526_, 2);
v_c_2526_ = v_k_2543_;
goto _start;
}
}
case 2:
{
lean_object* v_decl_2546_; lean_object* v_k_2547_; lean_object* v_value_2548_; lean_object* v___y_2549_; uint8_t v___y_2550_; 
v_decl_2546_ = lean_ctor_get(v_c_2526_, 0);
lean_inc_ref(v_decl_2546_);
v_k_2547_ = lean_ctor_get(v_c_2526_, 1);
lean_inc_ref(v_k_2547_);
lean_dec_ref_known(v_c_2526_, 2);
v_value_2548_ = lean_ctor_get(v_decl_2546_, 4);
lean_inc_ref(v_value_2548_);
lean_dec_ref(v_decl_2546_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_value_2548_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_);
v___y_2549_ = _res.v0;
v___y_2550_ = _res.v1;
}
if (v___y_2550_ == 0)
{
lean_dec(v___y_2549_);
v_c_2526_ = v_k_2547_;
goto _start;
}
else
{
lean_dec_ref(v_k_2547_);
struct lean_results_1 _res = {v___y_2549_, v___y_2550_};
return _res;
}
}
case 3:
{
lean_object* v___x_2553_; uint8_t v_tag_2554_; 
lean_dec_ref_known(v_c_2526_, 2);
v___x_2553_ = lean_box(0);
v_tag_2554_ = 0;
struct lean_results_1 _res = {v___x_2553_, v_tag_2554_};
return _res;
}
case 4:
{
lean_object* v_cases_2555_; lean_object* v_alts_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; uint8_t v___x_2560_; 
v_cases_2555_ = lean_ctor_get(v_c_2526_, 0);
lean_inc_ref(v_cases_2555_);
lean_dec_ref_known(v_c_2526_, 1);
v_alts_2556_ = lean_ctor_get(v_cases_2555_, 3);
lean_inc_ref(v_alts_2556_);
lean_dec_ref(v_cases_2555_);
v___x_2557_ = lean_unsigned_to_nat(0u);
v___x_2558_ = lean_array_get_size(v_alts_2556_);
v___x_2559_ = lean_box(0);
v___x_2560_ = lean_nat_dec_lt(v___x_2557_, v___x_2558_);
if (v___x_2560_ == 0)
{
uint8_t v_tag_2561_; 
lean_dec_ref(v_alts_2556_);
v_tag_2561_ = 0;
struct lean_results_1 _res = {v___x_2559_, v_tag_2561_};
return _res;
}
else
{
size_t v___x_2562_; size_t v___x_2563_; lean_object* v___y_2564_; uint8_t v___y_2565_; 
v___x_2562_ = ((size_t)0ULL);
v___x_2563_ = lean_usize_of_nat(v___x_2558_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(v_alts_2556_, v___x_2562_, v___x_2563_, v___x_2559_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_);
v___y_2564_ = _res.v0;
v___y_2565_ = _res.v1;
}
lean_dec_ref(v_alts_2556_);
struct lean_results_1 _res = {v___y_2564_, v___y_2565_};
return _res;
}
}
case 5:
{
lean_object* v___x_2566_; uint8_t v_tag_2567_; 
lean_dec_ref_known(v_c_2526_, 1);
v___x_2566_ = lean_box(0);
v_tag_2567_ = 0;
struct lean_results_1 _res = {v___x_2566_, v_tag_2567_};
return _res;
}
case 6:
{
lean_object* v___x_2568_; uint8_t v_tag_2569_; 
lean_dec_ref_known(v_c_2526_, 1);
v___x_2568_ = lean_box(0);
v_tag_2569_ = 0;
struct lean_results_1 _res = {v___x_2568_, v_tag_2569_};
return _res;
}
case 8:
{
lean_object* v_k_2570_; 
v_k_2570_ = lean_ctor_get(v_c_2526_, 3);
lean_inc_ref(v_k_2570_);
lean_dec_ref_known(v_c_2526_, 4);
v_c_2526_ = v_k_2570_;
goto _start;
}
case 9:
{
lean_object* v_k_2573_; 
v_k_2573_ = lean_ctor_get(v_c_2526_, 5);
lean_inc_ref(v_k_2573_);
lean_dec_ref_known(v_c_2526_, 6);
v_c_2526_ = v_k_2573_;
goto _start;
}
case 14:
{
lean_object* v_k_2576_; 
v_k_2576_ = lean_ctor_get(v_c_2526_, 3);
lean_inc_ref(v_k_2576_);
lean_dec_ref_known(v_c_2526_, 4);
v_c_2526_ = v_k_2576_;
goto _start;
}
case 15:
{
lean_object* v___x_2579_; uint8_t v_tag_2580_; 
lean_dec_ref_known(v_c_2526_, 1);
v___x_2579_ = lean_box(0);
v_tag_2580_ = 0;
struct lean_results_1 _res = {v___x_2579_, v_tag_2580_};
return _res;
}
default: 
{
lean_object* v___x_2581_; 
lean_dec_ref(v_c_2526_);
v___x_2581_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(v___x_2581_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(lean_object* v_as_2584_, size_t v_i_2585_, size_t v_stop_2586_, lean_object* v_b_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_){
_start:
{
lean_object* v___y_2595_; uint8_t v___x_2602_; 
v___x_2602_ = lean_usize_dec_eq(v_i_2585_, v_stop_2586_);
if (v___x_2602_ == 0)
{
lean_object* v___x_2603_; 
v___x_2603_ = lean_array_uget_borrowed(v_as_2584_, v_i_2585_);
switch(lean_obj_tag(v___x_2603_))
{
case 0:
{
lean_object* v_code_2604_; 
v_code_2604_ = lean_ctor_get(v___x_2603_, 2);
lean_inc_ref(v_code_2604_);
v___y_2595_ = v_code_2604_;
goto v___jp_2594_;
}
case 1:
{
lean_object* v_code_2605_; 
v_code_2605_ = lean_ctor_get(v___x_2603_, 1);
lean_inc_ref(v_code_2605_);
v___y_2595_ = v_code_2605_;
goto v___jp_2594_;
}
case 2:
{
lean_object* v_code_2606_; 
v_code_2606_ = lean_ctor_get(v___x_2603_, 0);
lean_inc_ref(v_code_2606_);
v___y_2595_ = v_code_2606_;
goto v___jp_2594_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2607_; 
v_tag_2607_ = 0;
struct lean_results_1 _res = {v_b_2587_, v_tag_2607_};
return _res;
}
v___jp_2594_:
{
lean_object* v___y_2596_; uint8_t v___y_2597_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v___y_2595_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_);
v___y_2596_ = _res.v0;
v___y_2597_ = _res.v1;
}
if (v___y_2597_ == 0)
{
size_t v___x_2598_; size_t v___x_2599_; 
v___x_2598_ = ((size_t)1ULL);
v___x_2599_ = lean_usize_add(v_i_2585_, v___x_2598_);
v_i_2585_ = v___x_2599_;
v_b_2587_ = v___y_2596_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2596_, v___y_2597_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0___boxed(lean_object* v_as_2608_, lean_object* v_i_2609_, lean_object* v_stop_2610_, lean_object* v_b_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_){
_start:
{
size_t v_i_boxed_2618_; size_t v_stop_boxed_2619_; lean_object* v_res_2620_; 
v_i_boxed_2618_ = lean_unbox_usize(v_i_2609_);
lean_dec(v_i_2609_);
v_stop_boxed_2619_ = lean_unbox_usize(v_stop_2610_);
lean_dec(v_stop_2610_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(v_as_2608_, v_i_boxed_2618_, v_stop_boxed_2619_, v_b_2611_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
v_res_2620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2620_, 0, _res.v0);
}
lean_dec(v___y_2616_);
lean_dec_ref(v___y_2615_);
lean_dec(v___y_2614_);
lean_dec_ref(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec_ref(v_as_2608_);
return v_res_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___boxed(lean_object* v_c_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_){
_start:
{
lean_object* v_res_2628_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_c_2621_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_, v_a_2626_);
v_res_2628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2628_, 0, _res.v0);
}
lean_dec(v_a_2626_);
lean_dec_ref(v_a_2625_);
lean_dec(v_a_2624_);
lean_dec_ref(v_a_2623_);
lean_dec(v_a_2622_);
return v_res_2628_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2629_; 
v___x_2629_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2629_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; 
v___x_2630_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0);
v___x_2631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2630_);
return v___x_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg(){
_start:
{
lean_object* v___x_2633_; 
v___x_2633_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1);
return v___x_2633_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___boxed(lean_object* v___dummy_2634_){
_start:
{
lean_object* v_res_2635_; 
v_res_2635_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg();
return v_res_2635_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2636_; 
v___x_2636_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg();
return v___x_2636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0(lean_object* v_00_u03b2_2637_){
_start:
{
lean_object* v___x_2638_; 
v___x_2638_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
return v___x_2638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(lean_object* v_f_2639_, lean_object* v_v_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_){
_start:
{
if (lean_ptr_tag(v_v_2640_) == 0)
{
lean_object* v_code_2647_; lean_object* v___x_2649_; uint8_t v_isShared_2650_; uint8_t v_isSharedCheck_2659_; 
v_code_2647_ = lean_ctor_get(v_v_2640_, 0);
v_isSharedCheck_2659_ = !lean_is_exclusive(v_v_2640_);
if (v_isSharedCheck_2659_ == 0)
{
v___x_2649_ = v_v_2640_;
v_isShared_2650_ = v_isSharedCheck_2659_;
goto v_resetjp_2648_;
}
else
{
lean_inc(v_code_2647_);
lean_dec(v_v_2640_);
v___x_2649_ = lean_box(0);
v_isShared_2650_ = v_isSharedCheck_2659_;
goto v_resetjp_2648_;
}
v_resetjp_2648_:
{
lean_object* v___x_2651_; 
lean_inc(v___y_2645_);
lean_inc_ref(v___y_2644_);
lean_inc(v___y_2643_);
lean_inc_ref(v___y_2642_);
lean_inc_ref(v___y_2641_);
v___x_2651_ = lean_apply_7(v_f_2639_, v_code_2647_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, lean_box(0));
if (lean_ptr_tag(v___x_2651_) == 0)
{
lean_object* v_a_2652_; lean_object* v___x_2654_; 
v_a_2652_ = lean_ctor_get(v___x_2651_, 0);
lean_inc(v_a_2652_);
lean_dec_ref_known(v___x_2651_, 1);
if (v_isShared_2650_ == 0)
{
lean_ctor_set(v___x_2649_, 0, v_a_2652_);
v___x_2654_ = v___x_2649_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v_a_2652_);
v___x_2654_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
uint8_t v_tag_2655_; 
v_tag_2655_ = 0;
struct lean_results_1 _res = {v___x_2654_, v_tag_2655_};
return _res;
}
}
else
{
lean_object* v_a_2657_; uint8_t v_tag_2658_; 
lean_del_object(v___x_2649_);
v_a_2657_ = lean_ctor_get(v___x_2651_, 0);
lean_inc(v_a_2657_);
lean_dec_ref_known(v___x_2651_, 1);
v_tag_2658_ = 1;
struct lean_results_1 _res = {v_a_2657_, v_tag_2658_};
return _res;
}
}
}
else
{
uint8_t v_tag_2660_; 
lean_dec_ref(v_f_2639_);
v_tag_2660_ = 0;
struct lean_results_1 _res = {v_v_2640_, v_tag_2660_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg___boxed(lean_object* v_f_2661_, lean_object* v_v_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_){
_start:
{
lean_object* v_res_2669_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v_f_2661_, v_v_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v_res_2669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2669_, 0, _res.v0);
}
lean_dec(v___y_2667_);
lean_dec_ref(v___y_2666_);
lean_dec(v___y_2665_);
lean_dec_ref(v___y_2664_);
lean_dec_ref(v___y_2663_);
return v_res_2669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(uint8_t v_pu_2670_, lean_object* v_f_2671_, lean_object* v_v_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v_f_2671_, v_v_2672_, v___y_2673_, v___y_2674_, v___y_2675_, v___y_2676_, v___y_2677_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___boxed(lean_object* v_pu_2681_, lean_object* v_f_2682_, lean_object* v_v_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_){
_start:
{
uint8_t v_pu_boxed_2690_; lean_object* v_res_2691_; 
v_pu_boxed_2690_ = lean_unbox(v_pu_2681_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(v_pu_boxed_2690_, v_f_2682_, v_v_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
v_res_2691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2691_, 0, _res.v0);
}
lean_dec(v___y_2688_);
lean_dec_ref(v___y_2687_);
lean_dec(v___y_2686_);
lean_dec_ref(v___y_2685_);
lean_dec_ref(v___y_2684_);
return v_res_2691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(lean_object* v_code_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_){
_start:
{
lean_object* v_alreadyFound_2700_; uint8_t v_relaxedReuse_2701_; lean_object* v_ownedness_2702_; lean_object* v___y_2703_; lean_object* v___y_2704_; lean_object* v___y_2705_; lean_object* v___y_2706_; uint8_t v_relaxedReuse_2710_; 
v_relaxedReuse_2710_ = lean_ctor_get_uint8(v___y_2693_, sizeof(void*)*2);
if (v_relaxedReuse_2710_ == 0)
{
lean_object* v_ownedness_2711_; lean_object* v___x_2712_; 
v_ownedness_2711_ = lean_ctor_get(v___y_2693_, 1);
v___x_2712_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v_alreadyFound_2700_ = v___x_2712_;
v_relaxedReuse_2701_ = v_relaxedReuse_2710_;
v_ownedness_2702_ = v_ownedness_2711_;
v___y_2703_ = v___y_2694_;
v___y_2704_ = v___y_2695_;
v___y_2705_ = v___y_2696_;
v___y_2706_ = v___y_2697_;
goto v___jp_2699_;
}
else
{
lean_object* v_ownedness_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___y_2716_; uint8_t v___y_2717_; 
v_ownedness_2713_ = lean_ctor_get(v___y_2693_, 1);
v___x_2714_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v___x_2715_ = lean_st_mk_ref(v___x_2714_);
lean_inc_ref(v_code_2692_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_code_2692_, v___x_2715_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_);
v___y_2716_ = _res.v0;
v___y_2717_ = _res.v1;
}
if (v___y_2717_ == 0)
{
lean_object* v___x_2718_; 
lean_dec(v___y_2716_);
v___x_2718_ = lean_st_ref_get(v___x_2715_);
lean_dec(v___x_2715_);
v_alreadyFound_2700_ = v___x_2718_;
v_relaxedReuse_2701_ = v_relaxedReuse_2710_;
v_ownedness_2702_ = v_ownedness_2713_;
v___y_2703_ = v___y_2694_;
v___y_2704_ = v___y_2695_;
v___y_2705_ = v___y_2696_;
v___y_2706_ = v___y_2697_;
goto v___jp_2699_;
}
else
{
uint8_t v_tag_2719_; 
lean_dec(v___x_2715_);
lean_dec_ref(v_code_2692_);
v_tag_2719_ = 1;
struct lean_results_1 _res = {v___y_2716_, v_tag_2719_};
return _res;
}
}
v___jp_2699_:
{
lean_object* v___x_2707_; lean_object* v___y_2708_; uint8_t v___y_2709_; 
lean_inc_ref(v_ownedness_2702_);
v___x_2707_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2707_, 0, v_alreadyFound_2700_);
lean_ctor_set(v___x_2707_, 1, v_ownedness_2702_);
lean_ctor_set_uint8(v___x_2707_, sizeof(void*)*2, v_relaxedReuse_2701_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_code_2692_, v___x_2707_, v___y_2703_, v___y_2704_, v___y_2705_, v___y_2706_);
v___y_2708_ = _res.v0;
v___y_2709_ = _res.v1;
}
lean_dec_ref_known(v___x_2707_, 2);
struct lean_results_1 _res = {v___y_2708_, v___y_2709_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0___boxed(lean_object* v_code_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
lean_object* v_res_2727_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(v_code_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_);
v_res_2727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2727_, 0, _res.v0);
}
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
lean_dec_ref(v___y_2721_);
return v_res_2727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(lean_object* v_decl_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_){
_start:
{
lean_object* v_toSignature_2736_; lean_object* v_value_2737_; uint8_t v_recursive_2738_; lean_object* v_inlineAttr_x3f_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2751_; 
v_toSignature_2736_ = lean_ctor_get(v_decl_2729_, 0);
v_value_2737_ = lean_ctor_get(v_decl_2729_, 1);
v_recursive_2738_ = lean_ctor_get_uint8(v_decl_2729_, sizeof(void*)*3);
v_inlineAttr_x3f_2739_ = lean_ctor_get(v_decl_2729_, 2);
v_isSharedCheck_2751_ = !lean_is_exclusive(v_decl_2729_);
if (v_isSharedCheck_2751_ == 0)
{
v___x_2741_ = v_decl_2729_;
v_isShared_2742_ = v_isSharedCheck_2751_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_inlineAttr_x3f_2739_);
lean_inc(v_value_2737_);
lean_inc(v_toSignature_2736_);
lean_dec(v_decl_2729_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2751_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v___f_2743_; lean_object* v___y_2744_; uint8_t v___y_2745_; 
v___f_2743_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v___f_2743_, v_value_2737_, v_a_2730_, v_a_2731_, v_a_2732_, v_a_2733_, v_a_2734_);
v___y_2744_ = _res.v0;
v___y_2745_ = _res.v1;
}
if (v___y_2745_ == 0)
{
lean_object* v___x_2747_; 
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 1, v___y_2744_);
v___x_2747_ = v___x_2741_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2749_; 
v_reuseFailAlloc_2749_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2749_, 0, v_toSignature_2736_);
lean_ctor_set(v_reuseFailAlloc_2749_, 1, v___y_2744_);
lean_ctor_set(v_reuseFailAlloc_2749_, 2, v_inlineAttr_x3f_2739_);
lean_ctor_set_uint8(v_reuseFailAlloc_2749_, sizeof(void*)*3, v_recursive_2738_);
v___x_2747_ = v_reuseFailAlloc_2749_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
uint8_t v_tag_2748_; 
v_tag_2748_ = 0;
struct lean_results_1 _res = {v___x_2747_, v_tag_2748_};
return _res;
}
}
else
{
uint8_t v_tag_2750_; 
lean_del_object(v___x_2741_);
lean_dec(v_inlineAttr_x3f_2739_);
lean_dec_ref(v_toSignature_2736_);
v_tag_2750_ = 1;
struct lean_results_1 _res = {v___y_2744_, v_tag_2750_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___boxed(lean_object* v_decl_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_){
_start:
{
lean_object* v_res_2759_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v_decl_2752_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_, v_a_2757_);
v_res_2759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2759_, 0, _res.v0);
}
lean_dec(v_a_2757_);
lean_dec_ref(v_a_2756_);
lean_dec(v_a_2755_);
lean_dec_ref(v_a_2754_);
lean_dec_ref(v_a_2753_);
return v_res_2759_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(lean_object* v_decl_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_){
_start:
{
lean_object* v___y_2766_; uint8_t v___y_2767_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_2761_);
v___y_2766_ = _res.v0;
v___y_2767_ = _res.v1;
}
if (v___y_2767_ == 0)
{
uint8_t v_resetReuse_2768_; 
v_resetReuse_2768_ = lean_ctor_get_uint8(v___y_2766_, sizeof(void*)*4 + 2);
lean_dec(v___y_2766_);
if (v_resetReuse_2768_ == 0)
{
uint8_t v_tag_2769_; 
v_tag_2769_ = 0;
struct lean_results_1 _res = {v_decl_2760_, v_tag_2769_};
return _res;
}
else
{
lean_object* v___y_2770_; uint8_t v___y_2771_; 
lean_inc_ref(v_decl_2760_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_analyzePropagatedBorrows(v_decl_2760_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_);
v___y_2770_ = _res.v0;
v___y_2771_ = _res.v1;
}
if (v___y_2771_ == 0)
{
lean_object* v___y_2772_; uint8_t v___y_2773_; 
lean_inc(v___y_2770_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_applyOwnedness(v_decl_2760_, v___y_2770_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_);
v___y_2772_ = _res.v0;
v___y_2773_ = _res.v1;
}
if (v___y_2773_ == 0)
{
lean_object* v___x_2774_; uint8_t v___x_2775_; lean_object* v___x_2776_; lean_object* v___y_2777_; uint8_t v___y_2778_; 
v___x_2774_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v___x_2775_ = 0;
lean_inc(v___y_2770_);
v___x_2776_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2776_, 0, v___x_2774_);
lean_ctor_set(v___x_2776_, 1, v___y_2770_);
lean_ctor_set_uint8(v___x_2776_, sizeof(void*)*2, v___x_2775_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v___y_2772_, v___x_2776_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_);
v___y_2777_ = _res.v0;
v___y_2778_ = _res.v1;
}
lean_dec_ref_known(v___x_2776_, 2);
if (v___y_2778_ == 0)
{
lean_object* v___x_2779_; lean_object* v___y_2780_; uint8_t v___y_2781_; 
v___x_2779_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2779_, 0, v___x_2774_);
lean_ctor_set(v___x_2779_, 1, v___y_2770_);
lean_ctor_set_uint8(v___x_2779_, sizeof(void*)*2, v_resetReuse_2768_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v___y_2777_, v___x_2779_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_);
v___y_2780_ = _res.v0;
v___y_2781_ = _res.v1;
}
lean_dec_ref_known(v___x_2779_, 2);
struct lean_results_1 _res = {v___y_2780_, v___y_2781_};
return _res;
}
else
{
lean_dec(v___y_2770_);
struct lean_results_1 _res = {v___y_2777_, v___y_2778_};
return _res;
}
}
else
{
lean_dec(v___y_2770_);
struct lean_results_1 _res = {v___y_2772_, v___y_2773_};
return _res;
}
}
else
{
uint8_t v_tag_2782_; 
lean_dec_ref(v_decl_2760_);
v_tag_2782_ = 1;
struct lean_results_1 _res = {v___y_2770_, v_tag_2782_};
return _res;
}
}
}
else
{
uint8_t v_tag_2783_; 
lean_dec_ref(v_decl_2760_);
v_tag_2783_ = 1;
struct lean_results_1 _res = {v___y_2766_, v_tag_2783_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse___boxed(lean_object* v_decl_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_){
_start:
{
lean_object* v_res_2790_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(v_decl_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_);
v_res_2790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2790_, 0, _res.v0);
}
lean_dec(v_a_2788_);
lean_dec_ref(v_a_2787_);
lean_dec(v_a_2786_);
lean_dec_ref(v_a_2785_);
return v_res_2790_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_insertResetReuse___closed__3(void){
_start:
{
lean_object* v___x_2795_; lean_object* v___x_2796_; uint8_t v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2795_ = lean_unsigned_to_nat(0u);
v___x_2796_ = ((lean_object*)(l_Lean_Compiler_LCNF_insertResetReuse___closed__2));
v___x_2797_ = 2;
v___x_2798_ = ((lean_object*)(l_Lean_Compiler_LCNF_insertResetReuse___closed__1));
v___x_2799_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_2798_, v___x_2797_, v___x_2796_, v___x_2795_);
return v___x_2799_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_insertResetReuse(void){
_start:
{
lean_object* v___x_2800_; 
v___x_2800_ = lean_obj_once(&l_Lean_Compiler_LCNF_insertResetReuse___closed__3, &l_Lean_Compiler_LCNF_insertResetReuse___closed__3_once, _init_l_Lean_Compiler_LCNF_insertResetReuse___closed__3);
return v___x_2800_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; 
v___x_2856_ = lean_unsigned_to_nat(2506150707u);
v___x_2857_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_2858_ = l_Lean_Name_num___override(v___x_2857_, v___x_2856_);
return v___x_2858_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; 
v___x_2860_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_2861_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_2862_ = l_Lean_Name_str___override(v___x_2861_, v___x_2860_);
return v___x_2862_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2864_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_2865_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_2866_ = l_Lean_Name_str___override(v___x_2865_, v___x_2864_);
return v___x_2866_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; 
v___x_2867_ = lean_unsigned_to_nat(2u);
v___x_2868_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_2869_ = l_Lean_Name_num___override(v___x_2868_, v___x_2867_);
return v___x_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2871_; uint8_t v___x_2872_; lean_object* v___x_2873_; 
v___x_2871_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_2872_ = 1;
v___x_2873_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_2871_, v___x_2872_, v___x_2873_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2____boxed(lean_object* v_a_2876_){
_start:
{
lean_object* v_res_2877_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_();
v_res_2877_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2877_, 0, _res.v0);
}
return v_res_2877_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_LiveVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PropagateBorrow(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ResetReuse(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_LiveVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PropagateBorrow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_insertResetReuse = _init_l_Lean_Compiler_LCNF_insertResetReuse();
lean_mark_persistent(l_Lean_Compiler_LCNF_insertResetReuse);
res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ResetReuse(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_LiveVars(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PropagateBorrow(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ResetReuse(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_LiveVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PropagateBorrow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ResetReuse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ResetReuse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ResetReuse(builtin);
}
#ifdef __cplusplus
}
#endif
