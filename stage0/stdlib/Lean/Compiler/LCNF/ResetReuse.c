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
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Nat_isPossibleRef(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_isReturnOf___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqCtorInfo_beq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn(lean_object* v_info_7_, lean_object* v_args_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v_cidx_18_; lean_object* v_size_19_; lean_object* v_usize_20_; lean_object* v_ssize_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v_cidx_18_ = lean_ctor_get(v_info_7_, 1);
v_size_19_ = lean_ctor_get(v_info_7_, 2);
v_usize_20_ = lean_ctor_get(v_info_7_, 3);
v_ssize_21_ = lean_ctor_get(v_info_7_, 4);
v___x_22_ = lean_unsigned_to_nat(1u);
v___x_23_ = lean_nat_dec_eq(v_size_19_, v___x_22_);
if (v___x_23_ == 0)
{
uint8_t v_tag_24_; lean_object* v___x_25_; 
v_tag_24_ = 0;
v___x_25_ = lean_box(v___x_23_);
struct lean_results_1 _res = {v___x_25_, v_tag_24_};
return _res;
}
else
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = lean_unsigned_to_nat(0u);
v___x_27_ = lean_nat_dec_eq(v_usize_20_, v___x_26_);
if (v___x_27_ == 0)
{
uint8_t v_tag_28_; lean_object* v___x_29_; 
v_tag_28_ = 0;
v___x_29_ = lean_box(v___x_27_);
struct lean_results_1 _res = {v___x_29_, v_tag_28_};
return _res;
}
else
{
uint8_t v___x_30_; 
v___x_30_ = lean_nat_dec_eq(v_ssize_21_, v___x_26_);
if (v___x_30_ == 0)
{
uint8_t v_tag_31_; lean_object* v___x_32_; 
v_tag_31_ = 0;
v___x_32_ = lean_box(v___x_30_);
struct lean_results_1 _res = {v___x_32_, v_tag_31_};
return _res;
}
else
{
lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_33_ = lean_array_get_size(v_args_8_);
v___x_34_ = lean_nat_dec_eq(v___x_33_, v___x_22_);
if (v___x_34_ == 0)
{
goto v___jp_14_;
}
else
{
lean_object* v___x_35_; 
v___x_35_ = lean_array_fget_borrowed(v_args_8_, v___x_26_);
if (lean_obj_tag(v___x_35_) == 1)
{
lean_object* v_fvarId_36_; lean_object* v___y_37_; uint8_t v___y_38_; 
v_fvarId_36_ = lean_ctor_get(v___x_35_, 0);
lean_inc(v_fvarId_36_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_36_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
uint8_t v___y_40_; uint8_t v___x_77_; 
v___x_77_ = lean_nat_dec_eq(v_cidx_18_, v___x_26_);
if (v___x_77_ == 0)
{
lean_dec(v___y_37_);
v___y_40_ = v___x_77_;
goto v___jp_39_;
}
else
{
lean_object* v___x_78_; uint8_t v___x_79_; 
v___x_78_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__2, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___closed__2);
v___x_79_ = lean_expr_eqv(v___y_37_, v___x_78_);
lean_dec(v___y_37_);
if (v___x_79_ == 0)
{
v___y_40_ = v___x_79_;
goto v___jp_39_;
}
else
{
uint8_t v_tag_80_; lean_object* v___x_81_; 
v_tag_80_ = 0;
v___x_81_ = lean_box(v___x_27_);
struct lean_results_1 _res = {v___x_81_, v_tag_80_};
return _res;
}
}
v___jp_39_:
{
uint8_t v___x_41_; lean_object* v___y_42_; uint8_t v___y_43_; 
v___x_41_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_41_, v_fvarId_36_, v_a_10_);
v___y_42_ = _res.v0;
v___y_43_ = _res.v1;
}
if (v___y_43_ == 0)
{
if (lean_obj_tag(v___y_42_) == 1)
{
lean_object* v_val_44_; 
v_val_44_ = lean_ctor_get(v___y_42_, 0);
lean_inc(v_val_44_);
lean_dec_ref_known(v___y_42_, 1);
switch(lean_obj_tag(v_val_44_))
{
case 5:
{
lean_object* v_i_45_; lean_object* v_args_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v_i_45_ = lean_ctor_get(v_val_44_, 0);
lean_inc_ref(v_i_45_);
v_args_46_ = lean_ctor_get(v_val_44_, 1);
lean_inc_ref(v_args_46_);
lean_dec_ref_known(v_val_44_, 2);
v___x_47_ = lean_array_get_size(v_args_46_);
lean_dec_ref(v_args_46_);
v___x_48_ = lean_nat_dec_eq(v___x_47_, v___x_26_);
if (v___x_48_ == 0)
{
uint8_t v_tag_49_; lean_object* v___x_50_; 
lean_dec_ref(v_i_45_);
v_tag_49_ = 0;
v___x_50_ = lean_box(v___y_40_);
struct lean_results_1 _res = {v___x_50_, v_tag_49_};
return _res;
}
else
{
lean_object* v_size_51_; lean_object* v_usize_52_; lean_object* v_ssize_53_; uint8_t v___x_54_; 
v_size_51_ = lean_ctor_get(v_i_45_, 2);
lean_inc(v_size_51_);
v_usize_52_ = lean_ctor_get(v_i_45_, 3);
lean_inc(v_usize_52_);
v_ssize_53_ = lean_ctor_get(v_i_45_, 4);
lean_inc(v_ssize_53_);
lean_dec_ref(v_i_45_);
v___x_54_ = lean_nat_dec_eq(v_size_51_, v___x_26_);
lean_dec(v_size_51_);
if (v___x_54_ == 0)
{
uint8_t v_tag_55_; lean_object* v___x_56_; 
lean_dec(v_ssize_53_);
lean_dec(v_usize_52_);
v_tag_55_ = 0;
v___x_56_ = lean_box(v___x_54_);
struct lean_results_1 _res = {v___x_56_, v_tag_55_};
return _res;
}
else
{
uint8_t v___x_57_; 
v___x_57_ = lean_nat_dec_eq(v_usize_52_, v___x_26_);
lean_dec(v_usize_52_);
if (v___x_57_ == 0)
{
uint8_t v_tag_58_; lean_object* v___x_59_; 
lean_dec(v_ssize_53_);
v_tag_58_ = 0;
v___x_59_ = lean_box(v___x_57_);
struct lean_results_1 _res = {v___x_59_, v_tag_58_};
return _res;
}
else
{
uint8_t v___x_60_; uint8_t v_tag_61_; lean_object* v___x_62_; 
v___x_60_ = lean_nat_dec_eq(v_ssize_53_, v___x_26_);
lean_dec(v_ssize_53_);
v_tag_61_ = 0;
v___x_62_ = lean_box(v___x_60_);
struct lean_results_1 _res = {v___x_62_, v_tag_61_};
return _res;
}
}
}
}
case 0:
{
lean_object* v_value_63_; 
v_value_63_ = lean_ctor_get(v_val_44_, 0);
lean_inc_ref(v_value_63_);
lean_dec_ref_known(v_val_44_, 1);
if (lean_ptr_tag(v_value_63_) == 0)
{
lean_object* v_val_64_; uint8_t v___x_65_; 
v_val_64_ = lean_ctor_get(v_value_63_, 0);
lean_inc(v_val_64_);
lean_dec_ref_known(v_value_63_, 1);
v___x_65_ = l_Lean_Compiler_LCNF_Nat_isPossibleRef(v_val_64_);
lean_dec(v_val_64_);
if (v___x_65_ == 0)
{
uint8_t v_tag_66_; lean_object* v___x_67_; 
v_tag_66_ = 0;
v___x_67_ = lean_box(v___x_30_);
struct lean_results_1 _res = {v___x_67_, v_tag_66_};
return _res;
}
else
{
uint8_t v_tag_68_; lean_object* v___x_69_; 
v_tag_68_ = 0;
v___x_69_ = lean_box(v___y_40_);
struct lean_results_1 _res = {v___x_69_, v_tag_68_};
return _res;
}
}
else
{
uint8_t v_tag_70_; lean_object* v___x_71_; 
lean_dec_ref(v_value_63_);
v_tag_70_ = 0;
v___x_71_ = lean_box(v___y_40_);
struct lean_results_1 _res = {v___x_71_, v_tag_70_};
return _res;
}
}
default: 
{
uint8_t v_tag_72_; lean_object* v___x_73_; 
lean_dec(v_val_44_);
v_tag_72_ = 0;
v___x_73_ = lean_box(v___y_40_);
struct lean_results_1 _res = {v___x_73_, v_tag_72_};
return _res;
}
}
}
else
{
uint8_t v_tag_74_; lean_object* v___x_75_; 
lean_dec(v___y_42_);
v_tag_74_ = 0;
v___x_75_ = lean_box(v___y_40_);
struct lean_results_1 _res = {v___x_75_, v_tag_74_};
return _res;
}
}
else
{
uint8_t v_tag_76_; 
v_tag_76_ = 1;
struct lean_results_1 _res = {v___y_42_, v_tag_76_};
return _res;
}
}
}
else
{
uint8_t v_tag_82_; 
v_tag_82_ = 1;
struct lean_results_1 _res = {v___y_37_, v_tag_82_};
return _res;
}
}
else
{
goto v___jp_14_;
}
}
}
}
}
v___jp_14_:
{
uint8_t v___x_15_; uint8_t v_tag_16_; lean_object* v___x_17_; 
v___x_15_ = 0;
v_tag_16_ = 0;
v___x_17_ = lean_box(v___x_15_);
struct lean_results_1 _res = {v___x_17_, v_tag_16_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn___boxed(lean_object* v_info_83_, lean_object* v_args_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn(v_info_83_, v_args_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec_ref(v_args_84_);
lean_dec_ref(v_info_83_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(lean_object* v_c_u2081_91_, lean_object* v_c_u2082_92_, lean_object* v_a_93_){
_start:
{
lean_object* v_name_95_; lean_object* v_size_96_; lean_object* v_usize_97_; lean_object* v_ssize_98_; lean_object* v_name_99_; lean_object* v_size_100_; lean_object* v_usize_101_; lean_object* v_ssize_102_; uint8_t v___x_103_; 
v_name_95_ = lean_ctor_get(v_c_u2081_91_, 0);
v_size_96_ = lean_ctor_get(v_c_u2081_91_, 2);
v_usize_97_ = lean_ctor_get(v_c_u2081_91_, 3);
v_ssize_98_ = lean_ctor_get(v_c_u2081_91_, 4);
v_name_99_ = lean_ctor_get(v_c_u2082_92_, 0);
v_size_100_ = lean_ctor_get(v_c_u2082_92_, 2);
v_usize_101_ = lean_ctor_get(v_c_u2082_92_, 3);
v_ssize_102_ = lean_ctor_get(v_c_u2082_92_, 4);
v___x_103_ = lean_nat_dec_eq(v_size_96_, v_size_100_);
if (v___x_103_ == 0)
{
uint8_t v_tag_104_; lean_object* v___x_105_; 
v_tag_104_ = 0;
v___x_105_ = lean_box(v___x_103_);
struct lean_results_1 _res = {v___x_105_, v_tag_104_};
return _res;
}
else
{
uint8_t v___x_106_; 
v___x_106_ = lean_nat_dec_eq(v_usize_97_, v_usize_101_);
if (v___x_106_ == 0)
{
uint8_t v_tag_107_; lean_object* v___x_108_; 
v_tag_107_ = 0;
v___x_108_ = lean_box(v___x_106_);
struct lean_results_1 _res = {v___x_108_, v_tag_107_};
return _res;
}
else
{
uint8_t v___x_109_; 
v___x_109_ = lean_nat_dec_eq(v_ssize_98_, v_ssize_102_);
if (v___x_109_ == 0)
{
uint8_t v_tag_110_; lean_object* v___x_111_; 
v_tag_110_ = 0;
v___x_111_ = lean_box(v___x_109_);
struct lean_results_1 _res = {v___x_111_, v_tag_110_};
return _res;
}
else
{
uint8_t v_relaxedReuse_112_; 
v_relaxedReuse_112_ = lean_ctor_get_uint8(v_a_93_, sizeof(void*)*2);
if (v_relaxedReuse_112_ == 0)
{
lean_object* v___x_113_; lean_object* v___x_114_; uint8_t v___x_115_; uint8_t v_tag_116_; lean_object* v___x_117_; 
v___x_113_ = l_Lean_Name_getPrefix(v_name_95_);
v___x_114_ = l_Lean_Name_getPrefix(v_name_99_);
v___x_115_ = lean_name_eq(v___x_113_, v___x_114_);
lean_dec(v___x_114_);
lean_dec(v___x_113_);
v_tag_116_ = 0;
v___x_117_ = lean_box(v___x_115_);
struct lean_results_1 _res = {v___x_117_, v_tag_116_};
return _res;
}
else
{
uint8_t v_tag_118_; lean_object* v___x_119_; 
v_tag_118_ = 0;
v___x_119_ = lean_box(v_relaxedReuse_112_);
struct lean_results_1 _res = {v___x_119_, v_tag_118_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg___boxed(lean_object* v_c_u2081_120_, lean_object* v_c_u2082_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v_res_124_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_c_u2081_120_, v_c_u2082_121_, v_a_122_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
lean_dec_ref(v_a_122_);
lean_dec_ref(v_c_u2082_121_);
lean_dec_ref(v_c_u2081_120_);
return v_res_124_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(lean_object* v_c_u2081_125_, lean_object* v_c_u2082_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
return l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_c_u2081_125_, v_c_u2082_126_, v_a_127_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___boxed(lean_object* v_c_u2081_135_, lean_object* v_c_u2082_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(v_c_u2081_135_, v_c_u2082_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v_res_143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_143_, 0, _res.v0);
}
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec_ref(v_a_137_);
lean_dec_ref(v_c_u2082_136_);
lean_dec_ref(v_c_u2081_135_);
return v_res_143_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0(lean_object* v_msg_145_){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_147_ = lean_panic_fn_borrowed(v___x_146_, v_msg_145_);
return v___x_147_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0(void){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = l_instMonadEIO___redArg();
return v___x_148_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(lean_object* v_msg_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v_toApplicative_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_197_; 
v___x_158_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_159_ = l_StateRefT_x27_instMonad___redArg(v___x_158_);
v_toApplicative_160_ = lean_ctor_get(v___x_159_, 0);
v_isSharedCheck_197_ = !lean_is_exclusive(v___x_159_);
if (v_isSharedCheck_197_ == 0)
{
lean_object* v_unused_198_; 
v_unused_198_ = lean_ctor_get(v___x_159_, 1);
lean_dec(v_unused_198_);
v___x_162_ = v___x_159_;
v_isShared_163_ = v_isSharedCheck_197_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_toApplicative_160_);
lean_dec(v___x_159_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_197_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v_toFunctor_164_; lean_object* v_toSeq_165_; lean_object* v_toSeqLeft_166_; lean_object* v_toSeqRight_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_195_; 
v_toFunctor_164_ = lean_ctor_get(v_toApplicative_160_, 0);
v_toSeq_165_ = lean_ctor_get(v_toApplicative_160_, 2);
v_toSeqLeft_166_ = lean_ctor_get(v_toApplicative_160_, 3);
v_toSeqRight_167_ = lean_ctor_get(v_toApplicative_160_, 4);
v_isSharedCheck_195_ = !lean_is_exclusive(v_toApplicative_160_);
if (v_isSharedCheck_195_ == 0)
{
lean_object* v_unused_196_; 
v_unused_196_ = lean_ctor_get(v_toApplicative_160_, 1);
lean_dec(v_unused_196_);
v___x_169_ = v_toApplicative_160_;
v_isShared_170_ = v_isSharedCheck_195_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_toSeqRight_167_);
lean_inc(v_toSeqLeft_166_);
lean_inc(v_toSeq_165_);
lean_inc(v_toFunctor_164_);
lean_dec(v_toApplicative_160_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_195_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___f_171_; lean_object* v___f_172_; lean_object* v___f_173_; lean_object* v___f_174_; lean_object* v___x_175_; lean_object* v___f_176_; lean_object* v___f_177_; lean_object* v___f_178_; lean_object* v___x_180_; 
v___f_171_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_172_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_164_);
v___f_173_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_173_, 0, v_toFunctor_164_);
v___f_174_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_174_, 0, v_toFunctor_164_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v___f_173_);
lean_ctor_set(v___x_175_, 1, v___f_174_);
v___f_176_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_176_, 0, v_toSeqRight_167_);
v___f_177_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_177_, 0, v_toSeqLeft_166_);
v___f_178_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_178_, 0, v_toSeq_165_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 4, v___f_176_);
lean_ctor_set(v___x_169_, 3, v___f_177_);
lean_ctor_set(v___x_169_, 2, v___f_178_);
lean_ctor_set(v___x_169_, 1, v___f_171_);
lean_ctor_set(v___x_169_, 0, v___x_175_);
v___x_180_ = v___x_169_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v___f_171_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v___f_178_);
lean_ctor_set(v_reuseFailAlloc_194_, 3, v___f_177_);
lean_ctor_set(v_reuseFailAlloc_194_, 4, v___f_176_);
v___x_180_ = v_reuseFailAlloc_194_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
lean_object* v___x_182_; 
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 1, v___f_172_);
lean_ctor_set(v___x_162_, 0, v___x_180_);
v___x_182_ = v___x_162_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v___f_172_);
v___x_182_ = v_reuseFailAlloc_193_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___f_189_; lean_object* v___f_190_; lean_object* v___x_3364__overap_191_; lean_object* v___x_192_; 
v___x_183_ = l_StateRefT_x27_instMonad___redArg(v___x_182_);
v___x_184_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_185_ = 0;
v___x_186_ = lean_box(v___x_185_);
v___x_187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_187_, 0, v___x_184_);
lean_ctor_set(v___x_187_, 1, v___x_186_);
v___x_188_ = l_instInhabitedOfMonad___redArg(v___x_183_, v___x_187_);
v___f_189_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_189_, 0, v___x_188_);
v___f_190_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_190_, 0, v___f_189_);
v___x_3364__overap_191_ = lean_panic_fn_borrowed(v___f_190_, v_msg_151_);
lean_dec_ref(v___f_190_);
lean_inc(v___y_156_);
lean_inc_ref(v___y_155_);
lean_inc(v___y_154_);
lean_inc_ref(v___y_153_);
lean_inc_ref(v___y_152_);
v___x_192_ = lean_apply_6(v___x_3364__overap_191_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_192_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_192_);
lean_dec_ref(v___x_192_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___boxed(lean_object* v_msg_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v_msg_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec_ref(v___y_200_);
return v_res_206_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(lean_object* v_as_207_, size_t v_i_208_, size_t v_stop_209_){
_start:
{
uint8_t v___x_210_; 
v___x_210_ = lean_usize_dec_eq(v_i_208_, v_stop_209_);
if (v___x_210_ == 0)
{
lean_object* v___x_211_; uint8_t v___x_212_; 
v___x_211_ = lean_array_uget_borrowed(v_as_207_, v_i_208_);
v___x_212_ = lean_unbox(v___x_211_);
if (v___x_212_ == 0)
{
size_t v___x_213_; size_t v___x_214_; 
v___x_213_ = ((size_t)1ULL);
v___x_214_ = lean_usize_add(v_i_208_, v___x_213_);
v_i_208_ = v___x_214_;
goto _start;
}
else
{
uint8_t v___x_216_; 
v___x_216_ = lean_unbox(v___x_211_);
return v___x_216_;
}
}
else
{
uint8_t v___x_217_; 
v___x_217_ = 0;
return v___x_217_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2___boxed(lean_object* v_as_218_, lean_object* v_i_219_, lean_object* v_stop_220_){
_start:
{
size_t v_i_boxed_221_; size_t v_stop_boxed_222_; uint8_t v_res_223_; lean_object* v_r_224_; 
v_i_boxed_221_ = lean_unbox_usize(v_i_219_);
lean_dec(v_i_219_);
v_stop_boxed_222_ = lean_unbox_usize(v_stop_220_);
lean_dec(v_stop_220_);
v_res_223_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(v_as_218_, v_i_boxed_221_, v_stop_boxed_222_);
lean_dec_ref(v_as_218_);
v_r_224_ = lean_box(v_res_223_);
return v_r_224_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_228_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_229_ = lean_unsigned_to_nat(9u);
v___x_230_ = lean_unsigned_to_nat(667u);
v___x_231_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__1));
v___x_232_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__0));
v___x_233_ = l_mkPanicMessageWithDecl(v___x_232_, v___x_231_, v___x_230_, v___x_229_, v___x_228_);
return v___x_233_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_236_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_237_ = lean_unsigned_to_nat(61u);
v___x_238_ = lean_unsigned_to_nat(136u);
v___x_239_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__5));
v___x_240_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_241_ = l_mkPanicMessageWithDecl(v___x_240_, v___x_239_, v___x_238_, v___x_237_, v___x_236_);
return v___x_241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(lean_object* v_info_242_, lean_object* v_w_243_, lean_object* v_c_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
uint8_t v___y_252_; lean_object* v___y_253_; lean_object* v_k_258_; lean_object* v___y_259_; lean_object* v___y_260_; lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_263_; 
switch(lean_ptr_tag(v_c_244_))
{
case 0:
{
lean_object* v_decl_500_; lean_object* v_value_501_; 
v_decl_500_ = lean_ctor_get(v_c_244_, 0);
lean_inc_ref(v_decl_500_);
v_value_501_ = lean_ctor_get(v_decl_500_, 3);
lean_inc(v_value_501_);
if (lean_obj_tag(v_value_501_) == 5)
{
lean_object* v_k_502_; lean_object* v_fvarId_503_; lean_object* v_binderName_504_; lean_object* v_type_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_552_; 
v_k_502_ = lean_ctor_get(v_c_244_, 1);
v_fvarId_503_ = lean_ctor_get(v_decl_500_, 0);
v_binderName_504_ = lean_ctor_get(v_decl_500_, 1);
v_type_505_ = lean_ctor_get(v_decl_500_, 2);
v_isSharedCheck_552_ = !lean_is_exclusive(v_decl_500_);
if (v_isSharedCheck_552_ == 0)
{
lean_object* v_unused_553_; 
v_unused_553_ = lean_ctor_get(v_decl_500_, 3);
lean_dec(v_unused_553_);
v___x_507_ = v_decl_500_;
v_isShared_508_ = v_isSharedCheck_552_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_type_505_);
lean_inc(v_binderName_504_);
lean_inc(v_fvarId_503_);
lean_dec(v_decl_500_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_552_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v_i_509_; lean_object* v_args_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_551_; 
v_i_509_ = lean_ctor_get(v_value_501_, 0);
v_args_510_ = lean_ctor_get(v_value_501_, 1);
v_isSharedCheck_551_ = !lean_is_exclusive(v_value_501_);
if (v_isSharedCheck_551_ == 0)
{
v___x_512_ = v_value_501_;
v_isShared_513_ = v_isSharedCheck_551_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_args_510_);
lean_inc(v_i_509_);
lean_dec(v_value_501_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_551_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
uint8_t v___x_514_; lean_object* v___x_516_; 
v___x_514_ = 1;
lean_inc_ref(v_args_510_);
lean_inc_ref(v_i_509_);
if (v_isShared_513_ == 0)
{
v___x_516_ = v___x_512_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_i_509_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_args_510_);
v___x_516_ = v_reuseFailAlloc_550_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
lean_object* v___x_518_; 
lean_inc_ref(v_type_505_);
lean_inc(v_fvarId_503_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 3, v___x_516_);
v___x_518_ = v___x_507_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_fvarId_503_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_binderName_504_);
lean_ctor_set(v_reuseFailAlloc_549_, 2, v_type_505_);
lean_ctor_set(v_reuseFailAlloc_549_, 3, v___x_516_);
v___x_518_ = v_reuseFailAlloc_549_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___y_519_; uint8_t v___y_520_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_info_242_, v_i_509_, v_a_245_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
lean_object* v___y_521_; uint8_t v___y_522_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isStaticReturn(v_i_509_, v_args_510_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
if (v___y_522_ == 0)
{
uint8_t v___y_524_; uint8_t v___y_525_; uint8_t v___y_535_; uint8_t v___x_542_; 
v___x_542_ = lean_unbox(v___y_519_);
if (v___x_542_ == 0)
{
lean_dec(v___y_521_);
lean_dec(v___y_519_);
lean_dec_ref(v___x_518_);
lean_dec_ref(v_args_510_);
lean_dec_ref(v_i_509_);
lean_dec_ref(v_type_505_);
lean_dec(v_fvarId_503_);
lean_inc_ref(v_k_502_);
v_k_258_ = v_k_502_;
v___y_259_ = v_a_245_;
v___y_260_ = v_a_246_;
v___y_261_ = v_a_247_;
v___y_262_ = v_a_248_;
v___y_263_ = v_a_249_;
goto v___jp_257_;
}
else
{
uint8_t v___x_543_; 
v___x_543_ = l_Lean_Compiler_LCNF_Code_isReturnOf___redArg(v_k_502_, v_fvarId_503_);
lean_dec(v_fvarId_503_);
if (v___x_543_ == 0)
{
uint8_t v___x_544_; 
lean_inc_ref(v_k_502_);
lean_dec(v___y_521_);
lean_dec_ref_known(v_c_244_, 2);
v___x_544_ = lean_unbox(v___y_519_);
v___y_535_ = v___x_544_;
goto v___jp_534_;
}
else
{
uint8_t v___x_545_; 
v___x_545_ = lean_unbox(v___y_521_);
lean_dec(v___y_521_);
if (v___x_545_ == 0)
{
uint8_t v___x_546_; 
lean_inc_ref(v_k_502_);
lean_dec_ref_known(v_c_244_, 2);
v___x_546_ = lean_unbox(v___y_519_);
v___y_535_ = v___x_546_;
goto v___jp_534_;
}
else
{
lean_dec(v___y_519_);
lean_dec_ref(v___x_518_);
lean_dec_ref(v_args_510_);
lean_dec_ref(v_i_509_);
lean_dec_ref(v_type_505_);
lean_inc_ref(v_k_502_);
v_k_258_ = v_k_502_;
v___y_259_ = v_a_245_;
v___y_260_ = v_a_246_;
v___y_261_ = v_a_247_;
v___y_262_ = v_a_248_;
v___y_263_ = v_a_249_;
goto v___jp_257_;
}
}
}
v___jp_523_:
{
lean_object* v___x_526_; lean_object* v___y_527_; uint8_t v___y_528_; 
v___x_526_ = lean_alloc_ctor(12, 3, 1);
lean_ctor_set(v___x_526_, 0, v_w_243_);
lean_ctor_set(v___x_526_, 1, v_i_509_);
lean_ctor_set(v___x_526_, 2, v_args_510_);
lean_ctor_set_uint8(v___x_526_, sizeof(void*)*3, v___y_525_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_514_, v___x_518_, v_type_505_, v___x_526_, v_a_247_);
v___y_527_ = _res.v0;
v___y_528_ = _res.v1;
}
if (v___y_528_ == 0)
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v_tag_532_; 
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v___y_527_);
lean_ctor_set(v___x_529_, 1, v_k_502_);
v___x_530_ = lean_box(v___y_524_);
v___x_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_531_, 0, v___x_529_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
v_tag_532_ = 0;
struct lean_results_1 _res = {v___x_531_, v_tag_532_};
return _res;
}
else
{
uint8_t v_tag_533_; 
lean_dec_ref(v_k_502_);
v_tag_533_ = 1;
struct lean_results_1 _res = {v___y_527_, v_tag_533_};
return _res;
}
}
v___jp_534_:
{
lean_object* v_cidx_536_; lean_object* v_cidx_537_; uint8_t v___x_538_; 
v_cidx_536_ = lean_ctor_get(v_info_242_, 1);
v_cidx_537_ = lean_ctor_get(v_i_509_, 1);
v___x_538_ = lean_nat_dec_eq(v_cidx_536_, v_cidx_537_);
if (v___x_538_ == 0)
{
uint8_t v___x_539_; 
v___x_539_ = lean_unbox(v___y_519_);
lean_dec(v___y_519_);
v___y_524_ = v___x_539_;
v___y_525_ = v___y_535_;
goto v___jp_523_;
}
else
{
uint8_t v___x_540_; uint8_t v___x_541_; 
v___x_540_ = 0;
v___x_541_ = lean_unbox(v___y_519_);
lean_dec(v___y_519_);
v___y_524_ = v___x_541_;
v___y_525_ = v___x_540_;
goto v___jp_523_;
}
}
}
else
{
uint8_t v_tag_547_; 
lean_dec(v___y_519_);
lean_dec_ref(v___x_518_);
lean_dec_ref(v_args_510_);
lean_dec_ref(v_i_509_);
lean_dec_ref(v_type_505_);
lean_dec(v_fvarId_503_);
lean_dec_ref_known(v_c_244_, 2);
lean_dec(v_w_243_);
v_tag_547_ = 1;
struct lean_results_1 _res = {v___y_521_, v_tag_547_};
return _res;
}
}
else
{
uint8_t v_tag_548_; 
lean_dec_ref(v___x_518_);
lean_dec_ref(v_args_510_);
lean_dec_ref(v_i_509_);
lean_dec_ref(v_type_505_);
lean_dec(v_fvarId_503_);
lean_dec_ref_known(v_c_244_, 2);
lean_dec(v_w_243_);
v_tag_548_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_548_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_k_554_; 
lean_dec(v_value_501_);
lean_dec_ref(v_decl_500_);
v_k_554_ = lean_ctor_get(v_c_244_, 1);
lean_inc_ref(v_k_554_);
v_k_258_ = v_k_554_;
v___y_259_ = v_a_245_;
v___y_260_ = v_a_246_;
v___y_261_ = v_a_247_;
v___y_262_ = v_a_248_;
v___y_263_ = v_a_249_;
goto v___jp_257_;
}
}
case 2:
{
lean_object* v_decl_555_; lean_object* v_k_556_; lean_object* v_params_557_; lean_object* v_type_558_; lean_object* v_value_559_; uint8_t v___x_560_; lean_object* v___y_561_; uint8_t v___y_562_; 
v_decl_555_ = lean_ctor_get(v_c_244_, 0);
v_k_556_ = lean_ctor_get(v_c_244_, 1);
v_params_557_ = lean_ctor_get(v_decl_555_, 2);
v_type_558_ = lean_ctor_get(v_decl_555_, 3);
v_value_559_ = lean_ctor_get(v_decl_555_, 4);
v___x_560_ = 1;
lean_inc_ref(v_value_559_);
lean_inc(v_w_243_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_242_, v_w_243_, v_value_559_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
lean_object* v_snd_563_; uint8_t v___x_564_; 
v_snd_563_ = lean_ctor_get(v___y_561_, 1);
lean_inc(v_snd_563_);
v___x_564_ = lean_unbox(v_snd_563_);
if (v___x_564_ == 0)
{
lean_dec(v_snd_563_);
lean_dec(v___y_561_);
lean_inc_ref(v_k_556_);
v_k_258_ = v_k_556_;
v___y_259_ = v_a_245_;
v___y_260_ = v_a_246_;
v___y_261_ = v_a_247_;
v___y_262_ = v_a_248_;
v___y_263_ = v_a_249_;
goto v___jp_257_;
}
else
{
lean_object* v_fst_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_602_; 
lean_dec(v_w_243_);
v_fst_565_ = lean_ctor_get(v___y_561_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___y_561_);
if (v_isSharedCheck_602_ == 0)
{
lean_object* v_unused_603_; 
v_unused_603_ = lean_ctor_get(v___y_561_, 1);
lean_dec(v_unused_603_);
v___x_567_ = v___y_561_;
v_isShared_568_ = v_isSharedCheck_602_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_fst_565_);
lean_dec(v___y_561_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_602_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___y_569_; uint8_t v___y_570_; 
lean_inc_ref(v_params_557_);
lean_inc_ref(v_type_558_);
lean_inc_ref(v_decl_555_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_560_, v_decl_555_, v_type_558_, v_params_557_, v_fst_565_, v_a_247_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
lean_object* v___y_572_; size_t v___x_577_; size_t v___x_578_; uint8_t v___x_579_; 
v___x_577_ = lean_ptr_addr(v_k_556_);
v___x_578_ = lean_ptr_addr(v_k_556_);
v___x_579_ = lean_usize_dec_eq(v___x_577_, v___x_578_);
if (v___x_579_ == 0)
{
lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_586_; 
lean_inc_ref(v_k_556_);
v_isSharedCheck_586_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_586_ == 0)
{
lean_object* v_unused_587_; lean_object* v_unused_588_; 
v_unused_587_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_587_);
v_unused_588_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_588_);
v___x_581_ = v_c_244_;
v_isShared_582_ = v_isSharedCheck_586_;
goto v_resetjp_580_;
}
else
{
lean_dec(v_c_244_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_586_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___x_584_; 
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 0, v___y_569_);
v___x_584_ = v___x_581_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___y_569_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_k_556_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
v___y_572_ = v___x_584_;
goto v___jp_571_;
}
}
}
else
{
size_t v___x_589_; size_t v___x_590_; uint8_t v___x_591_; 
v___x_589_ = lean_ptr_addr(v_decl_555_);
v___x_590_ = lean_ptr_addr(v___y_569_);
v___x_591_ = lean_usize_dec_eq(v___x_589_, v___x_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_598_; 
lean_inc_ref(v_k_556_);
v_isSharedCheck_598_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_598_ == 0)
{
lean_object* v_unused_599_; lean_object* v_unused_600_; 
v_unused_599_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_599_);
v_unused_600_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_600_);
v___x_593_ = v_c_244_;
v_isShared_594_ = v_isSharedCheck_598_;
goto v_resetjp_592_;
}
else
{
lean_dec(v_c_244_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_598_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_596_; 
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 0, v___y_569_);
v___x_596_ = v___x_593_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___y_569_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_k_556_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
v___y_572_ = v___x_596_;
goto v___jp_571_;
}
}
}
else
{
lean_dec(v___y_569_);
v___y_572_ = v_c_244_;
goto v___jp_571_;
}
}
v___jp_571_:
{
lean_object* v___x_574_; 
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 0, v___y_572_);
v___x_574_ = v___x_567_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___y_572_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_snd_563_);
v___x_574_ = v_reuseFailAlloc_576_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
uint8_t v_tag_575_; 
v_tag_575_ = 0;
struct lean_results_1 _res = {v___x_574_, v_tag_575_};
return _res;
}
}
}
else
{
uint8_t v_tag_601_; 
lean_del_object(v___x_567_);
lean_dec(v_snd_563_);
lean_dec_ref_known(v_c_244_, 2);
v_tag_601_ = 1;
struct lean_results_1 _res = {v___y_569_, v_tag_601_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_c_244_, 2);
lean_dec(v_w_243_);
struct lean_results_1 _res = {v___y_561_, v___y_562_};
return _res;
}
}
case 3:
{
uint8_t v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; uint8_t v_tag_607_; 
lean_dec(v_w_243_);
v___x_604_ = 0;
v___x_605_ = lean_box(v___x_604_);
v___x_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_606_, 0, v_c_244_);
lean_ctor_set(v___x_606_, 1, v___x_605_);
v_tag_607_ = 0;
struct lean_results_1 _res = {v___x_606_, v_tag_607_};
return _res;
}
case 4:
{
lean_object* v_cases_608_; lean_object* v_typeName_609_; lean_object* v_resultType_610_; lean_object* v_discr_611_; lean_object* v_alts_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_651_; 
v_cases_608_ = lean_ctor_get(v_c_244_, 0);
lean_inc_ref(v_cases_608_);
v_typeName_609_ = lean_ctor_get(v_cases_608_, 0);
v_resultType_610_ = lean_ctor_get(v_cases_608_, 1);
v_discr_611_ = lean_ctor_get(v_cases_608_, 2);
v_alts_612_ = lean_ctor_get(v_cases_608_, 3);
v_isSharedCheck_651_ = !lean_is_exclusive(v_cases_608_);
if (v_isSharedCheck_651_ == 0)
{
v___x_614_ = v_cases_608_;
v_isShared_615_ = v_isSharedCheck_651_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_alts_612_);
lean_inc(v_discr_611_);
lean_inc(v_resultType_610_);
lean_inc(v_typeName_609_);
lean_dec(v_cases_608_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_651_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
size_t v_sz_616_; size_t v___x_617_; lean_object* v___y_618_; uint8_t v___y_619_; 
v_sz_616_ = lean_array_size(v_alts_612_);
v___x_617_ = ((size_t)0ULL);
lean_inc_ref(v_alts_612_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(v_info_242_, v_w_243_, v_sz_616_, v___x_617_, v_alts_612_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
v___y_618_ = _res.v0;
v___y_619_ = _res.v1;
}
if (v___y_619_ == 0)
{
lean_object* v___y_621_; uint8_t v___y_622_; lean_object* v___x_626_; lean_object* v_fst_627_; lean_object* v_snd_628_; lean_object* v___y_630_; size_t v___x_636_; size_t v___x_637_; uint8_t v___x_638_; 
v___x_626_ = l_Array_unzip___redArg(v___y_618_);
lean_dec(v___y_618_);
v_fst_627_ = lean_ctor_get(v___x_626_, 0);
lean_inc(v_fst_627_);
v_snd_628_ = lean_ctor_get(v___x_626_, 1);
lean_inc(v_snd_628_);
lean_dec_ref(v___x_626_);
v___x_636_ = lean_ptr_addr(v_alts_612_);
lean_dec_ref(v_alts_612_);
v___x_637_ = lean_ptr_addr(v_fst_627_);
v___x_638_ = lean_usize_dec_eq(v___x_636_, v___x_637_);
if (v___x_638_ == 0)
{
lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_648_; 
v_isSharedCheck_648_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_648_ == 0)
{
lean_object* v_unused_649_; 
v_unused_649_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_649_);
v___x_640_ = v_c_244_;
v_isShared_641_ = v_isSharedCheck_648_;
goto v_resetjp_639_;
}
else
{
lean_dec(v_c_244_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_648_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_643_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 3, v_fst_627_);
v___x_643_ = v___x_614_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v_typeName_609_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v_resultType_610_);
lean_ctor_set(v_reuseFailAlloc_647_, 2, v_discr_611_);
lean_ctor_set(v_reuseFailAlloc_647_, 3, v_fst_627_);
v___x_643_ = v_reuseFailAlloc_647_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_645_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 0, v___x_643_);
v___x_645_ = v___x_640_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_643_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
v___y_630_ = v___x_645_;
goto v___jp_629_;
}
}
}
}
else
{
lean_dec(v_fst_627_);
lean_del_object(v___x_614_);
lean_dec(v_discr_611_);
lean_dec_ref(v_resultType_610_);
lean_dec(v_typeName_609_);
v___y_630_ = v_c_244_;
goto v___jp_629_;
}
v___jp_620_:
{
lean_object* v___x_623_; lean_object* v___x_624_; uint8_t v_tag_625_; 
v___x_623_ = lean_box(v___y_622_);
v___x_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_624_, 0, v___y_621_);
lean_ctor_set(v___x_624_, 1, v___x_623_);
v_tag_625_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_625_};
return _res;
}
v___jp_629_:
{
lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v___x_631_ = lean_unsigned_to_nat(0u);
v___x_632_ = lean_array_get_size(v_snd_628_);
v___x_633_ = lean_nat_dec_lt(v___x_631_, v___x_632_);
if (v___x_633_ == 0)
{
lean_dec(v_snd_628_);
v___y_621_ = v___y_630_;
v___y_622_ = v___x_633_;
goto v___jp_620_;
}
else
{
if (v___x_633_ == 0)
{
lean_dec(v_snd_628_);
v___y_621_ = v___y_630_;
v___y_622_ = v___x_633_;
goto v___jp_620_;
}
else
{
size_t v___x_634_; uint8_t v___x_635_; 
v___x_634_ = lean_usize_of_nat(v___x_632_);
v___x_635_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(v_snd_628_, v___x_617_, v___x_634_);
lean_dec(v_snd_628_);
v___y_621_ = v___y_630_;
v___y_622_ = v___x_635_;
goto v___jp_620_;
}
}
}
}
else
{
uint8_t v_tag_650_; 
lean_del_object(v___x_614_);
lean_dec_ref(v_alts_612_);
lean_dec(v_discr_611_);
lean_dec_ref(v_resultType_610_);
lean_dec(v_typeName_609_);
lean_dec_ref_known(v_c_244_, 1);
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_618_, v_tag_650_};
return _res;
}
}
}
case 5:
{
uint8_t v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; uint8_t v_tag_655_; 
lean_dec(v_w_243_);
v___x_652_ = 0;
v___x_653_ = lean_box(v___x_652_);
v___x_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_654_, 0, v_c_244_);
lean_ctor_set(v___x_654_, 1, v___x_653_);
v_tag_655_ = 0;
struct lean_results_1 _res = {v___x_654_, v_tag_655_};
return _res;
}
case 6:
{
uint8_t v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; uint8_t v_tag_659_; 
lean_dec(v_w_243_);
v___x_656_ = 0;
v___x_657_ = lean_box(v___x_656_);
v___x_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_658_, 0, v_c_244_);
lean_ctor_set(v___x_658_, 1, v___x_657_);
v_tag_659_ = 0;
struct lean_results_1 _res = {v___x_658_, v_tag_659_};
return _res;
}
case 8:
{
lean_object* v_k_660_; 
v_k_660_ = lean_ctor_get(v_c_244_, 3);
lean_inc_ref(v_k_660_);
v_k_258_ = v_k_660_;
v___y_259_ = v_a_245_;
v___y_260_ = v_a_246_;
v___y_261_ = v_a_247_;
v___y_262_ = v_a_248_;
v___y_263_ = v_a_249_;
goto v___jp_257_;
}
case 9:
{
lean_object* v_k_661_; 
v_k_661_ = lean_ctor_get(v_c_244_, 5);
lean_inc_ref(v_k_661_);
v_k_258_ = v_k_661_;
v___y_259_ = v_a_245_;
v___y_260_ = v_a_246_;
v___y_261_ = v_a_247_;
v___y_262_ = v_a_248_;
v___y_263_ = v_a_249_;
goto v___jp_257_;
}
case 14:
{
lean_object* v_k_662_; 
v_k_662_ = lean_ctor_get(v_c_244_, 3);
lean_inc_ref(v_k_662_);
v_k_258_ = v_k_662_;
v___y_259_ = v_a_245_;
v___y_260_ = v_a_246_;
v___y_261_ = v_a_247_;
v___y_262_ = v_a_248_;
v___y_263_ = v_a_249_;
goto v___jp_257_;
}
case 15:
{
uint8_t v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v_tag_666_; 
lean_dec(v_w_243_);
v___x_663_ = 0;
v___x_664_ = lean_box(v___x_663_);
v___x_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_665_, 0, v_c_244_);
lean_ctor_set(v___x_665_, 1, v___x_664_);
v_tag_666_ = 0;
struct lean_results_1 _res = {v___x_665_, v_tag_666_};
return _res;
}
default: 
{
lean_object* v___x_667_; 
lean_dec_ref(v_c_244_);
lean_dec(v_w_243_);
v___x_667_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v___x_667_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
}
}
v___jp_251_:
{
lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v_tag_256_; 
v___x_254_ = lean_box(v___y_252_);
v___x_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_255_, 0, v___y_253_);
lean_ctor_set(v___x_255_, 1, v___x_254_);
v_tag_256_ = 0;
struct lean_results_1 _res = {v___x_255_, v_tag_256_};
return _res;
}
v___jp_257_:
{
lean_object* v___y_264_; uint8_t v___y_265_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_242_, v_w_243_, v_k_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
if (v___y_265_ == 0)
{
switch(lean_ptr_tag(v_c_244_))
{
case 0:
{
lean_object* v_fst_266_; lean_object* v_snd_267_; lean_object* v_decl_268_; lean_object* v_k_269_; size_t v___x_270_; size_t v___x_271_; uint8_t v___x_272_; 
v_fst_266_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_266_);
v_snd_267_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_267_);
lean_dec(v___y_264_);
v_decl_268_ = lean_ctor_get(v_c_244_, 0);
v_k_269_ = lean_ctor_get(v_c_244_, 1);
v___x_270_ = lean_ptr_addr(v_k_269_);
v___x_271_ = lean_ptr_addr(v_fst_266_);
v___x_272_ = lean_usize_dec_eq(v___x_270_, v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_280_; 
lean_inc_ref(v_decl_268_);
v_isSharedCheck_280_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_280_ == 0)
{
lean_object* v_unused_281_; lean_object* v_unused_282_; 
v_unused_281_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_281_);
v_unused_282_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_282_);
v___x_274_ = v_c_244_;
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
else
{
lean_dec(v_c_244_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_280_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_277_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v_fst_266_);
v___x_277_ = v___x_274_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v_decl_268_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_fst_266_);
v___x_277_ = v_reuseFailAlloc_279_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
uint8_t v___x_278_; 
v___x_278_ = lean_unbox(v_snd_267_);
lean_dec(v_snd_267_);
v___y_252_ = v___x_278_;
v___y_253_ = v___x_277_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_283_; 
lean_dec(v_fst_266_);
v___x_283_ = lean_unbox(v_snd_267_);
lean_dec(v_snd_267_);
v___y_252_ = v___x_283_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 1:
{
lean_object* v_fst_284_; lean_object* v_snd_285_; lean_object* v_decl_286_; lean_object* v_k_287_; size_t v___x_288_; size_t v___x_289_; uint8_t v___x_290_; 
v_fst_284_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_284_);
v_snd_285_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_285_);
lean_dec(v___y_264_);
v_decl_286_ = lean_ctor_get(v_c_244_, 0);
v_k_287_ = lean_ctor_get(v_c_244_, 1);
v___x_288_ = lean_ptr_addr(v_k_287_);
v___x_289_ = lean_ptr_addr(v_fst_284_);
v___x_290_ = lean_usize_dec_eq(v___x_288_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_298_; 
lean_inc_ref(v_decl_286_);
v_isSharedCheck_298_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_298_ == 0)
{
lean_object* v_unused_299_; lean_object* v_unused_300_; 
v_unused_299_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_299_);
v_unused_300_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_300_);
v___x_292_ = v_c_244_;
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_c_244_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_298_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_295_; 
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 1, v_fst_284_);
v___x_295_ = v___x_292_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_decl_286_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_fst_284_);
v___x_295_ = v_reuseFailAlloc_297_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
uint8_t v___x_296_; 
v___x_296_ = lean_unbox(v_snd_285_);
lean_dec(v_snd_285_);
v___y_252_ = v___x_296_;
v___y_253_ = v___x_295_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_301_; 
lean_dec(v_fst_284_);
v___x_301_ = lean_unbox(v_snd_285_);
lean_dec(v_snd_285_);
v___y_252_ = v___x_301_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 2:
{
lean_object* v_fst_302_; lean_object* v_snd_303_; lean_object* v_decl_304_; lean_object* v_k_305_; size_t v___x_306_; size_t v___x_307_; uint8_t v___x_308_; 
v_fst_302_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_302_);
v_snd_303_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_303_);
lean_dec(v___y_264_);
v_decl_304_ = lean_ctor_get(v_c_244_, 0);
v_k_305_ = lean_ctor_get(v_c_244_, 1);
v___x_306_ = lean_ptr_addr(v_k_305_);
v___x_307_ = lean_ptr_addr(v_fst_302_);
v___x_308_ = lean_usize_dec_eq(v___x_306_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_316_; 
lean_inc_ref(v_decl_304_);
v_isSharedCheck_316_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_316_ == 0)
{
lean_object* v_unused_317_; lean_object* v_unused_318_; 
v_unused_317_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_318_);
v___x_310_ = v_c_244_;
v_isShared_311_ = v_isSharedCheck_316_;
goto v_resetjp_309_;
}
else
{
lean_dec(v_c_244_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_316_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_313_; 
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 1, v_fst_302_);
v___x_313_ = v___x_310_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_decl_304_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_fst_302_);
v___x_313_ = v_reuseFailAlloc_315_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
uint8_t v___x_314_; 
v___x_314_ = lean_unbox(v_snd_303_);
lean_dec(v_snd_303_);
v___y_252_ = v___x_314_;
v___y_253_ = v___x_313_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_319_; 
lean_dec(v_fst_302_);
v___x_319_ = lean_unbox(v_snd_303_);
lean_dec(v_snd_303_);
v___y_252_ = v___x_319_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 7:
{
lean_object* v_fst_320_; lean_object* v_snd_321_; lean_object* v_fvarId_322_; lean_object* v_i_323_; lean_object* v_y_324_; lean_object* v_k_325_; size_t v___x_326_; size_t v___x_327_; uint8_t v___x_328_; 
v_fst_320_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_320_);
v_snd_321_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_321_);
lean_dec(v___y_264_);
v_fvarId_322_ = lean_ctor_get(v_c_244_, 0);
v_i_323_ = lean_ctor_get(v_c_244_, 1);
v_y_324_ = lean_ctor_get(v_c_244_, 2);
v_k_325_ = lean_ctor_get(v_c_244_, 3);
v___x_326_ = lean_ptr_addr(v_k_325_);
v___x_327_ = lean_ptr_addr(v_fst_320_);
v___x_328_ = lean_usize_dec_eq(v___x_326_, v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_336_; 
lean_inc(v_y_324_);
lean_inc(v_i_323_);
lean_inc(v_fvarId_322_);
v_isSharedCheck_336_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_336_ == 0)
{
lean_object* v_unused_337_; lean_object* v_unused_338_; lean_object* v_unused_339_; lean_object* v_unused_340_; 
v_unused_337_ = lean_ctor_get(v_c_244_, 3);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_c_244_, 2);
lean_dec(v_unused_338_);
v_unused_339_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_339_);
v_unused_340_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_340_);
v___x_330_ = v_c_244_;
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
else
{
lean_dec(v_c_244_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 3, v_fst_320_);
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_fvarId_322_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_i_323_);
lean_ctor_set(v_reuseFailAlloc_335_, 2, v_y_324_);
lean_ctor_set(v_reuseFailAlloc_335_, 3, v_fst_320_);
v___x_333_ = v_reuseFailAlloc_335_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
uint8_t v___x_334_; 
v___x_334_ = lean_unbox(v_snd_321_);
lean_dec(v_snd_321_);
v___y_252_ = v___x_334_;
v___y_253_ = v___x_333_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_341_; 
lean_dec(v_fst_320_);
v___x_341_ = lean_unbox(v_snd_321_);
lean_dec(v_snd_321_);
v___y_252_ = v___x_341_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 9:
{
lean_object* v_fst_342_; lean_object* v_snd_343_; lean_object* v_fvarId_344_; lean_object* v_i_345_; lean_object* v_offset_346_; lean_object* v_y_347_; lean_object* v_ty_348_; lean_object* v_k_349_; size_t v___x_350_; size_t v___x_351_; uint8_t v___x_352_; 
v_fst_342_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_342_);
v_snd_343_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_343_);
lean_dec(v___y_264_);
v_fvarId_344_ = lean_ctor_get(v_c_244_, 0);
v_i_345_ = lean_ctor_get(v_c_244_, 1);
v_offset_346_ = lean_ctor_get(v_c_244_, 2);
v_y_347_ = lean_ctor_get(v_c_244_, 3);
v_ty_348_ = lean_ctor_get(v_c_244_, 4);
v_k_349_ = lean_ctor_get(v_c_244_, 5);
v___x_350_ = lean_ptr_addr(v_k_349_);
v___x_351_ = lean_ptr_addr(v_fst_342_);
v___x_352_ = lean_usize_dec_eq(v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_360_; 
lean_inc_ref(v_ty_348_);
lean_inc(v_y_347_);
lean_inc(v_offset_346_);
lean_inc(v_i_345_);
lean_inc(v_fvarId_344_);
v_isSharedCheck_360_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_360_ == 0)
{
lean_object* v_unused_361_; lean_object* v_unused_362_; lean_object* v_unused_363_; lean_object* v_unused_364_; lean_object* v_unused_365_; lean_object* v_unused_366_; 
v_unused_361_ = lean_ctor_get(v_c_244_, 5);
lean_dec(v_unused_361_);
v_unused_362_ = lean_ctor_get(v_c_244_, 4);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_c_244_, 3);
lean_dec(v_unused_363_);
v_unused_364_ = lean_ctor_get(v_c_244_, 2);
lean_dec(v_unused_364_);
v_unused_365_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_365_);
v_unused_366_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_366_);
v___x_354_ = v_c_244_;
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
else
{
lean_dec(v_c_244_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_360_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_357_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 5, v_fst_342_);
v___x_357_ = v___x_354_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_fvarId_344_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_i_345_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_offset_346_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v_y_347_);
lean_ctor_set(v_reuseFailAlloc_359_, 4, v_ty_348_);
lean_ctor_set(v_reuseFailAlloc_359_, 5, v_fst_342_);
v___x_357_ = v_reuseFailAlloc_359_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
uint8_t v___x_358_; 
v___x_358_ = lean_unbox(v_snd_343_);
lean_dec(v_snd_343_);
v___y_252_ = v___x_358_;
v___y_253_ = v___x_357_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_367_; 
lean_dec(v_fst_342_);
v___x_367_ = lean_unbox(v_snd_343_);
lean_dec(v_snd_343_);
v___y_252_ = v___x_367_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 8:
{
lean_object* v_fst_368_; lean_object* v_snd_369_; lean_object* v_fvarId_370_; lean_object* v_i_371_; lean_object* v_y_372_; lean_object* v_k_373_; size_t v___x_374_; size_t v___x_375_; uint8_t v___x_376_; 
v_fst_368_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_368_);
v_snd_369_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_369_);
lean_dec(v___y_264_);
v_fvarId_370_ = lean_ctor_get(v_c_244_, 0);
v_i_371_ = lean_ctor_get(v_c_244_, 1);
v_y_372_ = lean_ctor_get(v_c_244_, 2);
v_k_373_ = lean_ctor_get(v_c_244_, 3);
v___x_374_ = lean_ptr_addr(v_k_373_);
v___x_375_ = lean_ptr_addr(v_fst_368_);
v___x_376_ = lean_usize_dec_eq(v___x_374_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_384_; 
lean_inc(v_y_372_);
lean_inc(v_i_371_);
lean_inc(v_fvarId_370_);
v_isSharedCheck_384_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_384_ == 0)
{
lean_object* v_unused_385_; lean_object* v_unused_386_; lean_object* v_unused_387_; lean_object* v_unused_388_; 
v_unused_385_ = lean_ctor_get(v_c_244_, 3);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_c_244_, 2);
lean_dec(v_unused_386_);
v_unused_387_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_388_);
v___x_378_ = v_c_244_;
v_isShared_379_ = v_isSharedCheck_384_;
goto v_resetjp_377_;
}
else
{
lean_dec(v_c_244_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_384_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_381_; 
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 3, v_fst_368_);
v___x_381_ = v___x_378_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_fvarId_370_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_i_371_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_y_372_);
lean_ctor_set(v_reuseFailAlloc_383_, 3, v_fst_368_);
v___x_381_ = v_reuseFailAlloc_383_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
uint8_t v___x_382_; 
v___x_382_ = lean_unbox(v_snd_369_);
lean_dec(v_snd_369_);
v___y_252_ = v___x_382_;
v___y_253_ = v___x_381_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_389_; 
lean_dec(v_fst_368_);
v___x_389_ = lean_unbox(v_snd_369_);
lean_dec(v_snd_369_);
v___y_252_ = v___x_389_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 10:
{
lean_object* v_fst_390_; lean_object* v_snd_391_; lean_object* v_fvarId_392_; lean_object* v_cidx_393_; lean_object* v_k_394_; size_t v___x_395_; size_t v___x_396_; uint8_t v___x_397_; 
v_fst_390_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_390_);
v_snd_391_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_391_);
lean_dec(v___y_264_);
v_fvarId_392_ = lean_ctor_get(v_c_244_, 0);
v_cidx_393_ = lean_ctor_get(v_c_244_, 1);
v_k_394_ = lean_ctor_get(v_c_244_, 2);
v___x_395_ = lean_ptr_addr(v_k_394_);
v___x_396_ = lean_ptr_addr(v_fst_390_);
v___x_397_ = lean_usize_dec_eq(v___x_395_, v___x_396_);
if (v___x_397_ == 0)
{
lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_405_; 
lean_inc(v_cidx_393_);
lean_inc(v_fvarId_392_);
v_isSharedCheck_405_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_405_ == 0)
{
lean_object* v_unused_406_; lean_object* v_unused_407_; lean_object* v_unused_408_; 
v_unused_406_ = lean_ctor_get(v_c_244_, 2);
lean_dec(v_unused_406_);
v_unused_407_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_407_);
v_unused_408_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_408_);
v___x_399_ = v_c_244_;
v_isShared_400_ = v_isSharedCheck_405_;
goto v_resetjp_398_;
}
else
{
lean_dec(v_c_244_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_405_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_402_; 
if (v_isShared_400_ == 0)
{
lean_ctor_set(v___x_399_, 2, v_fst_390_);
v___x_402_ = v___x_399_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_fvarId_392_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_cidx_393_);
lean_ctor_set(v_reuseFailAlloc_404_, 2, v_fst_390_);
v___x_402_ = v_reuseFailAlloc_404_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
uint8_t v___x_403_; 
v___x_403_ = lean_unbox(v_snd_391_);
lean_dec(v_snd_391_);
v___y_252_ = v___x_403_;
v___y_253_ = v___x_402_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_409_; 
lean_dec(v_fst_390_);
v___x_409_ = lean_unbox(v_snd_391_);
lean_dec(v_snd_391_);
v___y_252_ = v___x_409_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 11:
{
lean_object* v_fst_410_; lean_object* v_snd_411_; lean_object* v_fvarId_412_; lean_object* v_n_413_; uint8_t v_check_414_; uint8_t v_persistent_415_; lean_object* v_k_416_; size_t v___x_417_; size_t v___x_418_; uint8_t v___x_419_; 
v_fst_410_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_410_);
v_snd_411_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_411_);
lean_dec(v___y_264_);
v_fvarId_412_ = lean_ctor_get(v_c_244_, 0);
v_n_413_ = lean_ctor_get(v_c_244_, 1);
v_check_414_ = lean_ctor_get_uint8(v_c_244_, sizeof(void*)*3);
v_persistent_415_ = lean_ctor_get_uint8(v_c_244_, sizeof(void*)*3 + 1);
v_k_416_ = lean_ctor_get(v_c_244_, 2);
v___x_417_ = lean_ptr_addr(v_k_416_);
v___x_418_ = lean_ptr_addr(v_fst_410_);
v___x_419_ = lean_usize_dec_eq(v___x_417_, v___x_418_);
if (v___x_419_ == 0)
{
lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_427_; 
lean_inc(v_n_413_);
lean_inc(v_fvarId_412_);
v_isSharedCheck_427_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; lean_object* v_unused_429_; lean_object* v_unused_430_; 
v_unused_428_ = lean_ctor_get(v_c_244_, 2);
lean_dec(v_unused_428_);
v_unused_429_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_429_);
v_unused_430_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_430_);
v___x_421_ = v_c_244_;
v_isShared_422_ = v_isSharedCheck_427_;
goto v_resetjp_420_;
}
else
{
lean_dec(v_c_244_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_427_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_424_; 
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 2, v_fst_410_);
v___x_424_ = v___x_421_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_fvarId_412_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_n_413_);
lean_ctor_set(v_reuseFailAlloc_426_, 2, v_fst_410_);
lean_ctor_set_uint8(v_reuseFailAlloc_426_, sizeof(void*)*3, v_check_414_);
lean_ctor_set_uint8(v_reuseFailAlloc_426_, sizeof(void*)*3 + 1, v_persistent_415_);
v___x_424_ = v_reuseFailAlloc_426_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
uint8_t v___x_425_; 
v___x_425_ = lean_unbox(v_snd_411_);
lean_dec(v_snd_411_);
v___y_252_ = v___x_425_;
v___y_253_ = v___x_424_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_431_; 
lean_dec(v_fst_410_);
v___x_431_ = lean_unbox(v_snd_411_);
lean_dec(v_snd_411_);
v___y_252_ = v___x_431_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 12:
{
lean_object* v_fst_432_; lean_object* v_snd_433_; lean_object* v_fvarId_434_; lean_object* v_n_435_; uint8_t v_check_436_; uint8_t v_persistent_437_; lean_object* v_objs_x3f_438_; lean_object* v_k_439_; size_t v___x_440_; size_t v___x_441_; uint8_t v___x_442_; 
v_fst_432_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_432_);
v_snd_433_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_433_);
lean_dec(v___y_264_);
v_fvarId_434_ = lean_ctor_get(v_c_244_, 0);
v_n_435_ = lean_ctor_get(v_c_244_, 1);
v_check_436_ = lean_ctor_get_uint8(v_c_244_, sizeof(void*)*4);
v_persistent_437_ = lean_ctor_get_uint8(v_c_244_, sizeof(void*)*4 + 1);
v_objs_x3f_438_ = lean_ctor_get(v_c_244_, 2);
v_k_439_ = lean_ctor_get(v_c_244_, 3);
v___x_440_ = lean_ptr_addr(v_k_439_);
v___x_441_ = lean_ptr_addr(v_fst_432_);
v___x_442_ = lean_usize_dec_eq(v___x_440_, v___x_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_450_; 
lean_inc(v_objs_x3f_438_);
lean_inc(v_n_435_);
lean_inc(v_fvarId_434_);
v_isSharedCheck_450_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_450_ == 0)
{
lean_object* v_unused_451_; lean_object* v_unused_452_; lean_object* v_unused_453_; lean_object* v_unused_454_; 
v_unused_451_ = lean_ctor_get(v_c_244_, 3);
lean_dec(v_unused_451_);
v_unused_452_ = lean_ctor_get(v_c_244_, 2);
lean_dec(v_unused_452_);
v_unused_453_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_453_);
v_unused_454_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_454_);
v___x_444_ = v_c_244_;
v_isShared_445_ = v_isSharedCheck_450_;
goto v_resetjp_443_;
}
else
{
lean_dec(v_c_244_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_450_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___x_447_; 
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 3, v_fst_432_);
v___x_447_ = v___x_444_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_fvarId_434_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_n_435_);
lean_ctor_set(v_reuseFailAlloc_449_, 2, v_objs_x3f_438_);
lean_ctor_set(v_reuseFailAlloc_449_, 3, v_fst_432_);
lean_ctor_set_uint8(v_reuseFailAlloc_449_, sizeof(void*)*4, v_check_436_);
lean_ctor_set_uint8(v_reuseFailAlloc_449_, sizeof(void*)*4 + 1, v_persistent_437_);
v___x_447_ = v_reuseFailAlloc_449_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
uint8_t v___x_448_; 
v___x_448_ = lean_unbox(v_snd_433_);
lean_dec(v_snd_433_);
v___y_252_ = v___x_448_;
v___y_253_ = v___x_447_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_455_; 
lean_dec(v_fst_432_);
v___x_455_ = lean_unbox(v_snd_433_);
lean_dec(v_snd_433_);
v___y_252_ = v___x_455_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 14:
{
lean_object* v_fst_456_; lean_object* v_snd_457_; lean_object* v_results_458_; lean_object* v_fn_459_; lean_object* v_args_460_; lean_object* v_k_461_; size_t v___x_462_; size_t v___x_463_; uint8_t v___x_464_; 
v_fst_456_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_456_);
v_snd_457_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_457_);
lean_dec(v___y_264_);
v_results_458_ = lean_ctor_get(v_c_244_, 0);
v_fn_459_ = lean_ctor_get(v_c_244_, 1);
v_args_460_ = lean_ctor_get(v_c_244_, 2);
v_k_461_ = lean_ctor_get(v_c_244_, 3);
v___x_462_ = lean_ptr_addr(v_k_461_);
v___x_463_ = lean_ptr_addr(v_fst_456_);
v___x_464_ = lean_usize_dec_eq(v___x_462_, v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_472_; 
lean_inc_ref(v_args_460_);
lean_inc(v_fn_459_);
lean_inc_ref(v_results_458_);
v_isSharedCheck_472_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_472_ == 0)
{
lean_object* v_unused_473_; lean_object* v_unused_474_; lean_object* v_unused_475_; lean_object* v_unused_476_; 
v_unused_473_ = lean_ctor_get(v_c_244_, 3);
lean_dec(v_unused_473_);
v_unused_474_ = lean_ctor_get(v_c_244_, 2);
lean_dec(v_unused_474_);
v_unused_475_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_475_);
v_unused_476_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_476_);
v___x_466_ = v_c_244_;
v_isShared_467_ = v_isSharedCheck_472_;
goto v_resetjp_465_;
}
else
{
lean_dec(v_c_244_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_472_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
lean_ctor_set(v___x_466_, 3, v_fst_456_);
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_results_458_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v_fn_459_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v_args_460_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v_fst_456_);
v___x_469_ = v_reuseFailAlloc_471_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
uint8_t v___x_470_; 
v___x_470_ = lean_unbox(v_snd_457_);
lean_dec(v_snd_457_);
v___y_252_ = v___x_470_;
v___y_253_ = v___x_469_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_477_; 
lean_dec(v_fst_456_);
v___x_477_ = lean_unbox(v_snd_457_);
lean_dec(v_snd_457_);
v___y_252_ = v___x_477_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
case 13:
{
lean_object* v_fst_478_; lean_object* v_snd_479_; lean_object* v_fvarId_480_; lean_object* v_k_481_; size_t v___x_482_; size_t v___x_483_; uint8_t v___x_484_; 
v_fst_478_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_fst_478_);
v_snd_479_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_479_);
lean_dec(v___y_264_);
v_fvarId_480_ = lean_ctor_get(v_c_244_, 0);
v_k_481_ = lean_ctor_get(v_c_244_, 1);
v___x_482_ = lean_ptr_addr(v_k_481_);
v___x_483_ = lean_ptr_addr(v_fst_478_);
v___x_484_ = lean_usize_dec_eq(v___x_482_, v___x_483_);
if (v___x_484_ == 0)
{
lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_492_; 
lean_inc(v_fvarId_480_);
v_isSharedCheck_492_ = !lean_is_exclusive(v_c_244_);
if (v_isSharedCheck_492_ == 0)
{
lean_object* v_unused_493_; lean_object* v_unused_494_; 
v_unused_493_ = lean_ctor_get(v_c_244_, 1);
lean_dec(v_unused_493_);
v_unused_494_ = lean_ctor_get(v_c_244_, 0);
lean_dec(v_unused_494_);
v___x_486_ = v_c_244_;
v_isShared_487_ = v_isSharedCheck_492_;
goto v_resetjp_485_;
}
else
{
lean_dec(v_c_244_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_492_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_489_; 
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 1, v_fst_478_);
v___x_489_ = v___x_486_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_fvarId_480_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_fst_478_);
v___x_489_ = v_reuseFailAlloc_491_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
uint8_t v___x_490_; 
v___x_490_ = lean_unbox(v_snd_479_);
lean_dec(v_snd_479_);
v___y_252_ = v___x_490_;
v___y_253_ = v___x_489_;
goto v___jp_251_;
}
}
}
else
{
uint8_t v___x_495_; 
lean_dec(v_fst_478_);
v___x_495_ = lean_unbox(v_snd_479_);
lean_dec(v_snd_479_);
v___y_252_ = v___x_495_;
v___y_253_ = v_c_244_;
goto v___jp_251_;
}
}
default: 
{
lean_object* v_snd_496_; lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
lean_dec_ref(v_c_244_);
v_snd_496_ = lean_ctor_get(v___y_264_, 1);
lean_inc(v_snd_496_);
lean_dec(v___y_264_);
v___x_497_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3);
v___x_498_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0(v___x_497_);
v___x_499_ = lean_unbox(v_snd_496_);
lean_dec(v_snd_496_);
v___y_252_ = v___x_499_;
v___y_253_ = v___x_498_;
goto v___jp_251_;
}
}
}
else
{
lean_dec_ref(v_c_244_);
struct lean_results_1 _res = {v___y_264_, v___y_265_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(lean_object* v_info_670_, lean_object* v_w_671_, size_t v_sz_672_, size_t v_i_673_, lean_object* v_bs_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
uint8_t v___x_681_; 
v___x_681_ = lean_usize_dec_lt(v_i_673_, v_sz_672_);
if (v___x_681_ == 0)
{
uint8_t v_tag_682_; 
lean_dec(v_w_671_);
v_tag_682_ = 0;
struct lean_results_1 _res = {v_bs_674_, v_tag_682_};
return _res;
}
else
{
lean_object* v_v_683_; lean_object* v___x_684_; lean_object* v_bs_x27_685_; lean_object* v___y_687_; 
v_v_683_ = lean_array_uget(v_bs_674_, v_i_673_);
v___x_684_ = lean_unsigned_to_nat(0u);
v_bs_x27_685_ = lean_array_uset(v_bs_674_, v_i_673_, v___x_684_);
switch(lean_obj_tag(v_v_683_))
{
case 0:
{
lean_object* v_code_706_; 
v_code_706_ = lean_ctor_get(v_v_683_, 2);
lean_inc_ref(v_code_706_);
v___y_687_ = v_code_706_;
goto v___jp_686_;
}
case 1:
{
lean_object* v_code_707_; 
v_code_707_ = lean_ctor_get(v_v_683_, 1);
lean_inc_ref(v_code_707_);
v___y_687_ = v_code_707_;
goto v___jp_686_;
}
case 2:
{
lean_object* v_code_708_; 
v_code_708_ = lean_ctor_get(v_v_683_, 0);
lean_inc_ref(v_code_708_);
v___y_687_ = v_code_708_;
goto v___jp_686_;
}
default: LEAN_UNREACHABLE();
}
v___jp_686_:
{
lean_object* v___y_688_; uint8_t v___y_689_; 
lean_inc(v_w_671_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_670_, v_w_671_, v___y_687_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v___y_688_ = _res.v0;
v___y_689_ = _res.v1;
}
if (v___y_689_ == 0)
{
lean_object* v_fst_690_; lean_object* v_snd_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_704_; 
v_fst_690_ = lean_ctor_get(v___y_688_, 0);
v_snd_691_ = lean_ctor_get(v___y_688_, 1);
v_isSharedCheck_704_ = !lean_is_exclusive(v___y_688_);
if (v_isSharedCheck_704_ == 0)
{
v___x_693_ = v___y_688_;
v_isShared_694_ = v_isSharedCheck_704_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_snd_691_);
lean_inc(v_fst_690_);
lean_dec(v___y_688_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_704_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_695_; lean_object* v___x_697_; 
v___x_695_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_683_, v_fst_690_);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 0, v___x_695_);
v___x_697_ = v___x_693_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v_snd_691_);
v___x_697_ = v_reuseFailAlloc_703_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
size_t v___x_698_; size_t v___x_699_; lean_object* v___x_700_; 
v___x_698_ = ((size_t)1ULL);
v___x_699_ = lean_usize_add(v_i_673_, v___x_698_);
v___x_700_ = lean_array_uset(v_bs_x27_685_, v_i_673_, v___x_697_);
v_i_673_ = v___x_699_;
v_bs_674_ = v___x_700_;
goto _start;
}
}
}
else
{
uint8_t v_tag_705_; 
lean_dec_ref(v_bs_x27_685_);
lean_dec(v_v_683_);
lean_dec(v_w_671_);
v_tag_705_ = 1;
struct lean_results_1 _res = {v___y_688_, v_tag_705_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1___boxed(lean_object* v_info_709_, lean_object* v_w_710_, lean_object* v_sz_711_, lean_object* v_i_712_, lean_object* v_bs_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
size_t v_sz_boxed_720_; size_t v_i_boxed_721_; lean_object* v_res_722_; 
v_sz_boxed_720_ = lean_unbox_usize(v_sz_711_);
lean_dec(v_sz_711_);
v_i_boxed_721_ = lean_unbox_usize(v_i_712_);
lean_dec(v_i_712_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(v_info_709_, v_w_710_, v_sz_boxed_720_, v_i_boxed_721_, v_bs_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_);
v_res_722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_722_, 0, _res.v0);
}
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec_ref(v_info_709_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___boxed(lean_object* v_info_723_, lean_object* v_w_724_, lean_object* v_c_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_){
_start:
{
lean_object* v_res_732_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_723_, v_w_724_, v_c_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_);
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
lean_dec(v_a_730_);
lean_dec_ref(v_a_729_);
lean_dec(v_a_728_);
lean_dec_ref(v_a_727_);
lean_dec_ref(v_a_726_);
lean_dec_ref(v_info_723_);
return v_res_732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(lean_object* v___y_733_){
_start:
{
uint32_t v_idx_735_; lean_object* v_ngen_736_; lean_object* v_namePrefix_737_; lean_object* v_idx_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_768_; 
v_idx_735_ = 2;
v_ngen_736_ = lean_st_ref_get_field(v___y_733_, v_idx_735_);
v_namePrefix_737_ = lean_ctor_get(v_ngen_736_, 0);
v_idx_738_ = lean_ctor_get(v_ngen_736_, 1);
v_isSharedCheck_768_ = !lean_is_exclusive(v_ngen_736_);
if (v_isSharedCheck_768_ == 0)
{
v___x_740_ = v_ngen_736_;
v_isShared_741_ = v_isSharedCheck_768_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_idx_738_);
lean_inc(v_namePrefix_737_);
lean_dec(v_ngen_736_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_768_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v_r_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
lean_inc(v_idx_738_);
lean_inc(v_namePrefix_737_);
v_r_742_ = l_Lean_Name_num___override(v_namePrefix_737_, v_idx_738_);
v___x_743_ = lean_unsigned_to_nat(1u);
v___x_744_ = lean_nat_add(v_idx_738_, v___x_743_);
lean_dec(v_idx_738_);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 1, v___x_744_);
v___x_746_ = v___x_740_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_namePrefix_737_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v___x_744_);
v___x_746_ = v_reuseFailAlloc_767_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; lean_object* v_env_748_; lean_object* v_nextMacroScope_749_; lean_object* v_auxDeclNGen_750_; lean_object* v_traceState_751_; lean_object* v_cache_752_; lean_object* v_recordedDeps_753_; lean_object* v_messages_754_; lean_object* v_infoState_755_; lean_object* v_snapshotTasks_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_765_; 
v___x_747_ = lean_st_ref_take(v___y_733_);
v_env_748_ = lean_ctor_get(v___x_747_, 0);
v_nextMacroScope_749_ = lean_ctor_get(v___x_747_, 1);
v_auxDeclNGen_750_ = lean_ctor_get(v___x_747_, 3);
v_traceState_751_ = lean_ctor_get(v___x_747_, 4);
v_cache_752_ = lean_ctor_get(v___x_747_, 5);
v_recordedDeps_753_ = lean_ctor_get(v___x_747_, 6);
v_messages_754_ = lean_ctor_get(v___x_747_, 7);
v_infoState_755_ = lean_ctor_get(v___x_747_, 8);
v_snapshotTasks_756_ = lean_ctor_get(v___x_747_, 9);
v_isSharedCheck_765_ = !lean_is_exclusive(v___x_747_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; 
v_unused_766_ = lean_ctor_get(v___x_747_, 2);
lean_dec(v_unused_766_);
v___x_758_ = v___x_747_;
v_isShared_759_ = v_isSharedCheck_765_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_snapshotTasks_756_);
lean_inc(v_infoState_755_);
lean_inc(v_messages_754_);
lean_inc(v_recordedDeps_753_);
lean_inc(v_cache_752_);
lean_inc(v_traceState_751_);
lean_inc(v_auxDeclNGen_750_);
lean_inc(v_nextMacroScope_749_);
lean_inc(v_env_748_);
lean_dec(v___x_747_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_765_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 2, v___x_746_);
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_env_748_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_nextMacroScope_749_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v___x_746_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_auxDeclNGen_750_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_traceState_751_);
lean_ctor_set(v_reuseFailAlloc_764_, 5, v_cache_752_);
lean_ctor_set(v_reuseFailAlloc_764_, 6, v_recordedDeps_753_);
lean_ctor_set(v_reuseFailAlloc_764_, 7, v_messages_754_);
lean_ctor_set(v_reuseFailAlloc_764_, 8, v_infoState_755_);
lean_ctor_set(v_reuseFailAlloc_764_, 9, v_snapshotTasks_756_);
v___x_761_ = v_reuseFailAlloc_764_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
lean_object* v___x_762_; uint8_t v_tag_763_; 
v___x_762_ = lean_st_ref_put(v___y_733_, v___x_761_);
v_tag_763_ = 0;
struct lean_results_1 _res = {v_r_742_, v_tag_763_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg___boxed(lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
lean_object* v_res_771_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_769_);
v_res_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_771_, 0, _res.v0);
}
lean_dec(v___y_769_);
return v_res_771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v___y_778_; uint8_t v___y_779_; uint8_t v_tag_780_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_776_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
v_tag_780_ = 0;
struct lean_results_1 _res = {v___y_778_, v_tag_780_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0___boxed(lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v_res_787_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
v_res_787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_787_, 0, _res.v0);
}
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec_ref(v___y_781_);
return v_res_787_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4(void){
_start:
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_794_ = lean_box(0);
v___x_795_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__3));
v___x_796_ = l_Lean_Expr_const___override(v___x_795_, v___x_794_);
return v___x_796_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(lean_object* v_x_797_, lean_object* v_info_798_, lean_object* v_c_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___y_806_; uint8_t v___y_807_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_);
v___y_806_ = _res.v0;
v___y_807_ = _res.v1;
}
if (v___y_807_ == 0)
{
lean_object* v___y_808_; uint8_t v___y_809_; 
lean_inc(v___y_806_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_798_, v___y_806_, v_c_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
if (v___y_809_ == 0)
{
lean_object* v_snd_810_; uint8_t v___x_811_; 
v_snd_810_ = lean_ctor_get(v___y_808_, 1);
v___x_811_ = lean_unbox(v_snd_810_);
if (v___x_811_ == 0)
{
lean_object* v_fst_812_; uint8_t v_tag_813_; 
lean_dec(v___y_806_);
lean_dec(v_x_797_);
v_fst_812_ = lean_ctor_get(v___y_808_, 0);
lean_inc(v_fst_812_);
lean_dec(v___y_808_);
v_tag_813_ = 0;
struct lean_results_1 _res = {v_fst_812_, v_tag_813_};
return _res;
}
else
{
lean_object* v_fst_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_843_; 
v_fst_814_ = lean_ctor_get(v___y_808_, 0);
v_isSharedCheck_843_ = !lean_is_exclusive(v___y_808_);
if (v_isSharedCheck_843_ == 0)
{
lean_object* v_unused_844_; 
v_unused_844_ = lean_ctor_get(v___y_808_, 1);
lean_dec(v_unused_844_);
v___x_816_ = v___y_808_;
v_isShared_817_ = v_isSharedCheck_843_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_fst_814_);
lean_dec(v___y_808_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_843_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v___x_818_; lean_object* v___y_819_; uint8_t v___y_820_; 
v___x_818_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_818_, v_a_802_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
if (v___y_820_ == 0)
{
lean_object* v_size_821_; uint8_t v___x_822_; lean_object* v___x_823_; lean_object* v___x_825_; 
v_size_821_ = lean_ctor_get(v_info_798_, 2);
v___x_822_ = 1;
v___x_823_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4);
lean_inc(v_size_821_);
if (v_isShared_817_ == 0)
{
lean_ctor_set_tag(v___x_816_, 11);
lean_ctor_set(v___x_816_, 1, v_x_797_);
lean_ctor_set(v___x_816_, 0, v_size_821_);
v___x_825_ = v___x_816_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_size_821_);
lean_ctor_set(v_reuseFailAlloc_841_, 1, v_x_797_);
v___x_825_ = v_reuseFailAlloc_841_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v_lctx_828_; lean_object* v_nextIdx_829_; lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_840_; 
v___x_826_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_826_, 0, v___y_806_);
lean_ctor_set(v___x_826_, 1, v___y_819_);
lean_ctor_set(v___x_826_, 2, v___x_823_);
lean_ctor_set(v___x_826_, 3, v___x_825_);
v___x_827_ = lean_st_ref_take(v_a_802_);
v_lctx_828_ = lean_ctor_get(v___x_827_, 0);
v_nextIdx_829_ = lean_ctor_get(v___x_827_, 1);
v_isSharedCheck_840_ = !lean_is_exclusive(v___x_827_);
if (v_isSharedCheck_840_ == 0)
{
v___x_831_ = v___x_827_;
v_isShared_832_ = v_isSharedCheck_840_;
goto v_resetjp_830_;
}
else
{
lean_inc(v_nextIdx_829_);
lean_inc(v_lctx_828_);
lean_dec(v___x_827_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_840_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
lean_object* v___x_833_; lean_object* v___x_835_; 
lean_inc_ref(v___x_826_);
v___x_833_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_822_, v_lctx_828_, v___x_826_);
if (v_isShared_832_ == 0)
{
lean_ctor_set(v___x_831_, 0, v___x_833_);
v___x_835_ = v___x_831_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v_nextIdx_829_);
v___x_835_ = v_reuseFailAlloc_839_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_object* v___x_836_; lean_object* v___x_837_; uint8_t v_tag_838_; 
v___x_836_ = lean_st_ref_put(v_a_802_, v___x_835_);
v___x_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_826_);
lean_ctor_set(v___x_837_, 1, v_fst_814_);
v_tag_838_ = 0;
struct lean_results_1 _res = {v___x_837_, v_tag_838_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_842_; 
lean_del_object(v___x_816_);
lean_dec(v_fst_814_);
lean_dec(v___y_806_);
lean_dec(v_x_797_);
v_tag_842_ = 1;
struct lean_results_1 _res = {v___y_819_, v_tag_842_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_845_; 
lean_dec(v___y_806_);
lean_dec(v_x_797_);
v_tag_845_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_845_};
return _res;
}
}
else
{
uint8_t v_tag_846_; 
lean_dec_ref(v_c_799_);
lean_dec(v_x_797_);
v_tag_846_ = 1;
struct lean_results_1 _res = {v___y_806_, v_tag_846_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___boxed(lean_object* v_x_847_, lean_object* v_info_848_, lean_object* v_c_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_object* v_res_856_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_847_, v_info_848_, v_c_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
v_res_856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_856_, 0, _res.v0);
}
lean_dec(v_a_854_);
lean_dec_ref(v_a_853_);
lean_dec(v_a_852_);
lean_dec_ref(v_a_851_);
lean_dec_ref(v_a_850_);
lean_dec_ref(v_info_848_);
return v_res_856_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_861_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___boxed(lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_res_871_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
v_res_871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_871_, 0, _res.v0);
}
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec_ref(v___y_865_);
return v_res_871_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(lean_object* v_x_872_, lean_object* v_as_873_, size_t v_i_874_, size_t v_stop_875_){
_start:
{
uint8_t v___x_876_; 
v___x_876_ = lean_usize_dec_eq(v_i_874_, v_stop_875_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; uint8_t v___x_878_; lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_877_ = lean_array_uget_borrowed(v_as_873_, v_i_874_);
v___x_878_ = 1;
lean_inc(v_x_872_);
v___x_879_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_872_);
v___x_880_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn(v___x_878_, v___x_877_, v___x_879_);
lean_dec(v___x_879_);
if (v___x_880_ == 0)
{
size_t v___x_881_; size_t v___x_882_; 
v___x_881_ = ((size_t)1ULL);
v___x_882_ = lean_usize_add(v_i_874_, v___x_881_);
v_i_874_ = v___x_882_;
goto _start;
}
else
{
lean_dec(v_x_872_);
return v___x_880_;
}
}
else
{
uint8_t v___x_884_; 
lean_dec(v_x_872_);
v___x_884_ = 0;
return v___x_884_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0___boxed(lean_object* v_x_885_, lean_object* v_as_886_, lean_object* v_i_887_, lean_object* v_stop_888_){
_start:
{
size_t v_i_boxed_889_; size_t v_stop_boxed_890_; uint8_t v_res_891_; lean_object* v_r_892_; 
v_i_boxed_889_ = lean_unbox_usize(v_i_887_);
lean_dec(v_i_887_);
v_stop_boxed_890_ = lean_unbox_usize(v_stop_888_);
lean_dec(v_stop_888_);
v_res_891_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_885_, v_as_886_, v_i_boxed_889_, v_stop_boxed_890_);
lean_dec_ref(v_as_886_);
v_r_892_ = lean_box(v_res_891_);
return v_r_892_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(lean_object* v_instr_893_, lean_object* v_x_894_){
_start:
{
if (lean_ptr_tag(v_instr_893_) == 0)
{
lean_object* v_decl_895_; lean_object* v_value_896_; 
v_decl_895_ = lean_ctor_get(v_instr_893_, 0);
v_value_896_ = lean_ctor_get(v_decl_895_, 3);
switch(lean_obj_tag(v_value_896_))
{
case 5:
{
lean_object* v_args_897_; lean_object* v___x_898_; lean_object* v___x_899_; uint8_t v___x_900_; 
v_args_897_ = lean_ctor_get(v_value_896_, 1);
v___x_898_ = lean_unsigned_to_nat(0u);
v___x_899_ = lean_array_get_size(v_args_897_);
v___x_900_ = lean_nat_dec_lt(v___x_898_, v___x_899_);
if (v___x_900_ == 0)
{
lean_dec(v_x_894_);
return v___x_900_;
}
else
{
if (v___x_900_ == 0)
{
lean_dec(v_x_894_);
return v___x_900_;
}
else
{
size_t v___x_901_; size_t v___x_902_; uint8_t v___x_903_; 
v___x_901_ = ((size_t)0ULL);
v___x_902_ = lean_usize_of_nat(v___x_899_);
v___x_903_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_894_, v_args_897_, v___x_901_, v___x_902_);
return v___x_903_;
}
}
}
case 12:
{
lean_object* v_args_904_; lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v_args_904_ = lean_ctor_get(v_value_896_, 2);
v___x_905_ = lean_unsigned_to_nat(0u);
v___x_906_ = lean_array_get_size(v_args_904_);
v___x_907_ = lean_nat_dec_lt(v___x_905_, v___x_906_);
if (v___x_907_ == 0)
{
lean_dec(v_x_894_);
return v___x_907_;
}
else
{
if (v___x_907_ == 0)
{
lean_dec(v_x_894_);
return v___x_907_;
}
else
{
size_t v___x_908_; size_t v___x_909_; uint8_t v___x_910_; 
v___x_908_ = ((size_t)0ULL);
v___x_909_ = lean_usize_of_nat(v___x_906_);
v___x_910_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_894_, v_args_904_, v___x_908_, v___x_909_);
return v___x_910_;
}
}
}
default: 
{
uint8_t v___x_911_; 
lean_dec(v_x_894_);
v___x_911_ = 0;
return v___x_911_;
}
}
}
else
{
uint8_t v___x_912_; 
lean_dec(v_x_894_);
v___x_912_ = 0;
return v___x_912_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing___boxed(lean_object* v_instr_913_, lean_object* v_x_914_){
_start:
{
uint8_t v_res_915_; lean_object* v_r_916_; 
v_res_915_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_913_, v_x_914_);
lean_dec_ref(v_instr_913_);
v_r_916_ = lean_box(v_res_915_);
return v_r_916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl(uint8_t v_x_917_){
_start:
{
lean_object* v___x_918_; lean_object* v___x_919_; 
v___x_918_ = lean_box(v_x_917_);
v___x_919_ = lean_obj_tag_nat(v___x_918_);
lean_dec(v___x_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl___boxed(lean_object* v_x_920_){
_start:
{
uint8_t v_x_4__boxed_921_; lean_object* v_res_922_; 
v_x_4__boxed_921_ = lean_unbox(v_x_920_);
v_res_922_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl(v_x_4__boxed_921_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg(lean_object* v_k_923_){
_start:
{
lean_inc(v_k_923_);
return v_k_923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg___boxed(lean_object* v_k_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg(v_k_924_);
lean_dec(v_k_924_);
return v_res_925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim(lean_object* v_motive_926_, lean_object* v_ctorIdx_927_, uint8_t v_t_928_, lean_object* v_h_929_, lean_object* v_k_930_){
_start:
{
lean_inc(v_k_930_);
return v_k_930_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___boxed(lean_object* v_motive_931_, lean_object* v_ctorIdx_932_, lean_object* v_t_933_, lean_object* v_h_934_, lean_object* v_k_935_){
_start:
{
uint8_t v_t_boxed_936_; lean_object* v_res_937_; 
v_t_boxed_936_ = lean_unbox(v_t_933_);
v_res_937_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim(v_motive_931_, v_ctorIdx_932_, v_t_boxed_936_, v_h_934_, v_k_935_);
lean_dec(v_k_935_);
lean_dec(v_ctorIdx_932_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg(lean_object* v_ownedArg_938_){
_start:
{
lean_inc(v_ownedArg_938_);
return v_ownedArg_938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg___boxed(lean_object* v_ownedArg_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg(v_ownedArg_939_);
lean_dec(v_ownedArg_939_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim(lean_object* v_motive_941_, uint8_t v_t_942_, lean_object* v_h_943_, lean_object* v_ownedArg_944_){
_start:
{
lean_inc(v_ownedArg_944_);
return v_ownedArg_944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___boxed(lean_object* v_motive_945_, lean_object* v_t_946_, lean_object* v_h_947_, lean_object* v_ownedArg_948_){
_start:
{
uint8_t v_t_boxed_949_; lean_object* v_res_950_; 
v_t_boxed_949_ = lean_unbox(v_t_946_);
v_res_950_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim(v_motive_945_, v_t_boxed_949_, v_h_947_, v_ownedArg_948_);
lean_dec(v_ownedArg_948_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg(lean_object* v_other_951_){
_start:
{
lean_inc(v_other_951_);
return v_other_951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg___boxed(lean_object* v_other_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg(v_other_952_);
lean_dec(v_other_952_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim(lean_object* v_motive_954_, uint8_t v_t_955_, lean_object* v_h_956_, lean_object* v_other_957_){
_start:
{
lean_inc(v_other_957_);
return v_other_957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___boxed(lean_object* v_motive_958_, lean_object* v_t_959_, lean_object* v_h_960_, lean_object* v_other_961_){
_start:
{
uint8_t v_t_boxed_962_; lean_object* v_res_963_; 
v_t_boxed_962_ = lean_unbox(v_t_959_);
v_res_963_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim(v_motive_958_, v_t_boxed_962_, v_h_960_, v_other_961_);
lean_dec(v_other_961_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg(lean_object* v_none_964_){
_start:
{
lean_inc(v_none_964_);
return v_none_964_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg___boxed(lean_object* v_none_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg(v_none_965_);
lean_dec(v_none_965_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim(lean_object* v_motive_967_, uint8_t v_t_968_, lean_object* v_h_969_, lean_object* v_none_970_){
_start:
{
lean_inc(v_none_970_);
return v_none_970_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___boxed(lean_object* v_motive_971_, lean_object* v_t_972_, lean_object* v_h_973_, lean_object* v_none_974_){
_start:
{
uint8_t v_t_boxed_975_; lean_object* v_res_976_; 
v_t_boxed_975_ = lean_unbox(v_t_972_);
v_res_976_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim(v_motive_971_, v_t_boxed_975_, v_h_973_, v_none_974_);
lean_dec(v_none_974_);
return v_res_976_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(lean_object* v_x_977_, lean_object* v_as_978_, size_t v_sz_979_, size_t v_i_980_, lean_object* v_b_981_){
_start:
{
lean_object* v_a_984_; uint8_t v___x_989_; 
v___x_989_ = lean_usize_dec_lt(v_i_980_, v_sz_979_);
if (v___x_989_ == 0)
{
uint8_t v_tag_990_; 
v_tag_990_ = 0;
struct lean_results_1 _res = {v_b_981_, v_tag_990_};
return _res;
}
else
{
lean_object* v_snd_991_; lean_object* v_fst_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1036_; 
v_snd_991_ = lean_ctor_get(v_b_981_, 1);
v_fst_992_ = lean_ctor_get(v_b_981_, 0);
v_isSharedCheck_1036_ = !lean_is_exclusive(v_b_981_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_994_ = v_b_981_;
v_isShared_995_ = v_isSharedCheck_1036_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_snd_991_);
lean_inc(v_fst_992_);
lean_dec(v_b_981_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1036_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v_array_996_; lean_object* v_start_997_; lean_object* v_stop_998_; uint8_t v___x_999_; 
v_array_996_ = lean_ctor_get(v_snd_991_, 0);
v_start_997_ = lean_ctor_get(v_snd_991_, 1);
v_stop_998_ = lean_ctor_get(v_snd_991_, 2);
v___x_999_ = lean_nat_dec_lt(v_start_997_, v_stop_998_);
if (v___x_999_ == 0)
{
lean_object* v___x_1001_; 
if (v_isShared_995_ == 0)
{
v___x_1001_ = v___x_994_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_fst_992_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_snd_991_);
v___x_1001_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
uint8_t v_tag_1002_; 
v_tag_1002_ = 0;
struct lean_results_1 _res = {v___x_1001_, v_tag_1002_};
return _res;
}
}
else
{
lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1032_; 
lean_inc(v_stop_998_);
lean_inc(v_start_997_);
lean_inc_ref(v_array_996_);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_snd_991_);
if (v_isSharedCheck_1032_ == 0)
{
lean_object* v_unused_1033_; lean_object* v_unused_1034_; lean_object* v_unused_1035_; 
v_unused_1033_ = lean_ctor_get(v_snd_991_, 2);
lean_dec(v_unused_1033_);
v_unused_1034_ = lean_ctor_get(v_snd_991_, 1);
lean_dec(v_unused_1034_);
v_unused_1035_ = lean_ctor_get(v_snd_991_, 0);
lean_dec(v_unused_1035_);
v___x_1005_ = v_snd_991_;
v_isShared_1006_ = v_isSharedCheck_1032_;
goto v_resetjp_1004_;
}
else
{
lean_dec(v_snd_991_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1032_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v_a_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1012_; 
v_a_1007_ = lean_array_uget_borrowed(v_as_978_, v_i_980_);
v___x_1008_ = lean_array_fget(v_array_996_, v_start_997_);
v___x_1009_ = lean_unsigned_to_nat(1u);
v___x_1010_ = lean_nat_add(v_start_997_, v___x_1009_);
lean_dec(v_start_997_);
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 1, v___x_1010_);
v___x_1012_ = v___x_1005_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_array_996_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v___x_1010_);
lean_ctor_set(v_reuseFailAlloc_1031_, 2, v_stop_998_);
v___x_1012_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
uint8_t v___y_1014_; 
if (lean_obj_tag(v_a_1007_) == 1)
{
lean_object* v_fvarId_1019_; uint8_t v___x_1020_; 
v_fvarId_1019_ = lean_ctor_get(v_a_1007_, 0);
v___x_1020_ = l_Lean_instBEqFVarId_beq(v_fvarId_1019_, v_x_977_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; 
lean_dec(v___x_1008_);
lean_del_object(v___x_994_);
v___x_1021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1021_, 0, v_fst_992_);
lean_ctor_set(v___x_1021_, 1, v___x_1012_);
v_a_984_ = v___x_1021_;
goto v___jp_983_;
}
else
{
uint8_t v___x_1022_; 
v___x_1022_ = lean_unbox(v_fst_992_);
switch(v___x_1022_)
{
case 0:
{
uint8_t v_borrow_1023_; 
v_borrow_1023_ = lean_ctor_get_uint8(v___x_1008_, sizeof(void*)*3);
lean_dec(v___x_1008_);
if (v_borrow_1023_ == 0)
{
uint8_t v___x_1024_; 
v___x_1024_ = lean_unbox(v_fst_992_);
lean_dec(v_fst_992_);
v___y_1014_ = v___x_1024_;
goto v___jp_1013_;
}
else
{
uint8_t v___x_1025_; 
lean_dec(v_fst_992_);
v___x_1025_ = 1;
v___y_1014_ = v___x_1025_;
goto v___jp_1013_;
}
}
case 1:
{
uint8_t v___x_1026_; 
lean_dec(v___x_1008_);
v___x_1026_ = lean_unbox(v_fst_992_);
lean_dec(v_fst_992_);
v___y_1014_ = v___x_1026_;
goto v___jp_1013_;
}
case 2:
{
uint8_t v_borrow_1027_; 
lean_dec(v_fst_992_);
v_borrow_1027_ = lean_ctor_get_uint8(v___x_1008_, sizeof(void*)*3);
lean_dec(v___x_1008_);
if (v_borrow_1027_ == 0)
{
uint8_t v___x_1028_; 
v___x_1028_ = 0;
v___y_1014_ = v___x_1028_;
goto v___jp_1013_;
}
else
{
uint8_t v___x_1029_; 
v___x_1029_ = 1;
v___y_1014_ = v___x_1029_;
goto v___jp_1013_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1030_; 
lean_dec(v___x_1008_);
lean_del_object(v___x_994_);
v___x_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1030_, 0, v_fst_992_);
lean_ctor_set(v___x_1030_, 1, v___x_1012_);
v_a_984_ = v___x_1030_;
goto v___jp_983_;
}
v___jp_1013_:
{
lean_object* v___x_1015_; lean_object* v___x_1017_; 
v___x_1015_ = lean_box(v___y_1014_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1012_);
lean_ctor_set(v___x_994_, 0, v___x_1015_);
v___x_1017_ = v___x_994_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1015_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_1012_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
v_a_984_ = v___x_1017_;
goto v___jp_983_;
}
}
}
}
}
}
}
v___jp_983_:
{
size_t v___x_985_; size_t v___x_986_; 
v___x_985_ = ((size_t)1ULL);
v___x_986_ = lean_usize_add(v_i_980_, v___x_985_);
v_i_980_ = v___x_986_;
v_b_981_ = v_a_984_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg___boxed(lean_object* v_x_1037_, lean_object* v_as_1038_, lean_object* v_sz_1039_, lean_object* v_i_1040_, lean_object* v_b_1041_, lean_object* v___y_1042_){
_start:
{
size_t v_sz_boxed_1043_; size_t v_i_boxed_1044_; lean_object* v_res_1045_; 
v_sz_boxed_1043_ = lean_unbox_usize(v_sz_1039_);
lean_dec(v_sz_1039_);
v_i_boxed_1044_ = lean_unbox_usize(v_i_1040_);
lean_dec(v_i_1040_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1037_, v_as_1038_, v_sz_boxed_1043_, v_i_boxed_1044_, v_b_1041_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec_ref(v_as_1038_);
lean_dec(v_x_1037_);
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(lean_object* v_instr_1046_, lean_object* v_x_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_){
_start:
{
switch(lean_ptr_tag(v_instr_1046_))
{
case 0:
{
lean_object* v_decl_1064_; lean_object* v_value_1065_; 
v_decl_1064_ = lean_ctor_get(v_instr_1046_, 0);
v_value_1065_ = lean_ctor_get(v_decl_1064_, 3);
lean_inc(v_value_1065_);
switch(lean_obj_tag(v_value_1065_))
{
case 9:
{
lean_object* v_fn_1066_; lean_object* v_args_1067_; lean_object* v___y_1068_; uint8_t v___y_1069_; 
lean_dec_ref_known(v_instr_1046_, 1);
v_fn_1066_ = lean_ctor_get(v_value_1065_, 0);
lean_inc(v_fn_1066_);
v_args_1067_ = lean_ctor_get(v_value_1065_, 1);
lean_inc_ref(v_args_1067_);
lean_dec_ref_known(v_value_1065_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1066_, v_a_1052_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
if (lean_obj_tag(v___y_1068_) == 1)
{
lean_object* v_val_1074_; lean_object* v_params_1075_; uint8_t v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; size_t v_sz_1082_; size_t v___x_1083_; lean_object* v___y_1084_; uint8_t v___y_1085_; 
v_val_1074_ = lean_ctor_get(v___y_1068_, 0);
lean_inc(v_val_1074_);
lean_dec_ref_known(v___y_1068_, 1);
v_params_1075_ = lean_ctor_get(v_val_1074_, 3);
lean_inc_ref(v_params_1075_);
lean_dec(v_val_1074_);
v___x_1076_ = 2;
v___x_1077_ = lean_unsigned_to_nat(0u);
v___x_1078_ = lean_array_get_size(v_params_1075_);
v___x_1079_ = l_Array_toSubarray___redArg(v_params_1075_, v___x_1077_, v___x_1078_);
v___x_1080_ = lean_box(v___x_1076_);
v___x_1081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1080_);
lean_ctor_set(v___x_1081_, 1, v___x_1079_);
v_sz_1082_ = lean_array_size(v_args_1067_);
v___x_1083_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1047_, v_args_1067_, v_sz_1082_, v___x_1083_, v___x_1081_);
v___y_1084_ = _res.v0;
v___y_1085_ = _res.v1;
}
lean_dec_ref(v_args_1067_);
lean_dec(v_x_1047_);
if (v___y_1085_ == 0)
{
lean_object* v_fst_1086_; uint8_t v_tag_1087_; 
v_fst_1086_ = lean_ctor_get(v___y_1084_, 0);
lean_inc(v_fst_1086_);
lean_dec(v___y_1084_);
v_tag_1087_ = 0;
struct lean_results_1 _res = {v_fst_1086_, v_tag_1087_};
return _res;
}
else
{
uint8_t v_tag_1088_; 
v_tag_1088_ = 1;
struct lean_results_1 _res = {v___y_1084_, v_tag_1088_};
return _res;
}
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; 
lean_dec(v___y_1068_);
v___x_1089_ = lean_unsigned_to_nat(0u);
v___x_1090_ = lean_array_get_size(v_args_1067_);
v___x_1091_ = lean_nat_dec_lt(v___x_1089_, v___x_1090_);
if (v___x_1091_ == 0)
{
lean_dec_ref(v_args_1067_);
lean_dec(v_x_1047_);
goto v___jp_1070_;
}
else
{
if (v___x_1091_ == 0)
{
lean_dec_ref(v_args_1067_);
lean_dec(v_x_1047_);
goto v___jp_1070_;
}
else
{
size_t v___x_1092_; size_t v___x_1093_; uint8_t v___x_1094_; 
v___x_1092_ = ((size_t)0ULL);
v___x_1093_ = lean_usize_of_nat(v___x_1090_);
v___x_1094_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_1047_, v_args_1067_, v___x_1092_, v___x_1093_);
lean_dec_ref(v_args_1067_);
if (v___x_1094_ == 0)
{
goto v___jp_1070_;
}
else
{
uint8_t v___x_1095_; uint8_t v_tag_1096_; lean_object* v___x_1097_; 
v___x_1095_ = 0;
v_tag_1096_ = 0;
v___x_1097_ = lean_box(v___x_1095_);
struct lean_results_1 _res = {v___x_1097_, v_tag_1096_};
return _res;
}
}
}
}
v___jp_1070_:
{
uint8_t v___x_1071_; uint8_t v_tag_1072_; lean_object* v___x_1073_; 
v___x_1071_ = 2;
v_tag_1072_ = 0;
v___x_1073_ = lean_box(v___x_1071_);
struct lean_results_1 _res = {v___x_1073_, v_tag_1072_};
return _res;
}
}
else
{
uint8_t v_tag_1098_; 
lean_dec_ref(v_args_1067_);
lean_dec(v_x_1047_);
v_tag_1098_ = 1;
struct lean_results_1 _res = {v___y_1068_, v_tag_1098_};
return _res;
}
}
case 10:
{
lean_object* v_fn_1099_; lean_object* v_args_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1116_; 
lean_dec_ref_known(v_instr_1046_, 1);
v_fn_1099_ = lean_ctor_get(v_value_1065_, 0);
v_args_1100_ = lean_ctor_get(v_value_1065_, 1);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_value_1065_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1102_ = v_value_1065_;
v_isShared_1103_ = v_isSharedCheck_1116_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_args_1100_);
lean_inc(v_fn_1099_);
lean_dec(v_value_1065_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1116_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
uint8_t v___x_1104_; lean_object* v___x_1106_; 
v___x_1104_ = 1;
if (v_isShared_1103_ == 0)
{
v___x_1106_ = v___x_1102_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_fn_1099_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_args_1100_);
v___x_1106_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_1047_);
v___x_1108_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v___x_1104_, v___x_1106_, v___x_1107_);
lean_dec(v___x_1107_);
lean_dec_ref(v___x_1106_);
if (v___x_1108_ == 0)
{
uint8_t v___x_1109_; uint8_t v_tag_1110_; lean_object* v___x_1111_; 
v___x_1109_ = 2;
v_tag_1110_ = 0;
v___x_1111_ = lean_box(v___x_1109_);
struct lean_results_1 _res = {v___x_1111_, v_tag_1110_};
return _res;
}
else
{
uint8_t v___x_1112_; uint8_t v_tag_1113_; lean_object* v___x_1114_; 
v___x_1112_ = 0;
v_tag_1113_ = 0;
v___x_1114_ = lean_box(v___x_1112_);
struct lean_results_1 _res = {v___x_1114_, v_tag_1113_};
return _res;
}
}
}
}
case 4:
{
lean_object* v_fvarId_1117_; lean_object* v_args_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1134_; 
lean_dec_ref_known(v_instr_1046_, 1);
v_fvarId_1117_ = lean_ctor_get(v_value_1065_, 0);
v_args_1118_ = lean_ctor_get(v_value_1065_, 1);
v_isSharedCheck_1134_ = !lean_is_exclusive(v_value_1065_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1120_ = v_value_1065_;
v_isShared_1121_ = v_isSharedCheck_1134_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_args_1118_);
lean_inc(v_fvarId_1117_);
lean_dec(v_value_1065_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1134_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
uint8_t v___x_1122_; lean_object* v___x_1124_; 
v___x_1122_ = 1;
if (v_isShared_1121_ == 0)
{
v___x_1124_ = v___x_1120_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_fvarId_1117_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_args_1118_);
v___x_1124_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
lean_object* v___x_1125_; uint8_t v___x_1126_; 
v___x_1125_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_1047_);
v___x_1126_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v___x_1122_, v___x_1124_, v___x_1125_);
lean_dec(v___x_1125_);
lean_dec_ref(v___x_1124_);
if (v___x_1126_ == 0)
{
uint8_t v___x_1127_; uint8_t v_tag_1128_; lean_object* v___x_1129_; 
v___x_1127_ = 2;
v_tag_1128_ = 0;
v___x_1129_ = lean_box(v___x_1127_);
struct lean_results_1 _res = {v___x_1129_, v_tag_1128_};
return _res;
}
else
{
uint8_t v___x_1130_; uint8_t v_tag_1131_; lean_object* v___x_1132_; 
v___x_1130_ = 0;
v_tag_1131_ = 0;
v___x_1132_ = lean_box(v___x_1130_);
struct lean_results_1 _res = {v___x_1132_, v_tag_1131_};
return _res;
}
}
}
}
default: 
{
lean_dec(v_value_1065_);
goto v___jp_1054_;
}
}
}
case 10:
{
lean_object* v_fn_1135_; lean_object* v_args_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v_fn_1135_ = lean_ctor_get(v_instr_1046_, 1);
lean_inc(v_fn_1135_);
v_args_1136_ = lean_ctor_get(v_instr_1046_, 2);
lean_inc_ref(v_args_1136_);
lean_dec_ref_known(v_instr_1046_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1135_, v_a_1052_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
if (lean_obj_tag(v___y_1137_) == 1)
{
lean_object* v_val_1143_; lean_object* v_params_1144_; uint8_t v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; size_t v_sz_1151_; size_t v___x_1152_; lean_object* v___y_1153_; uint8_t v___y_1154_; 
v_val_1143_ = lean_ctor_get(v___y_1137_, 0);
lean_inc(v_val_1143_);
lean_dec_ref_known(v___y_1137_, 1);
v_params_1144_ = lean_ctor_get(v_val_1143_, 3);
lean_inc_ref(v_params_1144_);
lean_dec(v_val_1143_);
v___x_1145_ = 2;
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = lean_array_get_size(v_params_1144_);
v___x_1148_ = l_Array_toSubarray___redArg(v_params_1144_, v___x_1146_, v___x_1147_);
v___x_1149_ = lean_box(v___x_1145_);
v___x_1150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1149_);
lean_ctor_set(v___x_1150_, 1, v___x_1148_);
v_sz_1151_ = lean_array_size(v_args_1136_);
v___x_1152_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1047_, v_args_1136_, v_sz_1151_, v___x_1152_, v___x_1150_);
v___y_1153_ = _res.v0;
v___y_1154_ = _res.v1;
}
lean_dec_ref(v_args_1136_);
lean_dec(v_x_1047_);
if (v___y_1154_ == 0)
{
lean_object* v_fst_1155_; uint8_t v_tag_1156_; 
v_fst_1155_ = lean_ctor_get(v___y_1153_, 0);
lean_inc(v_fst_1155_);
lean_dec(v___y_1153_);
v_tag_1156_ = 0;
struct lean_results_1 _res = {v_fst_1155_, v_tag_1156_};
return _res;
}
else
{
uint8_t v_tag_1157_; 
v_tag_1157_ = 1;
struct lean_results_1 _res = {v___y_1153_, v_tag_1157_};
return _res;
}
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; uint8_t v___x_1160_; 
lean_dec(v___y_1137_);
v___x_1158_ = lean_unsigned_to_nat(0u);
v___x_1159_ = lean_array_get_size(v_args_1136_);
v___x_1160_ = lean_nat_dec_lt(v___x_1158_, v___x_1159_);
if (v___x_1160_ == 0)
{
lean_dec_ref(v_args_1136_);
lean_dec(v_x_1047_);
goto v___jp_1139_;
}
else
{
if (v___x_1160_ == 0)
{
lean_dec_ref(v_args_1136_);
lean_dec(v_x_1047_);
goto v___jp_1139_;
}
else
{
size_t v___x_1161_; size_t v___x_1162_; uint8_t v___x_1163_; 
v___x_1161_ = ((size_t)0ULL);
v___x_1162_ = lean_usize_of_nat(v___x_1159_);
v___x_1163_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_1047_, v_args_1136_, v___x_1161_, v___x_1162_);
lean_dec_ref(v_args_1136_);
if (v___x_1163_ == 0)
{
goto v___jp_1139_;
}
else
{
uint8_t v___x_1164_; uint8_t v_tag_1165_; lean_object* v___x_1166_; 
v___x_1164_ = 0;
v_tag_1165_ = 0;
v___x_1166_ = lean_box(v___x_1164_);
struct lean_results_1 _res = {v___x_1166_, v_tag_1165_};
return _res;
}
}
}
}
v___jp_1139_:
{
uint8_t v___x_1140_; uint8_t v_tag_1141_; lean_object* v___x_1142_; 
v___x_1140_ = 2;
v_tag_1141_ = 0;
v___x_1142_ = lean_box(v___x_1140_);
struct lean_results_1 _res = {v___x_1142_, v_tag_1141_};
return _res;
}
}
else
{
uint8_t v_tag_1167_; 
lean_dec_ref(v_args_1136_);
lean_dec(v_x_1047_);
v_tag_1167_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1167_};
return _res;
}
}
default: 
{
goto v___jp_1054_;
}
}
v___jp_1054_:
{
uint8_t v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v___x_1055_ = 1;
v___x_1056_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_1047_);
v___x_1057_ = l_Lean_Compiler_LCNF_CodeDecl_dependsOn(v___x_1055_, v_instr_1046_, v___x_1056_);
lean_dec(v___x_1056_);
lean_dec_ref(v_instr_1046_);
if (v___x_1057_ == 0)
{
uint8_t v___x_1058_; uint8_t v_tag_1059_; lean_object* v___x_1060_; 
v___x_1058_ = 2;
v_tag_1059_ = 0;
v___x_1060_ = lean_box(v___x_1058_);
struct lean_results_1 _res = {v___x_1060_, v_tag_1059_};
return _res;
}
else
{
uint8_t v___x_1061_; uint8_t v_tag_1062_; lean_object* v___x_1063_; 
v___x_1061_ = 1;
v_tag_1062_ = 0;
v___x_1063_ = lean_box(v___x_1061_);
struct lean_results_1 _res = {v___x_1063_, v_tag_1062_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse___boxed(lean_object* v_instr_1168_, lean_object* v_x_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_){
_start:
{
lean_object* v_res_1176_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1168_, v_x_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_);
v_res_1176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1176_, 0, _res.v0);
}
lean_dec(v_a_1174_);
lean_dec_ref(v_a_1173_);
lean_dec(v_a_1172_);
lean_dec_ref(v_a_1171_);
lean_dec_ref(v_a_1170_);
return v_res_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(lean_object* v_x_1177_, lean_object* v_as_1178_, size_t v_sz_1179_, size_t v_i_1180_, lean_object* v_b_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1177_, v_as_1178_, v_sz_1179_, v_i_1180_, v_b_1181_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___boxed(lean_object* v_x_1190_, lean_object* v_as_1191_, lean_object* v_sz_1192_, lean_object* v_i_1193_, lean_object* v_b_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
size_t v_sz_boxed_1201_; size_t v_i_boxed_1202_; lean_object* v_res_1203_; 
v_sz_boxed_1201_ = lean_unbox_usize(v_sz_1192_);
lean_dec(v_sz_1192_);
v_i_boxed_1202_ = lean_unbox_usize(v_i_1193_);
lean_dec(v_i_1193_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(v_x_1190_, v_as_1191_, v_sz_boxed_1201_, v_i_boxed_1202_, v_b_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
v_res_1203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1203_, 0, _res.v0);
}
lean_dec(v___y_1199_);
lean_dec_ref(v___y_1198_);
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec_ref(v_as_1191_);
lean_dec(v_x_1190_);
return v_res_1203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(lean_object* v_alt_1204_, lean_object* v_f_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_){
_start:
{
lean_object* v___y_1213_; 
switch(lean_ptr_tag(v_alt_1204_))
{
case 0:
{
lean_object* v_code_1220_; 
v_code_1220_ = lean_ctor_get(v_alt_1204_, 2);
lean_inc_ref(v_code_1220_);
v___y_1213_ = v_code_1220_;
goto v___jp_1212_;
}
case 1:
{
lean_object* v_code_1221_; 
v_code_1221_ = lean_ctor_get(v_alt_1204_, 1);
lean_inc_ref(v_code_1221_);
v___y_1213_ = v_code_1221_;
goto v___jp_1212_;
}
case 2:
{
lean_object* v_code_1222_; 
v_code_1222_ = lean_ctor_get(v_alt_1204_, 0);
lean_inc_ref(v_code_1222_);
v___y_1213_ = v_code_1222_;
goto v___jp_1212_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1212_:
{
lean_object* v___x_1214_; 
lean_inc(v___y_1210_);
lean_inc_ref(v___y_1209_);
lean_inc(v___y_1208_);
lean_inc_ref(v___y_1207_);
lean_inc_ref(v___y_1206_);
v___x_1214_ = lean_apply_7(v_f_1205_, v___y_1213_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, lean_box(0));
if (lean_ptr_tag(v___x_1214_) == 0)
{
lean_object* v_a_1215_; lean_object* v___x_1216_; uint8_t v_tag_1217_; 
v_a_1215_ = lean_ctor_get(v___x_1214_, 0);
lean_inc(v_a_1215_);
lean_dec_ref_known(v___x_1214_, 1);
v___x_1216_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_1204_, v_a_1215_);
v_tag_1217_ = 0;
struct lean_results_1 _res = {v___x_1216_, v_tag_1217_};
return _res;
}
else
{
lean_object* v_a_1218_; uint8_t v_tag_1219_; 
lean_dec_ref(v_alt_1204_);
v_a_1218_ = lean_ctor_get(v___x_1214_, 0);
lean_inc(v_a_1218_);
lean_dec_ref_known(v___x_1214_, 1);
v_tag_1219_ = 1;
struct lean_results_1 _res = {v_a_1218_, v_tag_1219_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg___boxed(lean_object* v_alt_1223_, lean_object* v_f_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v_res_1231_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_alt_1223_, v_f_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec_ref(v___y_1226_);
lean_dec_ref(v___y_1225_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed(lean_object* v_x_1232_, lean_object* v_info_1233_, lean_object* v_c_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_){
_start:
{
lean_object* v_res_1241_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(v_x_1232_, v_info_1233_, v_c_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
lean_dec(v_a_1239_);
lean_dec_ref(v_a_1238_);
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
lean_dec_ref(v_a_1235_);
return v_res_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(lean_object* v_x_1242_, lean_object* v_info_1243_, lean_object* v_i_1244_, lean_object* v_as_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v___x_1252_; uint8_t v___x_1253_; 
v___x_1252_ = lean_array_get_size(v_as_1245_);
v___x_1253_ = lean_nat_dec_lt(v_i_1244_, v___x_1252_);
if (v___x_1253_ == 0)
{
uint8_t v_tag_1254_; 
lean_dec(v_i_1244_);
lean_dec_ref(v_info_1243_);
lean_dec(v_x_1242_);
v_tag_1254_ = 0;
struct lean_results_1 _res = {v_as_1245_, v_tag_1254_};
return _res;
}
else
{
lean_object* v_a_1255_; lean_object* v___x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; 
v_a_1255_ = lean_array_fget_borrowed(v_as_1245_, v_i_1244_);
lean_inc_ref(v_info_1243_);
lean_inc(v_x_1242_);
v___x_1256_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed), 9, 2);
lean_closure_set(v___x_1256_, 0, v_x_1242_);
lean_closure_set(v___x_1256_, 1, v_info_1243_);
lean_inc(v_a_1255_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_a_1255_, v___x_1256_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
size_t v___x_1259_; size_t v___x_1260_; uint8_t v___x_1261_; 
v___x_1259_ = lean_ptr_addr(v_a_1255_);
v___x_1260_ = lean_ptr_addr(v___y_1257_);
v___x_1261_ = lean_usize_dec_eq(v___x_1259_, v___x_1260_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; 
v___x_1262_ = lean_unsigned_to_nat(1u);
v___x_1263_ = lean_nat_add(v_i_1244_, v___x_1262_);
v___x_1264_ = lean_array_fset(v_as_1245_, v_i_1244_, v___y_1257_);
lean_dec(v_i_1244_);
v_i_1244_ = v___x_1263_;
v_as_1245_ = v___x_1264_;
goto _start;
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
lean_dec(v___y_1257_);
v___x_1267_ = lean_unsigned_to_nat(1u);
v___x_1268_ = lean_nat_add(v_i_1244_, v___x_1267_);
lean_dec(v_i_1244_);
v_i_1244_ = v___x_1268_;
goto _start;
}
}
else
{
uint8_t v_tag_1271_; 
lean_dec_ref(v_as_1245_);
lean_dec(v_i_1244_);
lean_dec_ref(v_info_1243_);
lean_dec(v_x_1242_);
v_tag_1271_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1271_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1(void){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1273_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_1274_ = lean_unsigned_to_nat(61u);
v___x_1275_ = lean_unsigned_to_nat(259u);
v___x_1276_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0));
v___x_1277_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_1278_ = l_mkPanicMessageWithDecl(v___x_1277_, v___x_1276_, v___x_1275_, v___x_1274_, v___x_1273_);
return v___x_1278_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(lean_object* v_x_1279_, lean_object* v_info_1280_, lean_object* v_c_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_){
_start:
{
switch(lean_ptr_tag(v_c_1281_))
{
case 0:
{
lean_object* v_decl_1288_; lean_object* v_k_1289_; uint8_t v___x_1290_; lean_object* v_instr_1291_; uint8_t v___x_1292_; uint8_t v___x_1293_; 
v_decl_1288_ = lean_ctor_get(v_c_1281_, 0);
v_k_1289_ = lean_ctor_get(v_c_1281_, 1);
v___x_1290_ = 1;
v_instr_1291_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1290_, v_c_1281_);
lean_inc(v_x_1279_);
v___x_1292_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1291_, v_x_1279_);
v___x_1293_ = 1;
if (v___x_1292_ == 0)
{
lean_object* v___y_1294_; uint8_t v___y_1295_; 
lean_inc_ref(v_k_1289_);
lean_inc_ref(v_info_1280_);
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1279_, v_info_1280_, v_k_1289_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1294_ = _res.v0;
v___y_1295_ = _res.v1;
}
if (v___y_1295_ == 0)
{
lean_object* v___y_1297_; lean_object* v_snd_1301_; uint8_t v___x_1302_; 
v_snd_1301_ = lean_ctor_get(v___y_1294_, 1);
v___x_1302_ = lean_unbox(v_snd_1301_);
if (v___x_1302_ == 0)
{
lean_object* v_fst_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1366_; 
lean_inc(v_snd_1301_);
v_fst_1303_ = lean_ctor_get(v___y_1294_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v___y_1294_);
if (v_isSharedCheck_1366_ == 0)
{
lean_object* v_unused_1367_; 
v_unused_1367_ = lean_ctor_get(v___y_1294_, 1);
lean_dec(v_unused_1367_);
v___x_1305_ = v___y_1294_;
v_isShared_1306_ = v_isSharedCheck_1366_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_fst_1303_);
lean_dec(v___y_1294_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1366_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___y_1307_; uint8_t v___y_1308_; 
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1291_, v_x_1279_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
if (v___y_1308_ == 0)
{
lean_object* v___y_1310_; lean_object* v___y_1316_; uint8_t v___x_1320_; 
v___x_1320_ = lean_unbox(v___y_1307_);
lean_dec(v___y_1307_);
switch(v___x_1320_)
{
case 0:
{
size_t v___x_1321_; size_t v___x_1322_; uint8_t v___x_1323_; 
lean_del_object(v___x_1305_);
lean_dec(v_snd_1301_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1321_ = lean_ptr_addr(v_k_1289_);
v___x_1322_ = lean_ptr_addr(v_fst_1303_);
v___x_1323_ = lean_usize_dec_eq(v___x_1321_, v___x_1322_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1330_; 
lean_inc_ref(v_decl_1288_);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1330_ == 0)
{
lean_object* v_unused_1331_; lean_object* v_unused_1332_; 
v_unused_1331_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1331_);
v_unused_1332_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1332_);
v___x_1325_ = v_c_1281_;
v_isShared_1326_ = v_isSharedCheck_1330_;
goto v_resetjp_1324_;
}
else
{
lean_dec(v_c_1281_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1330_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1328_; 
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 1, v_fst_1303_);
v___x_1328_ = v___x_1325_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_decl_1288_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v_fst_1303_);
v___x_1328_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
v___y_1316_ = v___x_1328_;
goto v___jp_1315_;
}
}
}
else
{
lean_dec(v_fst_1303_);
v___y_1316_ = v_c_1281_;
goto v___jp_1315_;
}
}
case 1:
{
lean_object* v___y_1333_; uint8_t v___y_1334_; 
lean_del_object(v___x_1305_);
lean_dec(v_snd_1301_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1279_, v_info_1280_, v_fst_1303_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
lean_dec_ref(v_info_1280_);
if (v___y_1334_ == 0)
{
lean_object* v___y_1336_; size_t v___x_1340_; size_t v___x_1341_; uint8_t v___x_1342_; 
v___x_1340_ = lean_ptr_addr(v_k_1289_);
v___x_1341_ = lean_ptr_addr(v___y_1333_);
v___x_1342_ = lean_usize_dec_eq(v___x_1340_, v___x_1341_);
if (v___x_1342_ == 0)
{
lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1349_; 
lean_inc_ref(v_decl_1288_);
v_isSharedCheck_1349_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1349_ == 0)
{
lean_object* v_unused_1350_; lean_object* v_unused_1351_; 
v_unused_1350_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1350_);
v_unused_1351_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1351_);
v___x_1344_ = v_c_1281_;
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
else
{
lean_dec(v_c_1281_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1347_; 
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 1, v___y_1333_);
v___x_1347_ = v___x_1344_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v_decl_1288_);
lean_ctor_set(v_reuseFailAlloc_1348_, 1, v___y_1333_);
v___x_1347_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
v___y_1336_ = v___x_1347_;
goto v___jp_1335_;
}
}
}
else
{
lean_dec(v___y_1333_);
v___y_1336_ = v_c_1281_;
goto v___jp_1335_;
}
v___jp_1335_:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; uint8_t v_tag_1339_; 
v___x_1337_ = lean_box(v___x_1293_);
v___x_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1338_, 0, v___y_1336_);
lean_ctor_set(v___x_1338_, 1, v___x_1337_);
v_tag_1339_ = 0;
struct lean_results_1 _res = {v___x_1338_, v_tag_1339_};
return _res;
}
}
else
{
uint8_t v_tag_1352_; 
lean_dec_ref_known(v_c_1281_, 2);
v_tag_1352_ = 1;
struct lean_results_1 _res = {v___y_1333_, v_tag_1352_};
return _res;
}
}
case 2:
{
size_t v___x_1353_; size_t v___x_1354_; uint8_t v___x_1355_; 
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1353_ = lean_ptr_addr(v_k_1289_);
v___x_1354_ = lean_ptr_addr(v_fst_1303_);
v___x_1355_ = lean_usize_dec_eq(v___x_1353_, v___x_1354_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1357_; uint8_t v_isShared_1358_; uint8_t v_isSharedCheck_1362_; 
lean_inc_ref(v_decl_1288_);
v_isSharedCheck_1362_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1362_ == 0)
{
lean_object* v_unused_1363_; lean_object* v_unused_1364_; 
v_unused_1363_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1363_);
v_unused_1364_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1364_);
v___x_1357_ = v_c_1281_;
v_isShared_1358_ = v_isSharedCheck_1362_;
goto v_resetjp_1356_;
}
else
{
lean_dec(v_c_1281_);
v___x_1357_ = lean_box(0);
v_isShared_1358_ = v_isSharedCheck_1362_;
goto v_resetjp_1356_;
}
v_resetjp_1356_:
{
lean_object* v___x_1360_; 
if (v_isShared_1358_ == 0)
{
lean_ctor_set(v___x_1357_, 1, v_fst_1303_);
v___x_1360_ = v___x_1357_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_decl_1288_);
lean_ctor_set(v_reuseFailAlloc_1361_, 1, v_fst_1303_);
v___x_1360_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
v___y_1310_ = v___x_1360_;
goto v___jp_1309_;
}
}
}
else
{
lean_dec(v_fst_1303_);
v___y_1310_ = v_c_1281_;
goto v___jp_1309_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1309_:
{
lean_object* v___x_1312_; 
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 0, v___y_1310_);
v___x_1312_ = v___x_1305_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___y_1310_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_snd_1301_);
v___x_1312_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
uint8_t v_tag_1313_; 
v_tag_1313_ = 0;
struct lean_results_1 _res = {v___x_1312_, v_tag_1313_};
return _res;
}
}
v___jp_1315_:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v_tag_1319_; 
v___x_1317_ = lean_box(v___x_1293_);
v___x_1318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1318_, 0, v___y_1316_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
v_tag_1319_ = 0;
struct lean_results_1 _res = {v___x_1318_, v_tag_1319_};
return _res;
}
}
else
{
uint8_t v_tag_1365_; 
lean_del_object(v___x_1305_);
lean_dec(v_fst_1303_);
lean_dec(v_snd_1301_);
lean_dec_ref_known(v_c_1281_, 2);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_tag_1365_ = 1;
struct lean_results_1 _res = {v___y_1307_, v_tag_1365_};
return _res;
}
}
}
else
{
lean_object* v_fst_1368_; size_t v___x_1369_; size_t v___x_1370_; uint8_t v___x_1371_; 
lean_dec_ref(v_instr_1291_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_fst_1368_ = lean_ctor_get(v___y_1294_, 0);
lean_inc(v_fst_1368_);
lean_dec(v___y_1294_);
v___x_1369_ = lean_ptr_addr(v_k_1289_);
v___x_1370_ = lean_ptr_addr(v_fst_1368_);
v___x_1371_ = lean_usize_dec_eq(v___x_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1378_; 
lean_inc_ref(v_decl_1288_);
v_isSharedCheck_1378_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1378_ == 0)
{
lean_object* v_unused_1379_; lean_object* v_unused_1380_; 
v_unused_1379_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1379_);
v_unused_1380_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1380_);
v___x_1373_ = v_c_1281_;
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
else
{
lean_dec(v_c_1281_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1376_; 
if (v_isShared_1374_ == 0)
{
lean_ctor_set(v___x_1373_, 1, v_fst_1368_);
v___x_1376_ = v___x_1373_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_decl_1288_);
lean_ctor_set(v_reuseFailAlloc_1377_, 1, v_fst_1368_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
v___y_1297_ = v___x_1376_;
goto v___jp_1296_;
}
}
}
else
{
lean_dec(v_fst_1368_);
v___y_1297_ = v_c_1281_;
goto v___jp_1296_;
}
}
v___jp_1296_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v_tag_1300_; 
v___x_1298_ = lean_box(v___x_1293_);
v___x_1299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___y_1297_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v_tag_1300_ = 0;
struct lean_results_1 _res = {v___x_1299_, v_tag_1300_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1291_);
lean_dec_ref_known(v_c_1281_, 2);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
struct lean_results_1 _res = {v___y_1294_, v___y_1295_};
return _res;
}
}
else
{
lean_object* v___x_1381_; lean_object* v___x_1382_; uint8_t v_tag_1383_; 
lean_dec_ref(v_instr_1291_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1381_ = lean_box(v___x_1293_);
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v_c_1281_);
lean_ctor_set(v___x_1382_, 1, v___x_1381_);
v_tag_1383_ = 0;
struct lean_results_1 _res = {v___x_1382_, v_tag_1383_};
return _res;
}
}
case 2:
{
lean_object* v_decl_1384_; lean_object* v_k_1385_; lean_object* v___y_1386_; uint8_t v___y_1387_; 
v_decl_1384_ = lean_ctor_get(v_c_1281_, 0);
v_k_1385_ = lean_ctor_get(v_c_1281_, 1);
lean_inc_ref(v_k_1385_);
lean_inc_ref(v_info_1280_);
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1279_, v_info_1280_, v_k_1385_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1386_ = _res.v0;
v___y_1387_ = _res.v1;
}
if (v___y_1387_ == 0)
{
lean_object* v_fst_1388_; lean_object* v_snd_1389_; lean_object* v_params_1390_; lean_object* v_type_1391_; lean_object* v_value_1392_; uint8_t v___x_1393_; lean_object* v___y_1394_; uint8_t v___y_1395_; 
v_fst_1388_ = lean_ctor_get(v___y_1386_, 0);
lean_inc(v_fst_1388_);
v_snd_1389_ = lean_ctor_get(v___y_1386_, 1);
lean_inc(v_snd_1389_);
lean_dec(v___y_1386_);
v_params_1390_ = lean_ctor_get(v_decl_1384_, 2);
v_type_1391_ = lean_ctor_get(v_decl_1384_, 3);
v_value_1392_ = lean_ctor_get(v_decl_1384_, 4);
v___x_1393_ = 1;
lean_inc_ref(v_value_1392_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1279_, v_info_1280_, v_value_1392_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1394_ = _res.v0;
v___y_1395_ = _res.v1;
}
if (v___y_1395_ == 0)
{
lean_object* v_fst_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1433_; 
v_fst_1396_ = lean_ctor_get(v___y_1394_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___y_1394_);
if (v_isSharedCheck_1433_ == 0)
{
lean_object* v_unused_1434_; 
v_unused_1434_ = lean_ctor_get(v___y_1394_, 1);
lean_dec(v_unused_1434_);
v___x_1398_ = v___y_1394_;
v_isShared_1399_ = v_isSharedCheck_1433_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_fst_1396_);
lean_dec(v___y_1394_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1433_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___y_1400_; uint8_t v___y_1401_; 
lean_inc_ref(v_params_1390_);
lean_inc_ref(v_type_1391_);
lean_inc_ref(v_decl_1384_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1393_, v_decl_1384_, v_type_1391_, v_params_1390_, v_fst_1396_, v_a_1284_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
if (v___y_1401_ == 0)
{
lean_object* v___y_1403_; size_t v___x_1408_; size_t v___x_1409_; uint8_t v___x_1410_; 
v___x_1408_ = lean_ptr_addr(v_k_1385_);
v___x_1409_ = lean_ptr_addr(v_fst_1388_);
v___x_1410_ = lean_usize_dec_eq(v___x_1408_, v___x_1409_);
if (v___x_1410_ == 0)
{
lean_object* v___x_1412_; uint8_t v_isShared_1413_; uint8_t v_isSharedCheck_1417_; 
v_isSharedCheck_1417_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1417_ == 0)
{
lean_object* v_unused_1418_; lean_object* v_unused_1419_; 
v_unused_1418_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1418_);
v_unused_1419_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1419_);
v___x_1412_ = v_c_1281_;
v_isShared_1413_ = v_isSharedCheck_1417_;
goto v_resetjp_1411_;
}
else
{
lean_dec(v_c_1281_);
v___x_1412_ = lean_box(0);
v_isShared_1413_ = v_isSharedCheck_1417_;
goto v_resetjp_1411_;
}
v_resetjp_1411_:
{
lean_object* v___x_1415_; 
if (v_isShared_1413_ == 0)
{
lean_ctor_set(v___x_1412_, 1, v_fst_1388_);
lean_ctor_set(v___x_1412_, 0, v___y_1400_);
v___x_1415_ = v___x_1412_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v___y_1400_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_fst_1388_);
v___x_1415_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
v___y_1403_ = v___x_1415_;
goto v___jp_1402_;
}
}
}
else
{
size_t v___x_1420_; size_t v___x_1421_; uint8_t v___x_1422_; 
v___x_1420_ = lean_ptr_addr(v_decl_1384_);
v___x_1421_ = lean_ptr_addr(v___y_1400_);
v___x_1422_ = lean_usize_dec_eq(v___x_1420_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1429_; 
v_isSharedCheck_1429_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1429_ == 0)
{
lean_object* v_unused_1430_; lean_object* v_unused_1431_; 
v_unused_1430_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1430_);
v_unused_1431_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1431_);
v___x_1424_ = v_c_1281_;
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
else
{
lean_dec(v_c_1281_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1429_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___x_1427_; 
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 1, v_fst_1388_);
lean_ctor_set(v___x_1424_, 0, v___y_1400_);
v___x_1427_ = v___x_1424_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v___y_1400_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v_fst_1388_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
v___y_1403_ = v___x_1427_;
goto v___jp_1402_;
}
}
}
else
{
lean_dec(v___y_1400_);
lean_dec(v_fst_1388_);
v___y_1403_ = v_c_1281_;
goto v___jp_1402_;
}
}
v___jp_1402_:
{
lean_object* v___x_1405_; 
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 1, v_snd_1389_);
lean_ctor_set(v___x_1398_, 0, v___y_1403_);
v___x_1405_ = v___x_1398_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___y_1403_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v_snd_1389_);
v___x_1405_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
uint8_t v_tag_1406_; 
v_tag_1406_ = 0;
struct lean_results_1 _res = {v___x_1405_, v_tag_1406_};
return _res;
}
}
}
else
{
uint8_t v_tag_1432_; 
lean_del_object(v___x_1398_);
lean_dec(v_snd_1389_);
lean_dec(v_fst_1388_);
lean_dec_ref_known(v_c_1281_, 2);
v_tag_1432_ = 1;
struct lean_results_1 _res = {v___y_1400_, v_tag_1432_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1389_);
lean_dec(v_fst_1388_);
lean_dec_ref_known(v_c_1281_, 2);
struct lean_results_1 _res = {v___y_1394_, v___y_1395_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_1281_, 2);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
struct lean_results_1 _res = {v___y_1386_, v___y_1387_};
return _res;
}
}
case 3:
{
lean_object* v___y_1435_; uint8_t v___y_1436_; 
lean_dec_ref(v_info_1280_);
lean_inc_ref(v_c_1281_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1281_, v_x_1279_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1435_ = _res.v0;
v___y_1436_ = _res.v1;
}
if (v___y_1436_ == 0)
{
lean_object* v___x_1437_; uint8_t v_tag_1438_; 
v___x_1437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1437_, 0, v_c_1281_);
lean_ctor_set(v___x_1437_, 1, v___y_1435_);
v_tag_1438_ = 0;
struct lean_results_1 _res = {v___x_1437_, v_tag_1438_};
return _res;
}
else
{
uint8_t v_tag_1439_; 
lean_dec_ref_known(v_c_1281_, 2);
v_tag_1439_ = 1;
struct lean_results_1 _res = {v___y_1435_, v_tag_1439_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
v_cases_1440_ = lean_ctor_get(v_c_1281_, 0);
lean_inc_ref(v_cases_1440_);
lean_inc(v_x_1279_);
lean_inc_ref(v_c_1281_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1281_, v_x_1279_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
uint8_t v___x_1443_; 
v___x_1443_ = lean_unbox(v___y_1441_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; uint8_t v_tag_1445_; 
lean_dec_ref(v_cases_1440_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1444_, 0, v_c_1281_);
lean_ctor_set(v___x_1444_, 1, v___y_1441_);
v_tag_1445_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1445_};
return _res;
}
else
{
lean_object* v_typeName_1446_; lean_object* v_resultType_1447_; lean_object* v_discr_1448_; lean_object* v_alts_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1475_; 
v_typeName_1446_ = lean_ctor_get(v_cases_1440_, 0);
v_resultType_1447_ = lean_ctor_get(v_cases_1440_, 1);
v_discr_1448_ = lean_ctor_get(v_cases_1440_, 2);
v_alts_1449_ = lean_ctor_get(v_cases_1440_, 3);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_cases_1440_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1451_ = v_cases_1440_;
v_isShared_1452_ = v_isSharedCheck_1475_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_alts_1449_);
lean_inc(v_discr_1448_);
lean_inc(v_resultType_1447_);
lean_inc(v_typeName_1446_);
lean_dec(v_cases_1440_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1475_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
v___x_1453_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1449_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(v_x_1279_, v_info_1280_, v___x_1453_, v_alts_1449_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___y_1457_; size_t v___x_1460_; size_t v___x_1461_; uint8_t v___x_1462_; 
v___x_1460_ = lean_ptr_addr(v_alts_1449_);
lean_dec_ref(v_alts_1449_);
v___x_1461_ = lean_ptr_addr(v___y_1454_);
v___x_1462_ = lean_usize_dec_eq(v___x_1460_, v___x_1461_);
if (v___x_1462_ == 0)
{
lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1472_; 
v_isSharedCheck_1472_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1472_ == 0)
{
lean_object* v_unused_1473_; 
v_unused_1473_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1473_);
v___x_1464_ = v_c_1281_;
v_isShared_1465_ = v_isSharedCheck_1472_;
goto v_resetjp_1463_;
}
else
{
lean_dec(v_c_1281_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1472_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1467_; 
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 3, v___y_1454_);
v___x_1467_ = v___x_1451_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v_typeName_1446_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_resultType_1447_);
lean_ctor_set(v_reuseFailAlloc_1471_, 2, v_discr_1448_);
lean_ctor_set(v_reuseFailAlloc_1471_, 3, v___y_1454_);
v___x_1467_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
lean_object* v___x_1469_; 
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 0, v___x_1467_);
v___x_1469_ = v___x_1464_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
v___y_1457_ = v___x_1469_;
goto v___jp_1456_;
}
}
}
}
else
{
lean_dec(v___y_1454_);
lean_del_object(v___x_1451_);
lean_dec(v_discr_1448_);
lean_dec_ref(v_resultType_1447_);
lean_dec(v_typeName_1446_);
v___y_1457_ = v_c_1281_;
goto v___jp_1456_;
}
v___jp_1456_:
{
lean_object* v___x_1458_; uint8_t v_tag_1459_; 
v___x_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___y_1457_);
lean_ctor_set(v___x_1458_, 1, v___y_1441_);
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1459_};
return _res;
}
}
else
{
uint8_t v_tag_1474_; 
lean_del_object(v___x_1451_);
lean_dec_ref(v_alts_1449_);
lean_dec(v_discr_1448_);
lean_dec_ref(v_resultType_1447_);
lean_dec(v_typeName_1446_);
lean_dec(v___y_1441_);
lean_dec_ref_known(v_c_1281_, 1);
v_tag_1474_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1474_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1476_; 
lean_dec_ref_known(v_c_1281_, 1);
lean_dec_ref(v_cases_1440_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_tag_1476_ = 1;
struct lean_results_1 _res = {v___y_1441_, v_tag_1476_};
return _res;
}
}
case 5:
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
lean_dec_ref(v_info_1280_);
lean_inc_ref(v_c_1281_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1281_, v_x_1279_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v___x_1479_; uint8_t v_tag_1480_; 
v___x_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1479_, 0, v_c_1281_);
lean_ctor_set(v___x_1479_, 1, v___y_1477_);
v_tag_1480_ = 0;
struct lean_results_1 _res = {v___x_1479_, v_tag_1480_};
return _res;
}
else
{
uint8_t v_tag_1481_; 
lean_dec_ref_known(v_c_1281_, 1);
v_tag_1481_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1481_};
return _res;
}
}
case 6:
{
lean_object* v___y_1482_; uint8_t v___y_1483_; 
lean_dec_ref(v_info_1280_);
lean_inc_ref(v_c_1281_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1281_, v_x_1279_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
if (v___y_1483_ == 0)
{
lean_object* v___x_1484_; uint8_t v_tag_1485_; 
v___x_1484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1484_, 0, v_c_1281_);
lean_ctor_set(v___x_1484_, 1, v___y_1482_);
v_tag_1485_ = 0;
struct lean_results_1 _res = {v___x_1484_, v_tag_1485_};
return _res;
}
else
{
uint8_t v_tag_1486_; 
lean_dec_ref_known(v_c_1281_, 1);
v_tag_1486_ = 1;
struct lean_results_1 _res = {v___y_1482_, v_tag_1486_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_1487_; lean_object* v_i_1488_; lean_object* v_y_1489_; lean_object* v_k_1490_; uint8_t v___x_1491_; lean_object* v_instr_1492_; uint8_t v___x_1493_; uint8_t v___x_1494_; 
v_fvarId_1487_ = lean_ctor_get(v_c_1281_, 0);
v_i_1488_ = lean_ctor_get(v_c_1281_, 1);
v_y_1489_ = lean_ctor_get(v_c_1281_, 2);
v_k_1490_ = lean_ctor_get(v_c_1281_, 3);
v___x_1491_ = 1;
v_instr_1492_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1491_, v_c_1281_);
lean_inc(v_x_1279_);
v___x_1493_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1492_, v_x_1279_);
v___x_1494_ = 1;
if (v___x_1493_ == 0)
{
lean_object* v___y_1495_; uint8_t v___y_1496_; 
lean_inc_ref(v_k_1490_);
lean_inc_ref(v_info_1280_);
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1279_, v_info_1280_, v_k_1490_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1495_ = _res.v0;
v___y_1496_ = _res.v1;
}
if (v___y_1496_ == 0)
{
lean_object* v___y_1498_; lean_object* v_snd_1502_; uint8_t v___x_1503_; 
v_snd_1502_ = lean_ctor_get(v___y_1495_, 1);
v___x_1503_ = lean_unbox(v_snd_1502_);
if (v___x_1503_ == 0)
{
lean_object* v_fst_1504_; lean_object* v___x_1506_; uint8_t v_isShared_1507_; uint8_t v_isSharedCheck_1573_; 
lean_inc(v_snd_1502_);
v_fst_1504_ = lean_ctor_get(v___y_1495_, 0);
v_isSharedCheck_1573_ = !lean_is_exclusive(v___y_1495_);
if (v_isSharedCheck_1573_ == 0)
{
lean_object* v_unused_1574_; 
v_unused_1574_ = lean_ctor_get(v___y_1495_, 1);
lean_dec(v_unused_1574_);
v___x_1506_ = v___y_1495_;
v_isShared_1507_ = v_isSharedCheck_1573_;
goto v_resetjp_1505_;
}
else
{
lean_inc(v_fst_1504_);
lean_dec(v___y_1495_);
v___x_1506_ = lean_box(0);
v_isShared_1507_ = v_isSharedCheck_1573_;
goto v_resetjp_1505_;
}
v_resetjp_1505_:
{
lean_object* v___y_1508_; uint8_t v___y_1509_; 
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1492_, v_x_1279_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
lean_object* v___y_1511_; lean_object* v___y_1517_; uint8_t v___x_1521_; 
v___x_1521_ = lean_unbox(v___y_1508_);
lean_dec(v___y_1508_);
switch(v___x_1521_)
{
case 0:
{
size_t v___x_1522_; size_t v___x_1523_; uint8_t v___x_1524_; 
lean_del_object(v___x_1506_);
lean_dec(v_snd_1502_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1522_ = lean_ptr_addr(v_k_1490_);
v___x_1523_ = lean_ptr_addr(v_fst_1504_);
v___x_1524_ = lean_usize_dec_eq(v___x_1522_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1526_; uint8_t v_isShared_1527_; uint8_t v_isSharedCheck_1531_; 
lean_inc(v_y_1489_);
lean_inc(v_i_1488_);
lean_inc(v_fvarId_1487_);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1531_ == 0)
{
lean_object* v_unused_1532_; lean_object* v_unused_1533_; lean_object* v_unused_1534_; lean_object* v_unused_1535_; 
v_unused_1532_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1532_);
v_unused_1533_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1533_);
v_unused_1534_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1534_);
v_unused_1535_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1535_);
v___x_1526_ = v_c_1281_;
v_isShared_1527_ = v_isSharedCheck_1531_;
goto v_resetjp_1525_;
}
else
{
lean_dec(v_c_1281_);
v___x_1526_ = lean_box(0);
v_isShared_1527_ = v_isSharedCheck_1531_;
goto v_resetjp_1525_;
}
v_resetjp_1525_:
{
lean_object* v___x_1529_; 
if (v_isShared_1527_ == 0)
{
lean_ctor_set(v___x_1526_, 3, v_fst_1504_);
v___x_1529_ = v___x_1526_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v_fvarId_1487_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v_i_1488_);
lean_ctor_set(v_reuseFailAlloc_1530_, 2, v_y_1489_);
lean_ctor_set(v_reuseFailAlloc_1530_, 3, v_fst_1504_);
v___x_1529_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
v___y_1517_ = v___x_1529_;
goto v___jp_1516_;
}
}
}
else
{
lean_dec(v_fst_1504_);
v___y_1517_ = v_c_1281_;
goto v___jp_1516_;
}
}
case 1:
{
lean_object* v___y_1536_; uint8_t v___y_1537_; 
lean_del_object(v___x_1506_);
lean_dec(v_snd_1502_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1279_, v_info_1280_, v_fst_1504_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1536_ = _res.v0;
v___y_1537_ = _res.v1;
}
lean_dec_ref(v_info_1280_);
if (v___y_1537_ == 0)
{
lean_object* v___y_1539_; size_t v___x_1543_; size_t v___x_1544_; uint8_t v___x_1545_; 
v___x_1543_ = lean_ptr_addr(v_k_1490_);
v___x_1544_ = lean_ptr_addr(v___y_1536_);
v___x_1545_ = lean_usize_dec_eq(v___x_1543_, v___x_1544_);
if (v___x_1545_ == 0)
{
lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1552_; 
lean_inc(v_y_1489_);
lean_inc(v_i_1488_);
lean_inc(v_fvarId_1487_);
v_isSharedCheck_1552_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1552_ == 0)
{
lean_object* v_unused_1553_; lean_object* v_unused_1554_; lean_object* v_unused_1555_; lean_object* v_unused_1556_; 
v_unused_1553_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1553_);
v_unused_1554_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1554_);
v_unused_1555_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1555_);
v_unused_1556_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1556_);
v___x_1547_ = v_c_1281_;
v_isShared_1548_ = v_isSharedCheck_1552_;
goto v_resetjp_1546_;
}
else
{
lean_dec(v_c_1281_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1552_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1550_; 
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 3, v___y_1536_);
v___x_1550_ = v___x_1547_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_fvarId_1487_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_i_1488_);
lean_ctor_set(v_reuseFailAlloc_1551_, 2, v_y_1489_);
lean_ctor_set(v_reuseFailAlloc_1551_, 3, v___y_1536_);
v___x_1550_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
v___y_1539_ = v___x_1550_;
goto v___jp_1538_;
}
}
}
else
{
lean_dec(v___y_1536_);
v___y_1539_ = v_c_1281_;
goto v___jp_1538_;
}
v___jp_1538_:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; uint8_t v_tag_1542_; 
v___x_1540_ = lean_box(v___x_1494_);
v___x_1541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1541_, 0, v___y_1539_);
lean_ctor_set(v___x_1541_, 1, v___x_1540_);
v_tag_1542_ = 0;
struct lean_results_1 _res = {v___x_1541_, v_tag_1542_};
return _res;
}
}
else
{
uint8_t v_tag_1557_; 
lean_dec_ref_known(v_c_1281_, 4);
v_tag_1557_ = 1;
struct lean_results_1 _res = {v___y_1536_, v_tag_1557_};
return _res;
}
}
case 2:
{
size_t v___x_1558_; size_t v___x_1559_; uint8_t v___x_1560_; 
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1558_ = lean_ptr_addr(v_k_1490_);
v___x_1559_ = lean_ptr_addr(v_fst_1504_);
v___x_1560_ = lean_usize_dec_eq(v___x_1558_, v___x_1559_);
if (v___x_1560_ == 0)
{
lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1567_; 
lean_inc(v_y_1489_);
lean_inc(v_i_1488_);
lean_inc(v_fvarId_1487_);
v_isSharedCheck_1567_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1567_ == 0)
{
lean_object* v_unused_1568_; lean_object* v_unused_1569_; lean_object* v_unused_1570_; lean_object* v_unused_1571_; 
v_unused_1568_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1568_);
v_unused_1569_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1569_);
v_unused_1570_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1570_);
v_unused_1571_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1571_);
v___x_1562_ = v_c_1281_;
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
else
{
lean_dec(v_c_1281_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1565_; 
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 3, v_fst_1504_);
v___x_1565_ = v___x_1562_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_fvarId_1487_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v_i_1488_);
lean_ctor_set(v_reuseFailAlloc_1566_, 2, v_y_1489_);
lean_ctor_set(v_reuseFailAlloc_1566_, 3, v_fst_1504_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
v___y_1511_ = v___x_1565_;
goto v___jp_1510_;
}
}
}
else
{
lean_dec(v_fst_1504_);
v___y_1511_ = v_c_1281_;
goto v___jp_1510_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1510_:
{
lean_object* v___x_1513_; 
if (v_isShared_1507_ == 0)
{
lean_ctor_set(v___x_1506_, 0, v___y_1511_);
v___x_1513_ = v___x_1506_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___y_1511_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v_snd_1502_);
v___x_1513_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
uint8_t v_tag_1514_; 
v_tag_1514_ = 0;
struct lean_results_1 _res = {v___x_1513_, v_tag_1514_};
return _res;
}
}
v___jp_1516_:
{
lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v_tag_1520_; 
v___x_1518_ = lean_box(v___x_1494_);
v___x_1519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___y_1517_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
v_tag_1520_ = 0;
struct lean_results_1 _res = {v___x_1519_, v_tag_1520_};
return _res;
}
}
else
{
uint8_t v_tag_1572_; 
lean_del_object(v___x_1506_);
lean_dec(v_fst_1504_);
lean_dec(v_snd_1502_);
lean_dec_ref_known(v_c_1281_, 4);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_tag_1572_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1572_};
return _res;
}
}
}
else
{
lean_object* v_fst_1575_; size_t v___x_1576_; size_t v___x_1577_; uint8_t v___x_1578_; 
lean_dec_ref(v_instr_1492_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_fst_1575_ = lean_ctor_get(v___y_1495_, 0);
lean_inc(v_fst_1575_);
lean_dec(v___y_1495_);
v___x_1576_ = lean_ptr_addr(v_k_1490_);
v___x_1577_ = lean_ptr_addr(v_fst_1575_);
v___x_1578_ = lean_usize_dec_eq(v___x_1576_, v___x_1577_);
if (v___x_1578_ == 0)
{
lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1585_; 
lean_inc(v_y_1489_);
lean_inc(v_i_1488_);
lean_inc(v_fvarId_1487_);
v_isSharedCheck_1585_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1585_ == 0)
{
lean_object* v_unused_1586_; lean_object* v_unused_1587_; lean_object* v_unused_1588_; lean_object* v_unused_1589_; 
v_unused_1586_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1586_);
v_unused_1587_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1587_);
v_unused_1588_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1588_);
v_unused_1589_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1589_);
v___x_1580_ = v_c_1281_;
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
else
{
lean_dec(v_c_1281_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1583_; 
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 3, v_fst_1575_);
v___x_1583_ = v___x_1580_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_fvarId_1487_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_i_1488_);
lean_ctor_set(v_reuseFailAlloc_1584_, 2, v_y_1489_);
lean_ctor_set(v_reuseFailAlloc_1584_, 3, v_fst_1575_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
v___y_1498_ = v___x_1583_;
goto v___jp_1497_;
}
}
}
else
{
lean_dec(v_fst_1575_);
v___y_1498_ = v_c_1281_;
goto v___jp_1497_;
}
}
v___jp_1497_:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; uint8_t v_tag_1501_; 
v___x_1499_ = lean_box(v___x_1494_);
v___x_1500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1500_, 0, v___y_1498_);
lean_ctor_set(v___x_1500_, 1, v___x_1499_);
v_tag_1501_ = 0;
struct lean_results_1 _res = {v___x_1500_, v_tag_1501_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1492_);
lean_dec_ref_known(v_c_1281_, 4);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
struct lean_results_1 _res = {v___y_1495_, v___y_1496_};
return _res;
}
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v_tag_1592_; 
lean_dec_ref(v_instr_1492_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1590_ = lean_box(v___x_1494_);
v___x_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1591_, 0, v_c_1281_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v_tag_1592_ = 0;
struct lean_results_1 _res = {v___x_1591_, v_tag_1592_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_1593_; lean_object* v_i_1594_; lean_object* v_offset_1595_; lean_object* v_y_1596_; lean_object* v_ty_1597_; lean_object* v_k_1598_; uint8_t v___x_1599_; lean_object* v_instr_1600_; uint8_t v___x_1601_; uint8_t v___x_1602_; 
v_fvarId_1593_ = lean_ctor_get(v_c_1281_, 0);
v_i_1594_ = lean_ctor_get(v_c_1281_, 1);
v_offset_1595_ = lean_ctor_get(v_c_1281_, 2);
v_y_1596_ = lean_ctor_get(v_c_1281_, 3);
v_ty_1597_ = lean_ctor_get(v_c_1281_, 4);
v_k_1598_ = lean_ctor_get(v_c_1281_, 5);
v___x_1599_ = 1;
v_instr_1600_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1599_, v_c_1281_);
lean_inc(v_x_1279_);
v___x_1601_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1600_, v_x_1279_);
v___x_1602_ = 1;
if (v___x_1601_ == 0)
{
lean_object* v___y_1603_; uint8_t v___y_1604_; 
lean_inc_ref(v_k_1598_);
lean_inc_ref(v_info_1280_);
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1279_, v_info_1280_, v_k_1598_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1603_ = _res.v0;
v___y_1604_ = _res.v1;
}
if (v___y_1604_ == 0)
{
lean_object* v___y_1606_; lean_object* v_snd_1610_; uint8_t v___x_1611_; 
v_snd_1610_ = lean_ctor_get(v___y_1603_, 1);
v___x_1611_ = lean_unbox(v_snd_1610_);
if (v___x_1611_ == 0)
{
lean_object* v_fst_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1687_; 
lean_inc(v_snd_1610_);
v_fst_1612_ = lean_ctor_get(v___y_1603_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v___y_1603_);
if (v_isSharedCheck_1687_ == 0)
{
lean_object* v_unused_1688_; 
v_unused_1688_ = lean_ctor_get(v___y_1603_, 1);
lean_dec(v_unused_1688_);
v___x_1614_ = v___y_1603_;
v_isShared_1615_ = v_isSharedCheck_1687_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_fst_1612_);
lean_dec(v___y_1603_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1687_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___y_1616_; uint8_t v___y_1617_; 
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1600_, v_x_1279_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1616_ = _res.v0;
v___y_1617_ = _res.v1;
}
if (v___y_1617_ == 0)
{
lean_object* v___y_1619_; lean_object* v___y_1625_; uint8_t v___x_1629_; 
v___x_1629_ = lean_unbox(v___y_1616_);
lean_dec(v___y_1616_);
switch(v___x_1629_)
{
case 0:
{
size_t v___x_1630_; size_t v___x_1631_; uint8_t v___x_1632_; 
lean_del_object(v___x_1614_);
lean_dec(v_snd_1610_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1630_ = lean_ptr_addr(v_k_1598_);
v___x_1631_ = lean_ptr_addr(v_fst_1612_);
v___x_1632_ = lean_usize_dec_eq(v___x_1630_, v___x_1631_);
if (v___x_1632_ == 0)
{
lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
lean_inc_ref(v_ty_1597_);
lean_inc(v_y_1596_);
lean_inc(v_offset_1595_);
lean_inc(v_i_1594_);
lean_inc(v_fvarId_1593_);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; lean_object* v_unused_1641_; lean_object* v_unused_1642_; lean_object* v_unused_1643_; lean_object* v_unused_1644_; lean_object* v_unused_1645_; 
v_unused_1640_ = lean_ctor_get(v_c_1281_, 5);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_c_1281_, 4);
lean_dec(v_unused_1641_);
v_unused_1642_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1642_);
v_unused_1643_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1643_);
v_unused_1644_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1644_);
v_unused_1645_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1645_);
v___x_1634_ = v_c_1281_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_dec(v_c_1281_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 5, v_fst_1612_);
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_fvarId_1593_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_i_1594_);
lean_ctor_set(v_reuseFailAlloc_1638_, 2, v_offset_1595_);
lean_ctor_set(v_reuseFailAlloc_1638_, 3, v_y_1596_);
lean_ctor_set(v_reuseFailAlloc_1638_, 4, v_ty_1597_);
lean_ctor_set(v_reuseFailAlloc_1638_, 5, v_fst_1612_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
v___y_1625_ = v___x_1637_;
goto v___jp_1624_;
}
}
}
else
{
lean_dec(v_fst_1612_);
v___y_1625_ = v_c_1281_;
goto v___jp_1624_;
}
}
case 1:
{
lean_object* v___y_1646_; uint8_t v___y_1647_; 
lean_del_object(v___x_1614_);
lean_dec(v_snd_1610_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1279_, v_info_1280_, v_fst_1612_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1646_ = _res.v0;
v___y_1647_ = _res.v1;
}
lean_dec_ref(v_info_1280_);
if (v___y_1647_ == 0)
{
lean_object* v___y_1649_; size_t v___x_1653_; size_t v___x_1654_; uint8_t v___x_1655_; 
v___x_1653_ = lean_ptr_addr(v_k_1598_);
v___x_1654_ = lean_ptr_addr(v___y_1646_);
v___x_1655_ = lean_usize_dec_eq(v___x_1653_, v___x_1654_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1662_; 
lean_inc_ref(v_ty_1597_);
lean_inc(v_y_1596_);
lean_inc(v_offset_1595_);
lean_inc(v_i_1594_);
lean_inc(v_fvarId_1593_);
v_isSharedCheck_1662_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1662_ == 0)
{
lean_object* v_unused_1663_; lean_object* v_unused_1664_; lean_object* v_unused_1665_; lean_object* v_unused_1666_; lean_object* v_unused_1667_; lean_object* v_unused_1668_; 
v_unused_1663_ = lean_ctor_get(v_c_1281_, 5);
lean_dec(v_unused_1663_);
v_unused_1664_ = lean_ctor_get(v_c_1281_, 4);
lean_dec(v_unused_1664_);
v_unused_1665_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1665_);
v_unused_1666_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1666_);
v_unused_1667_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1667_);
v_unused_1668_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1668_);
v___x_1657_ = v_c_1281_;
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
else
{
lean_dec(v_c_1281_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
lean_object* v___x_1660_; 
if (v_isShared_1658_ == 0)
{
lean_ctor_set(v___x_1657_, 5, v___y_1646_);
v___x_1660_ = v___x_1657_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v_fvarId_1593_);
lean_ctor_set(v_reuseFailAlloc_1661_, 1, v_i_1594_);
lean_ctor_set(v_reuseFailAlloc_1661_, 2, v_offset_1595_);
lean_ctor_set(v_reuseFailAlloc_1661_, 3, v_y_1596_);
lean_ctor_set(v_reuseFailAlloc_1661_, 4, v_ty_1597_);
lean_ctor_set(v_reuseFailAlloc_1661_, 5, v___y_1646_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
v___y_1649_ = v___x_1660_;
goto v___jp_1648_;
}
}
}
else
{
lean_dec(v___y_1646_);
v___y_1649_ = v_c_1281_;
goto v___jp_1648_;
}
v___jp_1648_:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; uint8_t v_tag_1652_; 
v___x_1650_ = lean_box(v___x_1602_);
v___x_1651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1651_, 0, v___y_1649_);
lean_ctor_set(v___x_1651_, 1, v___x_1650_);
v_tag_1652_ = 0;
struct lean_results_1 _res = {v___x_1651_, v_tag_1652_};
return _res;
}
}
else
{
uint8_t v_tag_1669_; 
lean_dec_ref_known(v_c_1281_, 6);
v_tag_1669_ = 1;
struct lean_results_1 _res = {v___y_1646_, v_tag_1669_};
return _res;
}
}
case 2:
{
size_t v___x_1670_; size_t v___x_1671_; uint8_t v___x_1672_; 
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1670_ = lean_ptr_addr(v_k_1598_);
v___x_1671_ = lean_ptr_addr(v_fst_1612_);
v___x_1672_ = lean_usize_dec_eq(v___x_1670_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1679_; 
lean_inc_ref(v_ty_1597_);
lean_inc(v_y_1596_);
lean_inc(v_offset_1595_);
lean_inc(v_i_1594_);
lean_inc(v_fvarId_1593_);
v_isSharedCheck_1679_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1679_ == 0)
{
lean_object* v_unused_1680_; lean_object* v_unused_1681_; lean_object* v_unused_1682_; lean_object* v_unused_1683_; lean_object* v_unused_1684_; lean_object* v_unused_1685_; 
v_unused_1680_ = lean_ctor_get(v_c_1281_, 5);
lean_dec(v_unused_1680_);
v_unused_1681_ = lean_ctor_get(v_c_1281_, 4);
lean_dec(v_unused_1681_);
v_unused_1682_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1682_);
v_unused_1683_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1683_);
v_unused_1684_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1684_);
v_unused_1685_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1685_);
v___x_1674_ = v_c_1281_;
v_isShared_1675_ = v_isSharedCheck_1679_;
goto v_resetjp_1673_;
}
else
{
lean_dec(v_c_1281_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1679_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
lean_object* v___x_1677_; 
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 5, v_fst_1612_);
v___x_1677_ = v___x_1674_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v_fvarId_1593_);
lean_ctor_set(v_reuseFailAlloc_1678_, 1, v_i_1594_);
lean_ctor_set(v_reuseFailAlloc_1678_, 2, v_offset_1595_);
lean_ctor_set(v_reuseFailAlloc_1678_, 3, v_y_1596_);
lean_ctor_set(v_reuseFailAlloc_1678_, 4, v_ty_1597_);
lean_ctor_set(v_reuseFailAlloc_1678_, 5, v_fst_1612_);
v___x_1677_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
v___y_1619_ = v___x_1677_;
goto v___jp_1618_;
}
}
}
else
{
lean_dec(v_fst_1612_);
v___y_1619_ = v_c_1281_;
goto v___jp_1618_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1618_:
{
lean_object* v___x_1621_; 
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 0, v___y_1619_);
v___x_1621_ = v___x_1614_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___y_1619_);
lean_ctor_set(v_reuseFailAlloc_1623_, 1, v_snd_1610_);
v___x_1621_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
uint8_t v_tag_1622_; 
v_tag_1622_ = 0;
struct lean_results_1 _res = {v___x_1621_, v_tag_1622_};
return _res;
}
}
v___jp_1624_:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; uint8_t v_tag_1628_; 
v___x_1626_ = lean_box(v___x_1602_);
v___x_1627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1627_, 0, v___y_1625_);
lean_ctor_set(v___x_1627_, 1, v___x_1626_);
v_tag_1628_ = 0;
struct lean_results_1 _res = {v___x_1627_, v_tag_1628_};
return _res;
}
}
else
{
uint8_t v_tag_1686_; 
lean_del_object(v___x_1614_);
lean_dec(v_fst_1612_);
lean_dec(v_snd_1610_);
lean_dec_ref_known(v_c_1281_, 6);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_tag_1686_ = 1;
struct lean_results_1 _res = {v___y_1616_, v_tag_1686_};
return _res;
}
}
}
else
{
lean_object* v_fst_1689_; size_t v___x_1690_; size_t v___x_1691_; uint8_t v___x_1692_; 
lean_dec_ref(v_instr_1600_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_fst_1689_ = lean_ctor_get(v___y_1603_, 0);
lean_inc(v_fst_1689_);
lean_dec(v___y_1603_);
v___x_1690_ = lean_ptr_addr(v_k_1598_);
v___x_1691_ = lean_ptr_addr(v_fst_1689_);
v___x_1692_ = lean_usize_dec_eq(v___x_1690_, v___x_1691_);
if (v___x_1692_ == 0)
{
lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1699_; 
lean_inc_ref(v_ty_1597_);
lean_inc(v_y_1596_);
lean_inc(v_offset_1595_);
lean_inc(v_i_1594_);
lean_inc(v_fvarId_1593_);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1699_ == 0)
{
lean_object* v_unused_1700_; lean_object* v_unused_1701_; lean_object* v_unused_1702_; lean_object* v_unused_1703_; lean_object* v_unused_1704_; lean_object* v_unused_1705_; 
v_unused_1700_ = lean_ctor_get(v_c_1281_, 5);
lean_dec(v_unused_1700_);
v_unused_1701_ = lean_ctor_get(v_c_1281_, 4);
lean_dec(v_unused_1701_);
v_unused_1702_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1702_);
v_unused_1703_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1703_);
v_unused_1704_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1704_);
v_unused_1705_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1705_);
v___x_1694_ = v_c_1281_;
v_isShared_1695_ = v_isSharedCheck_1699_;
goto v_resetjp_1693_;
}
else
{
lean_dec(v_c_1281_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1699_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v___x_1697_; 
if (v_isShared_1695_ == 0)
{
lean_ctor_set(v___x_1694_, 5, v_fst_1689_);
v___x_1697_ = v___x_1694_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_fvarId_1593_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v_i_1594_);
lean_ctor_set(v_reuseFailAlloc_1698_, 2, v_offset_1595_);
lean_ctor_set(v_reuseFailAlloc_1698_, 3, v_y_1596_);
lean_ctor_set(v_reuseFailAlloc_1698_, 4, v_ty_1597_);
lean_ctor_set(v_reuseFailAlloc_1698_, 5, v_fst_1689_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
v___y_1606_ = v___x_1697_;
goto v___jp_1605_;
}
}
}
else
{
lean_dec(v_fst_1689_);
v___y_1606_ = v_c_1281_;
goto v___jp_1605_;
}
}
v___jp_1605_:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; uint8_t v_tag_1609_; 
v___x_1607_ = lean_box(v___x_1602_);
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___y_1606_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
v_tag_1609_ = 0;
struct lean_results_1 _res = {v___x_1608_, v_tag_1609_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1600_);
lean_dec_ref_known(v_c_1281_, 6);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
struct lean_results_1 _res = {v___y_1603_, v___y_1604_};
return _res;
}
}
else
{
lean_object* v___x_1706_; lean_object* v___x_1707_; uint8_t v_tag_1708_; 
lean_dec_ref(v_instr_1600_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1706_ = lean_box(v___x_1602_);
v___x_1707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1707_, 0, v_c_1281_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
v_tag_1708_ = 0;
struct lean_results_1 _res = {v___x_1707_, v_tag_1708_};
return _res;
}
}
case 14:
{
lean_object* v_results_1709_; lean_object* v_fn_1710_; lean_object* v_args_1711_; lean_object* v_k_1712_; uint8_t v___x_1713_; lean_object* v_instr_1714_; uint8_t v___x_1715_; uint8_t v___x_1716_; 
v_results_1709_ = lean_ctor_get(v_c_1281_, 0);
v_fn_1710_ = lean_ctor_get(v_c_1281_, 1);
v_args_1711_ = lean_ctor_get(v_c_1281_, 2);
v_k_1712_ = lean_ctor_get(v_c_1281_, 3);
v___x_1713_ = 1;
v_instr_1714_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1713_, v_c_1281_);
lean_inc(v_x_1279_);
v___x_1715_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1714_, v_x_1279_);
v___x_1716_ = 1;
if (v___x_1715_ == 0)
{
lean_object* v___y_1717_; uint8_t v___y_1718_; 
lean_inc_ref(v_k_1712_);
lean_inc_ref(v_info_1280_);
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1279_, v_info_1280_, v_k_1712_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
if (v___y_1718_ == 0)
{
lean_object* v___y_1720_; lean_object* v_snd_1724_; uint8_t v___x_1725_; 
v_snd_1724_ = lean_ctor_get(v___y_1717_, 1);
v___x_1725_ = lean_unbox(v_snd_1724_);
if (v___x_1725_ == 0)
{
lean_object* v_fst_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1795_; 
lean_inc(v_snd_1724_);
v_fst_1726_ = lean_ctor_get(v___y_1717_, 0);
v_isSharedCheck_1795_ = !lean_is_exclusive(v___y_1717_);
if (v_isSharedCheck_1795_ == 0)
{
lean_object* v_unused_1796_; 
v_unused_1796_ = lean_ctor_get(v___y_1717_, 1);
lean_dec(v_unused_1796_);
v___x_1728_ = v___y_1717_;
v_isShared_1729_ = v_isSharedCheck_1795_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_fst_1726_);
lean_dec(v___y_1717_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1795_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v___y_1730_; uint8_t v___y_1731_; 
lean_inc(v_x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1714_, v_x_1279_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v___y_1733_; lean_object* v___y_1739_; uint8_t v___x_1743_; 
v___x_1743_ = lean_unbox(v___y_1730_);
lean_dec(v___y_1730_);
switch(v___x_1743_)
{
case 0:
{
size_t v___x_1744_; size_t v___x_1745_; uint8_t v___x_1746_; 
lean_del_object(v___x_1728_);
lean_dec(v_snd_1724_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1744_ = lean_ptr_addr(v_k_1712_);
v___x_1745_ = lean_ptr_addr(v_fst_1726_);
v___x_1746_ = lean_usize_dec_eq(v___x_1744_, v___x_1745_);
if (v___x_1746_ == 0)
{
lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1753_; 
lean_inc_ref(v_args_1711_);
lean_inc(v_fn_1710_);
lean_inc_ref(v_results_1709_);
v_isSharedCheck_1753_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1753_ == 0)
{
lean_object* v_unused_1754_; lean_object* v_unused_1755_; lean_object* v_unused_1756_; lean_object* v_unused_1757_; 
v_unused_1754_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1754_);
v_unused_1755_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1755_);
v_unused_1756_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1756_);
v_unused_1757_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1757_);
v___x_1748_ = v_c_1281_;
v_isShared_1749_ = v_isSharedCheck_1753_;
goto v_resetjp_1747_;
}
else
{
lean_dec(v_c_1281_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1753_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v___x_1751_; 
if (v_isShared_1749_ == 0)
{
lean_ctor_set(v___x_1748_, 3, v_fst_1726_);
v___x_1751_ = v___x_1748_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v_results_1709_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v_fn_1710_);
lean_ctor_set(v_reuseFailAlloc_1752_, 2, v_args_1711_);
lean_ctor_set(v_reuseFailAlloc_1752_, 3, v_fst_1726_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
v___y_1739_ = v___x_1751_;
goto v___jp_1738_;
}
}
}
else
{
lean_dec(v_fst_1726_);
v___y_1739_ = v_c_1281_;
goto v___jp_1738_;
}
}
case 1:
{
lean_object* v___y_1758_; uint8_t v___y_1759_; 
lean_del_object(v___x_1728_);
lean_dec(v_snd_1724_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1279_, v_info_1280_, v_fst_1726_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1758_ = _res.v0;
v___y_1759_ = _res.v1;
}
lean_dec_ref(v_info_1280_);
if (v___y_1759_ == 0)
{
lean_object* v___y_1761_; size_t v___x_1765_; size_t v___x_1766_; uint8_t v___x_1767_; 
v___x_1765_ = lean_ptr_addr(v_k_1712_);
v___x_1766_ = lean_ptr_addr(v___y_1758_);
v___x_1767_ = lean_usize_dec_eq(v___x_1765_, v___x_1766_);
if (v___x_1767_ == 0)
{
lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1774_; 
lean_inc_ref(v_args_1711_);
lean_inc(v_fn_1710_);
lean_inc_ref(v_results_1709_);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1774_ == 0)
{
lean_object* v_unused_1775_; lean_object* v_unused_1776_; lean_object* v_unused_1777_; lean_object* v_unused_1778_; 
v_unused_1775_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1775_);
v_unused_1776_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1776_);
v_unused_1777_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1777_);
v_unused_1778_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1778_);
v___x_1769_ = v_c_1281_;
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
else
{
lean_dec(v_c_1281_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1772_; 
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 3, v___y_1758_);
v___x_1772_ = v___x_1769_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_results_1709_);
lean_ctor_set(v_reuseFailAlloc_1773_, 1, v_fn_1710_);
lean_ctor_set(v_reuseFailAlloc_1773_, 2, v_args_1711_);
lean_ctor_set(v_reuseFailAlloc_1773_, 3, v___y_1758_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
v___y_1761_ = v___x_1772_;
goto v___jp_1760_;
}
}
}
else
{
lean_dec(v___y_1758_);
v___y_1761_ = v_c_1281_;
goto v___jp_1760_;
}
v___jp_1760_:
{
lean_object* v___x_1762_; lean_object* v___x_1763_; uint8_t v_tag_1764_; 
v___x_1762_ = lean_box(v___x_1716_);
v___x_1763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1763_, 0, v___y_1761_);
lean_ctor_set(v___x_1763_, 1, v___x_1762_);
v_tag_1764_ = 0;
struct lean_results_1 _res = {v___x_1763_, v_tag_1764_};
return _res;
}
}
else
{
uint8_t v_tag_1779_; 
lean_dec_ref_known(v_c_1281_, 4);
v_tag_1779_ = 1;
struct lean_results_1 _res = {v___y_1758_, v_tag_1779_};
return _res;
}
}
case 2:
{
size_t v___x_1780_; size_t v___x_1781_; uint8_t v___x_1782_; 
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1780_ = lean_ptr_addr(v_k_1712_);
v___x_1781_ = lean_ptr_addr(v_fst_1726_);
v___x_1782_ = lean_usize_dec_eq(v___x_1780_, v___x_1781_);
if (v___x_1782_ == 0)
{
lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1789_; 
lean_inc_ref(v_args_1711_);
lean_inc(v_fn_1710_);
lean_inc_ref(v_results_1709_);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1789_ == 0)
{
lean_object* v_unused_1790_; lean_object* v_unused_1791_; lean_object* v_unused_1792_; lean_object* v_unused_1793_; 
v_unused_1790_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1790_);
v_unused_1791_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1791_);
v_unused_1792_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1792_);
v_unused_1793_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1793_);
v___x_1784_ = v_c_1281_;
v_isShared_1785_ = v_isSharedCheck_1789_;
goto v_resetjp_1783_;
}
else
{
lean_dec(v_c_1281_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1789_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v___x_1787_; 
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 3, v_fst_1726_);
v___x_1787_ = v___x_1784_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v_results_1709_);
lean_ctor_set(v_reuseFailAlloc_1788_, 1, v_fn_1710_);
lean_ctor_set(v_reuseFailAlloc_1788_, 2, v_args_1711_);
lean_ctor_set(v_reuseFailAlloc_1788_, 3, v_fst_1726_);
v___x_1787_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
v___y_1733_ = v___x_1787_;
goto v___jp_1732_;
}
}
}
else
{
lean_dec(v_fst_1726_);
v___y_1733_ = v_c_1281_;
goto v___jp_1732_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1732_:
{
lean_object* v___x_1735_; 
if (v_isShared_1729_ == 0)
{
lean_ctor_set(v___x_1728_, 0, v___y_1733_);
v___x_1735_ = v___x_1728_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v___y_1733_);
lean_ctor_set(v_reuseFailAlloc_1737_, 1, v_snd_1724_);
v___x_1735_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
uint8_t v_tag_1736_; 
v_tag_1736_ = 0;
struct lean_results_1 _res = {v___x_1735_, v_tag_1736_};
return _res;
}
}
v___jp_1738_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v_tag_1742_; 
v___x_1740_ = lean_box(v___x_1716_);
v___x_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1741_, 0, v___y_1739_);
lean_ctor_set(v___x_1741_, 1, v___x_1740_);
v_tag_1742_ = 0;
struct lean_results_1 _res = {v___x_1741_, v_tag_1742_};
return _res;
}
}
else
{
uint8_t v_tag_1794_; 
lean_del_object(v___x_1728_);
lean_dec(v_fst_1726_);
lean_dec(v_snd_1724_);
lean_dec_ref_known(v_c_1281_, 4);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_tag_1794_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1794_};
return _res;
}
}
}
else
{
lean_object* v_fst_1797_; size_t v___x_1798_; size_t v___x_1799_; uint8_t v___x_1800_; 
lean_dec_ref(v_instr_1714_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v_fst_1797_ = lean_ctor_get(v___y_1717_, 0);
lean_inc(v_fst_1797_);
lean_dec(v___y_1717_);
v___x_1798_ = lean_ptr_addr(v_k_1712_);
v___x_1799_ = lean_ptr_addr(v_fst_1797_);
v___x_1800_ = lean_usize_dec_eq(v___x_1798_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1807_; 
lean_inc_ref(v_args_1711_);
lean_inc(v_fn_1710_);
lean_inc_ref(v_results_1709_);
v_isSharedCheck_1807_ = !lean_is_exclusive(v_c_1281_);
if (v_isSharedCheck_1807_ == 0)
{
lean_object* v_unused_1808_; lean_object* v_unused_1809_; lean_object* v_unused_1810_; lean_object* v_unused_1811_; 
v_unused_1808_ = lean_ctor_get(v_c_1281_, 3);
lean_dec(v_unused_1808_);
v_unused_1809_ = lean_ctor_get(v_c_1281_, 2);
lean_dec(v_unused_1809_);
v_unused_1810_ = lean_ctor_get(v_c_1281_, 1);
lean_dec(v_unused_1810_);
v_unused_1811_ = lean_ctor_get(v_c_1281_, 0);
lean_dec(v_unused_1811_);
v___x_1802_ = v_c_1281_;
v_isShared_1803_ = v_isSharedCheck_1807_;
goto v_resetjp_1801_;
}
else
{
lean_dec(v_c_1281_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1807_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1805_; 
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 3, v_fst_1797_);
v___x_1805_ = v___x_1802_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v_results_1709_);
lean_ctor_set(v_reuseFailAlloc_1806_, 1, v_fn_1710_);
lean_ctor_set(v_reuseFailAlloc_1806_, 2, v_args_1711_);
lean_ctor_set(v_reuseFailAlloc_1806_, 3, v_fst_1797_);
v___x_1805_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
v___y_1720_ = v___x_1805_;
goto v___jp_1719_;
}
}
}
else
{
lean_dec(v_fst_1797_);
v___y_1720_ = v_c_1281_;
goto v___jp_1719_;
}
}
v___jp_1719_:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; uint8_t v_tag_1723_; 
v___x_1721_ = lean_box(v___x_1716_);
v___x_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___y_1720_);
lean_ctor_set(v___x_1722_, 1, v___x_1721_);
v_tag_1723_ = 0;
struct lean_results_1 _res = {v___x_1722_, v_tag_1723_};
return _res;
}
}
else
{
lean_dec_ref(v_instr_1714_);
lean_dec_ref_known(v_c_1281_, 4);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
struct lean_results_1 _res = {v___y_1717_, v___y_1718_};
return _res;
}
}
else
{
lean_object* v___x_1812_; lean_object* v___x_1813_; uint8_t v_tag_1814_; 
lean_dec_ref(v_instr_1714_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1812_ = lean_box(v___x_1716_);
v___x_1813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1813_, 0, v_c_1281_);
lean_ctor_set(v___x_1813_, 1, v___x_1812_);
v_tag_1814_ = 0;
struct lean_results_1 _res = {v___x_1813_, v_tag_1814_};
return _res;
}
}
case 15:
{
lean_object* v___y_1815_; uint8_t v___y_1816_; 
lean_dec_ref(v_info_1280_);
lean_inc_ref(v_c_1281_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1281_, v_x_1279_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
v___y_1815_ = _res.v0;
v___y_1816_ = _res.v1;
}
if (v___y_1816_ == 0)
{
lean_object* v___x_1817_; uint8_t v_tag_1818_; 
v___x_1817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1817_, 0, v_c_1281_);
lean_ctor_set(v___x_1817_, 1, v___y_1815_);
v_tag_1818_ = 0;
struct lean_results_1 _res = {v___x_1817_, v_tag_1818_};
return _res;
}
else
{
uint8_t v_tag_1819_; 
lean_dec_ref_known(v_c_1281_, 1);
v_tag_1819_ = 1;
struct lean_results_1 _res = {v___y_1815_, v_tag_1819_};
return _res;
}
}
default: 
{
lean_object* v___x_1820_; 
lean_dec_ref(v_c_1281_);
lean_dec_ref(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1820_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v___x_1820_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(lean_object* v_x_1823_, lean_object* v_info_1824_, lean_object* v_c_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v___y_1832_; uint8_t v___y_1833_; 
lean_inc_ref(v_info_1824_);
lean_inc(v_x_1823_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1823_, v_info_1824_, v_c_1825_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_);
v___y_1832_ = _res.v0;
v___y_1833_ = _res.v1;
}
if (v___y_1833_ == 0)
{
lean_object* v_snd_1834_; uint8_t v___x_1835_; 
v_snd_1834_ = lean_ctor_get(v___y_1832_, 1);
v___x_1835_ = lean_unbox(v_snd_1834_);
if (v___x_1835_ == 0)
{
lean_object* v_fst_1836_; lean_object* v___y_1837_; uint8_t v___y_1838_; 
v_fst_1836_ = lean_ctor_get(v___y_1832_, 0);
lean_inc(v_fst_1836_);
lean_dec(v___y_1832_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1823_, v_info_1824_, v_fst_1836_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
lean_dec_ref(v_info_1824_);
struct lean_results_1 _res = {v___y_1837_, v___y_1838_};
return _res;
}
else
{
lean_object* v_fst_1839_; uint8_t v_tag_1840_; 
lean_dec_ref(v_info_1824_);
lean_dec(v_x_1823_);
v_fst_1839_ = lean_ctor_get(v___y_1832_, 0);
lean_inc(v_fst_1839_);
lean_dec(v___y_1832_);
v_tag_1840_ = 0;
struct lean_results_1 _res = {v_fst_1839_, v_tag_1840_};
return _res;
}
}
else
{
uint8_t v_tag_1841_; 
lean_dec_ref(v_info_1824_);
lean_dec(v_x_1823_);
v_tag_1841_ = 1;
struct lean_results_1 _res = {v___y_1832_, v_tag_1841_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1___boxed(lean_object* v_x_1842_, lean_object* v_info_1843_, lean_object* v_i_1844_, lean_object* v_as_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v_res_1852_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(v_x_1842_, v_info_1843_, v_i_1844_, v_as_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
v_res_1852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1852_, 0, _res.v0);
}
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec_ref(v___y_1846_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___boxed(lean_object* v_x_1853_, lean_object* v_info_1854_, lean_object* v_c_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v_res_1862_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1853_, v_info_1854_, v_c_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_);
v_res_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1862_, 0, _res.v0);
}
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
lean_dec_ref(v_a_1857_);
lean_dec_ref(v_a_1856_);
return v_res_1862_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(uint8_t v_pu_1863_, lean_object* v_alt_1864_, lean_object* v_f_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_alt_1864_, v_f_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___boxed(lean_object* v_pu_1874_, lean_object* v_alt_1875_, lean_object* v_f_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_){
_start:
{
uint8_t v_pu_boxed_1883_; lean_object* v_res_1884_; 
v_pu_boxed_1883_ = lean_unbox(v_pu_1874_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(v_pu_boxed_1883_, v_alt_1875_, v_f_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_);
v_res_1884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1884_, 0, _res.v0);
}
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec(v___y_1879_);
lean_dec_ref(v___y_1878_);
lean_dec_ref(v___y_1877_);
return v_res_1884_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___redArg(lean_object* v_xs_1885_, lean_object* v_ys_1886_, lean_object* v_x_1887_){
_start:
{
lean_object* v_zero_1888_; uint8_t v_isZero_1889_; 
v_zero_1888_ = lean_unsigned_to_nat(0u);
v_isZero_1889_ = lean_nat_dec_eq(v_x_1887_, v_zero_1888_);
if (v_isZero_1889_ == 1)
{
lean_dec(v_x_1887_);
return v_isZero_1889_;
}
else
{
lean_object* v_one_1890_; lean_object* v_n_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; uint8_t v___x_1894_; 
v_one_1890_ = lean_unsigned_to_nat(1u);
v_n_1891_ = lean_nat_sub(v_x_1887_, v_one_1890_);
lean_dec(v_x_1887_);
v___x_1892_ = lean_array_fget_borrowed(v_xs_1885_, v_n_1891_);
v___x_1893_ = lean_array_fget_borrowed(v_ys_1886_, v_n_1891_);
v___x_1894_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_1892_, v___x_1893_);
if (v___x_1894_ == 0)
{
lean_dec(v_n_1891_);
return v___x_1894_;
}
else
{
v_x_1887_ = v_n_1891_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___redArg___boxed(lean_object* v_xs_1896_, lean_object* v_ys_1897_, lean_object* v_x_1898_){
_start:
{
uint8_t v_res_1899_; lean_object* v_r_1900_; 
v_res_1899_ = l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___redArg(v_xs_1896_, v_ys_1897_, v_x_1898_);
lean_dec_ref(v_ys_1897_);
lean_dec_ref(v_xs_1896_);
v_r_1900_ = lean_box(v_res_1899_);
return v_r_1900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___redArg(lean_object* v___x_1901_, lean_object* v_x_1902_, lean_object* v_range_1903_, lean_object* v_b_1904_, lean_object* v_i_1905_){
_start:
{
lean_object* v_stop_1906_; lean_object* v_step_1907_; uint8_t v___x_1908_; 
v_stop_1906_ = lean_ctor_get(v_range_1903_, 1);
v_step_1907_ = lean_ctor_get(v_range_1903_, 2);
v___x_1908_ = lean_nat_dec_lt(v_i_1905_, v_stop_1906_);
if (v___x_1908_ == 0)
{
lean_dec(v_i_1905_);
return v_b_1904_;
}
else
{
lean_object* v_snd_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1968_; 
v_snd_1909_ = lean_ctor_get(v_b_1904_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v_b_1904_);
if (v_isSharedCheck_1968_ == 0)
{
lean_object* v_unused_1969_; 
v_unused_1969_ = lean_ctor_get(v_b_1904_, 0);
lean_dec(v_unused_1969_);
v___x_1911_ = v_b_1904_;
v_isShared_1912_ = v_isSharedCheck_1968_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_snd_1909_);
lean_dec(v_b_1904_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1968_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v_fst_1913_; lean_object* v_snd_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1967_; 
v_fst_1913_ = lean_ctor_get(v_snd_1909_, 0);
v_snd_1914_ = lean_ctor_get(v_snd_1909_, 1);
v_isSharedCheck_1967_ = !lean_is_exclusive(v_snd_1909_);
if (v_isSharedCheck_1967_ == 0)
{
v___x_1916_ = v_snd_1909_;
v_isShared_1917_ = v_isSharedCheck_1967_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_snd_1914_);
lean_inc(v_fst_1913_);
lean_dec(v_snd_1909_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1967_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
uint8_t v___y_1919_; lean_object* v___x_1928_; uint8_t v___x_1929_; 
v___x_1928_ = lean_unsigned_to_nat(0u);
v___x_1929_ = lean_nat_dec_eq(v___x_1901_, v___x_1928_);
if (lean_obj_tag(v_fst_1913_) == 0)
{
lean_object* v_decl_1930_; lean_object* v_value_1931_; 
v_decl_1930_ = lean_ctor_get(v_fst_1913_, 0);
v_value_1931_ = lean_ctor_get(v_decl_1930_, 3);
lean_inc(v_value_1931_);
if (lean_obj_tag(v_value_1931_) == 6)
{
lean_object* v_k_1932_; lean_object* v_fvarId_1933_; lean_object* v_i_1934_; lean_object* v_var_1935_; lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1958_; 
v_k_1932_ = lean_ctor_get(v_fst_1913_, 1);
v_fvarId_1933_ = lean_ctor_get(v_decl_1930_, 0);
v_i_1934_ = lean_ctor_get(v_value_1931_, 0);
v_var_1935_ = lean_ctor_get(v_value_1931_, 1);
v_isSharedCheck_1958_ = !lean_is_exclusive(v_value_1931_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1937_ = v_value_1931_;
v_isShared_1938_ = v_isSharedCheck_1958_;
goto v_resetjp_1936_;
}
else
{
lean_inc(v_var_1935_);
lean_inc(v_i_1934_);
lean_dec(v_value_1931_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1958_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
uint8_t v___x_1939_; 
v___x_1939_ = lean_nat_dec_eq(v_i_1905_, v_i_1934_);
lean_dec(v_i_1934_);
if (v___x_1939_ == 0)
{
lean_del_object(v___x_1937_);
lean_dec(v_var_1935_);
lean_dec(v_i_1905_);
v___y_1919_ = v___x_1929_;
goto v___jp_1918_;
}
else
{
uint8_t v___x_1940_; 
v___x_1940_ = l_Lean_instBEqFVarId_beq(v_var_1935_, v_x_1902_);
lean_dec(v_var_1935_);
if (v___x_1940_ == 0)
{
lean_del_object(v___x_1937_);
lean_dec(v_i_1905_);
v___y_1919_ = v___x_1940_;
goto v___jp_1918_;
}
else
{
lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1955_; 
lean_inc(v_fvarId_1933_);
lean_inc_ref(v_k_1932_);
lean_del_object(v___x_1916_);
lean_del_object(v___x_1911_);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_fst_1913_);
if (v_isSharedCheck_1955_ == 0)
{
lean_object* v_unused_1956_; lean_object* v_unused_1957_; 
v_unused_1956_ = lean_ctor_get(v_fst_1913_, 1);
lean_dec(v_unused_1956_);
v_unused_1957_ = lean_ctor_get(v_fst_1913_, 0);
lean_dec(v_unused_1957_);
v___x_1942_ = v_fst_1913_;
v_isShared_1943_ = v_isSharedCheck_1955_;
goto v_resetjp_1941_;
}
else
{
lean_dec(v_fst_1913_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1955_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1948_; 
v___x_1944_ = lean_box(0);
v___x_1945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1945_, 0, v_fvarId_1933_);
v___x_1946_ = lean_array_push(v_snd_1914_, v___x_1945_);
if (v_isShared_1938_ == 0)
{
lean_ctor_set_tag(v___x_1937_, 0);
lean_ctor_set(v___x_1937_, 1, v___x_1946_);
lean_ctor_set(v___x_1937_, 0, v_k_1932_);
v___x_1948_ = v___x_1937_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_k_1932_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v___x_1946_);
v___x_1948_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
lean_object* v___x_1950_; 
if (v_isShared_1943_ == 0)
{
lean_ctor_set(v___x_1942_, 1, v___x_1948_);
lean_ctor_set(v___x_1942_, 0, v___x_1944_);
v___x_1950_ = v___x_1942_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v___x_1944_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v___x_1948_);
v___x_1950_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
lean_object* v___x_1951_; 
v___x_1951_ = lean_nat_add(v_i_1905_, v_step_1907_);
lean_dec(v_i_1905_);
v_b_1904_ = v___x_1950_;
v_i_1905_ = v___x_1951_;
goto _start;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; 
lean_dec(v_value_1931_);
lean_del_object(v___x_1916_);
lean_del_object(v___x_1911_);
lean_dec(v_i_1905_);
v___x_1959_ = lean_box(v___x_1929_);
v___x_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
v___x_1961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1961_, 0, v_fst_1913_);
lean_ctor_set(v___x_1961_, 1, v_snd_1914_);
v___x_1962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1960_);
lean_ctor_set(v___x_1962_, 1, v___x_1961_);
return v___x_1962_;
}
}
else
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; 
lean_del_object(v___x_1916_);
lean_del_object(v___x_1911_);
lean_dec(v_i_1905_);
v___x_1963_ = lean_box(v___x_1929_);
v___x_1964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1963_);
v___x_1965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1965_, 0, v_fst_1913_);
lean_ctor_set(v___x_1965_, 1, v_snd_1914_);
v___x_1966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1964_);
lean_ctor_set(v___x_1966_, 1, v___x_1965_);
return v___x_1966_;
}
v___jp_1918_:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1920_ = lean_box(v___y_1919_);
v___x_1921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
if (v_isShared_1917_ == 0)
{
v___x_1923_ = v___x_1916_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v_fst_1913_);
lean_ctor_set(v_reuseFailAlloc_1927_, 1, v_snd_1914_);
v___x_1923_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
lean_object* v___x_1925_; 
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 1, v___x_1923_);
lean_ctor_set(v___x_1911_, 0, v___x_1921_);
v___x_1925_ = v___x_1911_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v___x_1921_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v___x_1923_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___redArg___boxed(lean_object* v___x_1970_, lean_object* v_x_1971_, lean_object* v_range_1972_, lean_object* v_b_1973_, lean_object* v_i_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___redArg(v___x_1970_, v_x_1971_, v_range_1972_, v_b_1973_, v_i_1974_);
lean_dec_ref(v_range_1972_);
lean_dec(v_x_1971_);
lean_dec(v___x_1970_);
return v_res_1975_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr(lean_object* v_x_1978_, lean_object* v_info_1979_, lean_object* v_code_1980_){
_start:
{
lean_object* v_size_1981_; lean_object* v_usize_1982_; lean_object* v_ssize_1983_; lean_object* v___x_1984_; uint8_t v___x_1985_; 
v_size_1981_ = lean_ctor_get(v_info_1979_, 2);
v_usize_1982_ = lean_ctor_get(v_info_1979_, 3);
v_ssize_1983_ = lean_ctor_get(v_info_1979_, 4);
v___x_1984_ = lean_unsigned_to_nat(0u);
v___x_1985_ = lean_nat_dec_eq(v_size_1981_, v___x_1984_);
if (v___x_1985_ == 0)
{
uint8_t v___x_1986_; 
v___x_1986_ = lean_nat_dec_eq(v_usize_1982_, v___x_1984_);
if (v___x_1986_ == 0)
{
lean_dec_ref(v_code_1980_);
return v___x_1985_;
}
else
{
uint8_t v___x_1987_; 
v___x_1987_ = lean_nat_dec_eq(v_ssize_1983_, v___x_1984_);
if (v___x_1987_ == 0)
{
lean_dec_ref(v_code_1980_);
return v___x_1985_;
}
else
{
lean_object* v_fields_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v_fst_1995_; 
v_fields_1988_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr___closed__0));
v___x_1989_ = lean_unsigned_to_nat(1u);
lean_inc(v_size_1981_);
v___x_1990_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1990_, 0, v___x_1984_);
lean_ctor_set(v___x_1990_, 1, v_size_1981_);
lean_ctor_set(v___x_1990_, 2, v___x_1989_);
v___x_1991_ = lean_box(0);
v___x_1992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1992_, 0, v_code_1980_);
lean_ctor_set(v___x_1992_, 1, v_fields_1988_);
v___x_1993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1991_);
lean_ctor_set(v___x_1993_, 1, v___x_1992_);
v___x_1994_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___redArg(v_size_1981_, v_x_1978_, v___x_1990_, v___x_1993_, v___x_1984_);
lean_dec_ref_known(v___x_1990_, 3);
v_fst_1995_ = lean_ctor_get(v___x_1994_, 0);
if (!lean_is_scalar(v_fst_1995_))
{
lean_object* v_val_2011_; uint8_t v___x_2012_; 
lean_inc_ref(v_fst_1995_);
lean_dec_ref(v___x_1994_);
v_val_2011_ = lean_ctor_get(v_fst_1995_, 0);
lean_inc(v_val_2011_);
lean_dec_ref_known(v_fst_1995_, 1);
v___x_2012_ = lean_unbox(v_val_2011_);
lean_dec(v_val_2011_);
return v___x_2012_;
}
else
{
lean_object* v_snd_1996_; lean_object* v_fst_1997_; 
v_snd_1996_ = lean_ctor_get(v___x_1994_, 1);
lean_inc(v_snd_1996_);
lean_dec_ref(v___x_1994_);
v_fst_1997_ = lean_ctor_get(v_snd_1996_, 0);
lean_inc(v_fst_1997_);
if (lean_obj_tag(v_fst_1997_) == 0)
{
lean_object* v_decl_1998_; lean_object* v_value_1999_; 
v_decl_1998_ = lean_ctor_get(v_fst_1997_, 0);
lean_inc_ref(v_decl_1998_);
v_value_1999_ = lean_ctor_get(v_decl_1998_, 3);
lean_inc(v_value_1999_);
if (lean_obj_tag(v_value_1999_) == 5)
{
lean_object* v_snd_2000_; lean_object* v_k_2001_; lean_object* v_fvarId_2002_; lean_object* v_i_2003_; lean_object* v_args_2004_; uint8_t v___x_2005_; 
v_snd_2000_ = lean_ctor_get(v_snd_1996_, 1);
lean_inc(v_snd_2000_);
lean_dec(v_snd_1996_);
v_k_2001_ = lean_ctor_get(v_fst_1997_, 1);
lean_inc_ref(v_k_2001_);
lean_dec_ref_known(v_fst_1997_, 2);
v_fvarId_2002_ = lean_ctor_get(v_decl_1998_, 0);
lean_inc(v_fvarId_2002_);
lean_dec_ref(v_decl_1998_);
v_i_2003_ = lean_ctor_get(v_value_1999_, 0);
lean_inc_ref(v_i_2003_);
v_args_2004_ = lean_ctor_get(v_value_1999_, 1);
lean_inc_ref(v_args_2004_);
lean_dec_ref_known(v_value_1999_, 2);
v___x_2005_ = l_Lean_Compiler_LCNF_instBEqCtorInfo_beq(v_info_1979_, v_i_2003_);
lean_dec_ref(v_i_2003_);
if (v___x_2005_ == 0)
{
lean_dec_ref(v_args_2004_);
lean_dec(v_fvarId_2002_);
lean_dec_ref(v_k_2001_);
lean_dec(v_snd_2000_);
return v___x_1985_;
}
else
{
lean_object* v___x_2006_; lean_object* v___x_2007_; uint8_t v___x_2008_; 
v___x_2006_ = lean_array_get_size(v_snd_2000_);
v___x_2007_ = lean_array_get_size(v_args_2004_);
v___x_2008_ = lean_nat_dec_eq(v___x_2006_, v___x_2007_);
if (v___x_2008_ == 0)
{
lean_dec_ref(v_args_2004_);
lean_dec(v_fvarId_2002_);
lean_dec_ref(v_k_2001_);
lean_dec(v_snd_2000_);
return v___x_1985_;
}
else
{
uint8_t v___x_2009_; 
v___x_2009_ = l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___redArg(v_snd_2000_, v_args_2004_, v___x_2006_);
lean_dec_ref(v_args_2004_);
lean_dec(v_snd_2000_);
if (v___x_2009_ == 0)
{
lean_dec(v_fvarId_2002_);
lean_dec_ref(v_k_2001_);
return v___x_1985_;
}
else
{
uint8_t v___x_2010_; 
v___x_2010_ = l_Lean_Compiler_LCNF_Code_isReturnOf___redArg(v_k_2001_, v_fvarId_2002_);
lean_dec(v_fvarId_2002_);
lean_dec_ref(v_k_2001_);
return v___x_2010_;
}
}
}
}
else
{
lean_dec(v_value_1999_);
lean_dec_ref(v_decl_1998_);
lean_dec_ref_known(v_fst_1997_, 2);
lean_dec(v_snd_1996_);
return v___x_1985_;
}
}
else
{
lean_dec(v_fst_1997_);
lean_dec(v_snd_1996_);
return v___x_1985_;
}
}
}
}
}
else
{
uint8_t v___x_2013_; 
lean_dec_ref(v_code_1980_);
v___x_2013_ = 0;
return v___x_2013_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr___boxed(lean_object* v_x_2014_, lean_object* v_info_2015_, lean_object* v_code_2016_){
_start:
{
uint8_t v_res_2017_; lean_object* v_r_2018_; 
v_res_2017_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr(v_x_2014_, v_info_2015_, v_code_2016_);
lean_dec_ref(v_info_2015_);
lean_dec(v_x_2014_);
v_r_2018_ = lean_box(v_res_2017_);
return v_r_2018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0(lean_object* v___x_2019_, lean_object* v_x_2020_, lean_object* v_range_2021_, lean_object* v_b_2022_, lean_object* v_i_2023_, lean_object* v_hs_2024_, lean_object* v_hl_2025_){
_start:
{
lean_object* v___x_2026_; 
v___x_2026_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___redArg(v___x_2019_, v_x_2020_, v_range_2021_, v_b_2022_, v_i_2023_);
return v___x_2026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0___boxed(lean_object* v___x_2027_, lean_object* v_x_2028_, lean_object* v_range_2029_, lean_object* v_b_2030_, lean_object* v_i_2031_, lean_object* v_hs_2032_, lean_object* v_hl_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__0(v___x_2027_, v_x_2028_, v_range_2029_, v_b_2030_, v_i_2031_, v_hs_2032_, v_hl_2033_);
lean_dec_ref(v_range_2029_);
lean_dec(v_x_2028_);
lean_dec(v___x_2027_);
return v_res_2034_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1(lean_object* v_xs_2035_, lean_object* v_ys_2036_, lean_object* v_hsz_2037_, lean_object* v_x_2038_, lean_object* v_x_2039_){
_start:
{
uint8_t v___x_2040_; 
v___x_2040_ = l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___redArg(v_xs_2035_, v_ys_2036_, v_x_2038_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1___boxed(lean_object* v_xs_2041_, lean_object* v_ys_2042_, lean_object* v_hsz_2043_, lean_object* v_x_2044_, lean_object* v_x_2045_){
_start:
{
uint8_t v_res_2046_; lean_object* v_r_2047_; 
v_res_2046_ = l_Array_isEqvAux___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr_spec__1(v_xs_2041_, v_ys_2042_, v_hsz_2043_, v_x_2044_, v_x_2045_);
lean_dec_ref(v_ys_2042_);
lean_dec_ref(v_xs_2041_);
v_r_2047_ = lean_box(v_res_2046_);
return v_r_2047_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(lean_object* v_msg_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v_toApplicative_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2091_; 
v___x_2055_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_2056_ = l_StateRefT_x27_instMonad___redArg(v___x_2055_);
v_toApplicative_2057_ = lean_ctor_get(v___x_2056_, 0);
v_isSharedCheck_2091_ = !lean_is_exclusive(v___x_2056_);
if (v_isSharedCheck_2091_ == 0)
{
lean_object* v_unused_2092_; 
v_unused_2092_ = lean_ctor_get(v___x_2056_, 1);
lean_dec(v_unused_2092_);
v___x_2059_ = v___x_2056_;
v_isShared_2060_ = v_isSharedCheck_2091_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_toApplicative_2057_);
lean_dec(v___x_2056_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2091_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v_toFunctor_2061_; lean_object* v_toSeq_2062_; lean_object* v_toSeqLeft_2063_; lean_object* v_toSeqRight_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2089_; 
v_toFunctor_2061_ = lean_ctor_get(v_toApplicative_2057_, 0);
v_toSeq_2062_ = lean_ctor_get(v_toApplicative_2057_, 2);
v_toSeqLeft_2063_ = lean_ctor_get(v_toApplicative_2057_, 3);
v_toSeqRight_2064_ = lean_ctor_get(v_toApplicative_2057_, 4);
v_isSharedCheck_2089_ = !lean_is_exclusive(v_toApplicative_2057_);
if (v_isSharedCheck_2089_ == 0)
{
lean_object* v_unused_2090_; 
v_unused_2090_ = lean_ctor_get(v_toApplicative_2057_, 1);
lean_dec(v_unused_2090_);
v___x_2066_ = v_toApplicative_2057_;
v_isShared_2067_ = v_isSharedCheck_2089_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_toSeqRight_2064_);
lean_inc(v_toSeqLeft_2063_);
lean_inc(v_toSeq_2062_);
lean_inc(v_toFunctor_2061_);
lean_dec(v_toApplicative_2057_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2089_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___f_2068_; lean_object* v___f_2069_; lean_object* v___f_2070_; lean_object* v___f_2071_; lean_object* v___x_2072_; lean_object* v___f_2073_; lean_object* v___f_2074_; lean_object* v___f_2075_; lean_object* v___x_2077_; 
v___f_2068_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_2069_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_2061_);
v___f_2070_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2070_, 0, v_toFunctor_2061_);
v___f_2071_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2071_, 0, v_toFunctor_2061_);
v___x_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2072_, 0, v___f_2070_);
lean_ctor_set(v___x_2072_, 1, v___f_2071_);
v___f_2073_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2073_, 0, v_toSeqRight_2064_);
v___f_2074_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2074_, 0, v_toSeqLeft_2063_);
v___f_2075_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2075_, 0, v_toSeq_2062_);
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 4, v___f_2073_);
lean_ctor_set(v___x_2066_, 3, v___f_2074_);
lean_ctor_set(v___x_2066_, 2, v___f_2075_);
lean_ctor_set(v___x_2066_, 1, v___f_2068_);
lean_ctor_set(v___x_2066_, 0, v___x_2072_);
v___x_2077_ = v___x_2066_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v___x_2072_);
lean_ctor_set(v_reuseFailAlloc_2088_, 1, v___f_2068_);
lean_ctor_set(v_reuseFailAlloc_2088_, 2, v___f_2075_);
lean_ctor_set(v_reuseFailAlloc_2088_, 3, v___f_2074_);
lean_ctor_set(v_reuseFailAlloc_2088_, 4, v___f_2073_);
v___x_2077_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
lean_object* v___x_2079_; 
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 1, v___f_2069_);
lean_ctor_set(v___x_2059_, 0, v___x_2077_);
v___x_2079_ = v___x_2059_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v___x_2077_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v___f_2069_);
v___x_2079_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___f_2083_; lean_object* v___f_2084_; lean_object* v___x_5240__overap_2085_; lean_object* v___x_2086_; 
v___x_2080_ = l_StateRefT_x27_instMonad___redArg(v___x_2079_);
v___x_2081_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_2082_ = l_instInhabitedOfMonad___redArg(v___x_2080_, v___x_2081_);
v___f_2083_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2083_, 0, v___x_2082_);
v___f_2084_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2084_, 0, v___f_2083_);
v___x_5240__overap_2085_ = lean_panic_fn_borrowed(v___f_2084_, v_msg_2048_);
lean_dec_ref(v___f_2084_);
lean_inc(v___y_2053_);
lean_inc_ref(v___y_2052_);
lean_inc(v___y_2051_);
lean_inc_ref(v___y_2050_);
lean_inc_ref(v___y_2049_);
v___x_2086_ = lean_apply_6(v___x_5240__overap_2085_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2086_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2086_);
lean_dec_ref(v___x_2086_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4___boxed(lean_object* v_msg_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v_res_2100_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(v_msg_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_);
v_res_2100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2100_, 0, _res.v0);
}
lean_dec(v___y_2098_);
lean_dec_ref(v___y_2097_);
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec_ref(v___y_2094_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(lean_object* v_a_2101_, lean_object* v_fallback_2102_, lean_object* v_x_2103_){
_start:
{
if (!lean_is_scalar(v_x_2103_))
{
lean_object* v_key_2104_; lean_object* v_value_2105_; lean_object* v_tail_2106_; uint8_t v___x_2107_; 
v_key_2104_ = lean_ctor_get(v_x_2103_, 0);
v_value_2105_ = lean_ctor_get(v_x_2103_, 1);
v_tail_2106_ = lean_ctor_get(v_x_2103_, 2);
v___x_2107_ = l_Lean_instBEqFVarId_beq(v_key_2104_, v_a_2101_);
if (v___x_2107_ == 0)
{
v_x_2103_ = v_tail_2106_;
goto _start;
}
else
{
lean_inc(v_value_2105_);
return v_value_2105_;
}
}
else
{
lean_inc(v_fallback_2102_);
return v_fallback_2102_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg___boxed(lean_object* v_a_2109_, lean_object* v_fallback_2110_, lean_object* v_x_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_2109_, v_fallback_2110_, v_x_2111_);
lean_dec(v_x_2111_);
lean_dec(v_fallback_2110_);
lean_dec(v_a_2109_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(lean_object* v_m_2113_, lean_object* v_a_2114_, lean_object* v_fallback_2115_){
_start:
{
lean_object* v_buckets_2116_; lean_object* v___x_2117_; uint64_t v___x_2118_; uint64_t v___x_2119_; uint64_t v___x_2120_; uint64_t v_fold_2121_; uint64_t v___x_2122_; uint64_t v___x_2123_; uint64_t v___x_2124_; size_t v___x_2125_; size_t v___x_2126_; size_t v___x_2127_; size_t v___x_2128_; size_t v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; 
v_buckets_2116_ = lean_ctor_get(v_m_2113_, 1);
v___x_2117_ = lean_array_get_size(v_buckets_2116_);
v___x_2118_ = l_Lean_instHashableFVarId_hash(v_a_2114_);
v___x_2119_ = 32ULL;
v___x_2120_ = lean_uint64_shift_right(v___x_2118_, v___x_2119_);
v_fold_2121_ = lean_uint64_xor(v___x_2118_, v___x_2120_);
v___x_2122_ = 16ULL;
v___x_2123_ = lean_uint64_shift_right(v_fold_2121_, v___x_2122_);
v___x_2124_ = lean_uint64_xor(v_fold_2121_, v___x_2123_);
v___x_2125_ = lean_uint64_to_usize(v___x_2124_);
v___x_2126_ = lean_usize_of_nat(v___x_2117_);
v___x_2127_ = ((size_t)1ULL);
v___x_2128_ = lean_usize_sub(v___x_2126_, v___x_2127_);
v___x_2129_ = lean_usize_land(v___x_2125_, v___x_2128_);
v___x_2130_ = lean_array_uget_borrowed(v_buckets_2116_, v___x_2129_);
v___x_2131_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_2114_, v_fallback_2115_, v___x_2130_);
return v___x_2131_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg___boxed(lean_object* v_m_2132_, lean_object* v_a_2133_, lean_object* v_fallback_2134_){
_start:
{
lean_object* v_res_2135_; 
v_res_2135_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_m_2132_, v_a_2133_, v_fallback_2134_);
lean_dec(v_fallback_2134_);
lean_dec(v_a_2133_);
lean_dec_ref(v_m_2132_);
return v_res_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_x_2136_, lean_object* v_x_2137_, lean_object* v_x_2138_, lean_object* v_x_2139_){
_start:
{
lean_object* v_ks_2140_; lean_object* v_vs_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2165_; 
v_ks_2140_ = lean_ctor_get(v_x_2136_, 0);
v_vs_2141_ = lean_ctor_get(v_x_2136_, 1);
v_isSharedCheck_2165_ = !lean_is_exclusive(v_x_2136_);
if (v_isSharedCheck_2165_ == 0)
{
v___x_2143_ = v_x_2136_;
v_isShared_2144_ = v_isSharedCheck_2165_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_vs_2141_);
lean_inc(v_ks_2140_);
lean_dec(v_x_2136_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2165_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2145_; uint8_t v___x_2146_; 
v___x_2145_ = lean_array_get_size(v_ks_2140_);
v___x_2146_ = lean_nat_dec_lt(v_x_2137_, v___x_2145_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2150_; 
lean_dec(v_x_2137_);
v___x_2147_ = lean_array_push(v_ks_2140_, v_x_2138_);
v___x_2148_ = lean_array_push(v_vs_2141_, v_x_2139_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 1, v___x_2148_);
lean_ctor_set(v___x_2143_, 0, v___x_2147_);
v___x_2150_ = v___x_2143_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v___x_2147_);
lean_ctor_set(v_reuseFailAlloc_2151_, 1, v___x_2148_);
v___x_2150_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
return v___x_2150_;
}
}
else
{
lean_object* v_k_x27_2152_; uint8_t v___x_2153_; 
v_k_x27_2152_ = lean_array_fget_borrowed(v_ks_2140_, v_x_2137_);
v___x_2153_ = l_Lean_instBEqFVarId_beq(v_x_2138_, v_k_x27_2152_);
if (v___x_2153_ == 0)
{
lean_object* v___x_2155_; 
if (v_isShared_2144_ == 0)
{
v___x_2155_ = v___x_2143_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_ks_2140_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_vs_2141_);
v___x_2155_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = lean_unsigned_to_nat(1u);
v___x_2157_ = lean_nat_add(v_x_2137_, v___x_2156_);
lean_dec(v_x_2137_);
v_x_2136_ = v___x_2155_;
v_x_2137_ = v___x_2157_;
goto _start;
}
}
else
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2163_; 
v___x_2160_ = lean_array_fset(v_ks_2140_, v_x_2137_, v_x_2138_);
v___x_2161_ = lean_array_fset(v_vs_2141_, v_x_2137_, v_x_2139_);
lean_dec(v_x_2137_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 1, v___x_2161_);
lean_ctor_set(v___x_2143_, 0, v___x_2160_);
v___x_2163_ = v___x_2143_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v___x_2160_);
lean_ctor_set(v_reuseFailAlloc_2164_, 1, v___x_2161_);
v___x_2163_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
return v___x_2163_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(lean_object* v_n_2166_, lean_object* v_k_2167_, lean_object* v_v_2168_){
_start:
{
lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2169_ = lean_unsigned_to_nat(0u);
v___x_2170_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(v_n_2166_, v___x_2169_, v_k_2167_, v_v_2168_);
return v___x_2170_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2171_; 
v___x_2171_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2171_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(lean_object* v_x_2172_, size_t v_x_2173_, size_t v_x_2174_, lean_object* v_x_2175_, lean_object* v_x_2176_){
_start:
{
if (lean_ptr_tag(v_x_2172_) == 0)
{
lean_object* v_es_2177_; size_t v___x_2178_; size_t v___x_2179_; lean_object* v_j_2180_; lean_object* v___x_2181_; uint8_t v___x_2182_; 
v_es_2177_ = lean_ctor_get(v_x_2172_, 0);
v___x_2178_ = ((size_t)31ULL);
v___x_2179_ = lean_usize_land(v_x_2173_, v___x_2178_);
v_j_2180_ = lean_usize_to_nat(v___x_2179_);
v___x_2181_ = lean_array_get_size(v_es_2177_);
v___x_2182_ = lean_nat_dec_lt(v_j_2180_, v___x_2181_);
if (v___x_2182_ == 0)
{
lean_dec(v_j_2180_);
lean_dec(v_x_2176_);
lean_dec(v_x_2175_);
return v_x_2172_;
}
else
{
lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2222_; 
lean_inc_ref(v_es_2177_);
v_isSharedCheck_2222_ = !lean_is_exclusive(v_x_2172_);
if (v_isSharedCheck_2222_ == 0)
{
lean_object* v_unused_2223_; 
v_unused_2223_ = lean_ctor_get(v_x_2172_, 0);
lean_dec(v_unused_2223_);
v___x_2184_ = v_x_2172_;
v_isShared_2185_ = v_isSharedCheck_2222_;
goto v_resetjp_2183_;
}
else
{
lean_dec(v_x_2172_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2222_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v_xs_2186_; lean_object* v_v_2187_; lean_object* v___x_2188_; lean_object* v_xs_x27_2189_; lean_object* v___y_2191_; 
v_xs_2186_ = lean_ensure_exclusive_array(v_es_2177_);
v_v_2187_ = lean_array_fget_borrowed(v_xs_2186_, v_j_2180_);
v___x_2188_ = lean_box(0);
v_xs_x27_2189_ = lean_array_fset_exclusive_no_dec(v_xs_2186_, v_j_2180_, v___x_2188_);
switch(lean_obj_tag(v_v_2187_))
{
case 0:
{
lean_object* v_key_2196_; lean_object* v_val_2197_; lean_object* v___x_2199_; uint8_t v_isShared_2200_; uint8_t v_isSharedCheck_2207_; 
v_key_2196_ = lean_ctor_get(v_v_2187_, 0);
v_val_2197_ = lean_ctor_get(v_v_2187_, 1);
v_isSharedCheck_2207_ = !lean_is_exclusive(v_v_2187_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2199_ = v_v_2187_;
v_isShared_2200_ = v_isSharedCheck_2207_;
goto v_resetjp_2198_;
}
else
{
lean_inc(v_val_2197_);
lean_inc(v_key_2196_);
lean_dec(v_v_2187_);
v___x_2199_ = lean_box(0);
v_isShared_2200_ = v_isSharedCheck_2207_;
goto v_resetjp_2198_;
}
v_resetjp_2198_:
{
uint8_t v___x_2201_; 
v___x_2201_ = l_Lean_instBEqFVarId_beq(v_x_2175_, v_key_2196_);
if (v___x_2201_ == 0)
{
lean_object* v___x_2202_; lean_object* v___x_2203_; 
lean_del_object(v___x_2199_);
v___x_2202_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2196_, v_val_2197_, v_x_2175_, v_x_2176_);
v___x_2203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2202_);
v___y_2191_ = v___x_2203_;
goto v___jp_2190_;
}
else
{
lean_object* v___x_2205_; 
lean_dec(v_val_2197_);
lean_dec(v_key_2196_);
if (v_isShared_2200_ == 0)
{
lean_ctor_set(v___x_2199_, 1, v_x_2176_);
lean_ctor_set(v___x_2199_, 0, v_x_2175_);
v___x_2205_ = v___x_2199_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v_x_2175_);
lean_ctor_set(v_reuseFailAlloc_2206_, 1, v_x_2176_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
v___y_2191_ = v___x_2205_;
goto v___jp_2190_;
}
}
}
}
case 1:
{
lean_object* v_node_2208_; lean_object* v___x_2210_; uint8_t v_isShared_2211_; uint8_t v_isSharedCheck_2220_; 
v_node_2208_ = lean_ctor_get(v_v_2187_, 0);
v_isSharedCheck_2220_ = !lean_is_exclusive(v_v_2187_);
if (v_isSharedCheck_2220_ == 0)
{
v___x_2210_ = v_v_2187_;
v_isShared_2211_ = v_isSharedCheck_2220_;
goto v_resetjp_2209_;
}
else
{
lean_inc(v_node_2208_);
lean_dec(v_v_2187_);
v___x_2210_ = lean_box(0);
v_isShared_2211_ = v_isSharedCheck_2220_;
goto v_resetjp_2209_;
}
v_resetjp_2209_:
{
size_t v___x_2212_; size_t v___x_2213_; size_t v___x_2214_; size_t v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2218_; 
v___x_2212_ = ((size_t)5ULL);
v___x_2213_ = lean_usize_shift_right(v_x_2173_, v___x_2212_);
v___x_2214_ = ((size_t)1ULL);
v___x_2215_ = lean_usize_add(v_x_2174_, v___x_2214_);
v___x_2216_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_node_2208_, v___x_2213_, v___x_2215_, v_x_2175_, v_x_2176_);
if (v_isShared_2211_ == 0)
{
lean_ctor_set(v___x_2210_, 0, v___x_2216_);
v___x_2218_ = v___x_2210_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2219_; 
v_reuseFailAlloc_2219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2219_, 0, v___x_2216_);
v___x_2218_ = v_reuseFailAlloc_2219_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
v___y_2191_ = v___x_2218_;
goto v___jp_2190_;
}
}
}
case 2:
{
lean_object* v___x_2221_; 
v___x_2221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2221_, 0, v_x_2175_);
lean_ctor_set(v___x_2221_, 1, v_x_2176_);
v___y_2191_ = v___x_2221_;
goto v___jp_2190_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2190_:
{
lean_object* v___x_2192_; lean_object* v___x_2194_; 
v___x_2192_ = lean_array_fset(v_xs_x27_2189_, v_j_2180_, v___y_2191_);
lean_dec(v_j_2180_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 0, v___x_2192_);
v___x_2194_ = v___x_2184_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v___x_2192_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
return v___x_2194_;
}
}
}
}
}
else
{
lean_object* v_ks_2224_; lean_object* v_vs_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2243_; 
v_ks_2224_ = lean_ctor_get(v_x_2172_, 0);
v_vs_2225_ = lean_ctor_get(v_x_2172_, 1);
v_isSharedCheck_2243_ = !lean_is_exclusive(v_x_2172_);
if (v_isSharedCheck_2243_ == 0)
{
v___x_2227_ = v_x_2172_;
v_isShared_2228_ = v_isSharedCheck_2243_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_vs_2225_);
lean_inc(v_ks_2224_);
lean_dec(v_x_2172_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2243_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v___x_2230_; 
if (v_isShared_2228_ == 0)
{
v___x_2230_ = v___x_2227_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v_ks_2224_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v_vs_2225_);
v___x_2230_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
lean_object* v_newNode_2231_; size_t v___x_2232_; uint8_t v___x_2233_; 
v_newNode_2231_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(v___x_2230_, v_x_2175_, v_x_2176_);
v___x_2232_ = ((size_t)7ULL);
v___x_2233_ = lean_usize_dec_le(v___x_2232_, v_x_2174_);
if (v___x_2233_ == 0)
{
lean_object* v___x_2234_; lean_object* v___x_2235_; uint8_t v___x_2236_; 
v___x_2234_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2231_);
v___x_2235_ = lean_unsigned_to_nat(4u);
v___x_2236_ = lean_nat_dec_lt(v___x_2234_, v___x_2235_);
lean_dec(v___x_2234_);
if (v___x_2236_ == 0)
{
lean_object* v_ks_2237_; lean_object* v_vs_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v_ks_2237_ = lean_ctor_get(v_newNode_2231_, 0);
lean_inc_ref(v_ks_2237_);
v_vs_2238_ = lean_ctor_get(v_newNode_2231_, 1);
lean_inc_ref(v_vs_2238_);
lean_dec_ref(v_newNode_2231_);
v___x_2239_ = lean_unsigned_to_nat(0u);
v___x_2240_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0);
v___x_2241_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_x_2174_, v_ks_2237_, v_vs_2238_, v___x_2239_, v___x_2240_);
lean_dec_ref(v_vs_2238_);
lean_dec_ref(v_ks_2237_);
return v___x_2241_;
}
else
{
return v_newNode_2231_;
}
}
else
{
return v_newNode_2231_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(size_t v_depth_2244_, lean_object* v_keys_2245_, lean_object* v_vals_2246_, lean_object* v_i_2247_, lean_object* v_entries_2248_){
_start:
{
lean_object* v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = lean_array_get_size(v_keys_2245_);
v___x_2250_ = lean_nat_dec_lt(v_i_2247_, v___x_2249_);
if (v___x_2250_ == 0)
{
lean_dec(v_i_2247_);
return v_entries_2248_;
}
else
{
lean_object* v_k_2251_; lean_object* v_v_2252_; uint64_t v___x_2253_; size_t v_h_2254_; size_t v___x_2255_; lean_object* v___x_2256_; size_t v___x_2257_; size_t v___x_2258_; size_t v___x_2259_; size_t v_h_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; 
v_k_2251_ = lean_array_fget_borrowed(v_keys_2245_, v_i_2247_);
v_v_2252_ = lean_array_fget_borrowed(v_vals_2246_, v_i_2247_);
v___x_2253_ = l_Lean_instHashableFVarId_hash(v_k_2251_);
v_h_2254_ = lean_uint64_to_usize(v___x_2253_);
v___x_2255_ = ((size_t)5ULL);
v___x_2256_ = lean_unsigned_to_nat(1u);
v___x_2257_ = ((size_t)1ULL);
v___x_2258_ = lean_usize_sub(v_depth_2244_, v___x_2257_);
v___x_2259_ = lean_usize_mul(v___x_2255_, v___x_2258_);
v_h_2260_ = lean_usize_shift_right(v_h_2254_, v___x_2259_);
v___x_2261_ = lean_nat_add(v_i_2247_, v___x_2256_);
lean_dec(v_i_2247_);
lean_inc(v_v_2252_);
lean_inc(v_k_2251_);
v___x_2262_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_entries_2248_, v_h_2260_, v_depth_2244_, v_k_2251_, v_v_2252_);
v_i_2247_ = v___x_2261_;
v_entries_2248_ = v___x_2262_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg___boxed(lean_object* v_depth_2264_, lean_object* v_keys_2265_, lean_object* v_vals_2266_, lean_object* v_i_2267_, lean_object* v_entries_2268_){
_start:
{
size_t v_depth_boxed_2269_; lean_object* v_res_2270_; 
v_depth_boxed_2269_ = lean_unbox_usize(v_depth_2264_);
lean_dec(v_depth_2264_);
v_res_2270_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_depth_boxed_2269_, v_keys_2265_, v_vals_2266_, v_i_2267_, v_entries_2268_);
lean_dec_ref(v_vals_2266_);
lean_dec_ref(v_keys_2265_);
return v_res_2270_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___boxed(lean_object* v_x_2271_, lean_object* v_x_2272_, lean_object* v_x_2273_, lean_object* v_x_2274_, lean_object* v_x_2275_){
_start:
{
size_t v_x_5933__boxed_2276_; size_t v_x_5934__boxed_2277_; lean_object* v_res_2278_; 
v_x_5933__boxed_2276_ = lean_unbox_usize(v_x_2272_);
lean_dec(v_x_2272_);
v_x_5934__boxed_2277_ = lean_unbox_usize(v_x_2273_);
lean_dec(v_x_2273_);
v_res_2278_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2271_, v_x_5933__boxed_2276_, v_x_5934__boxed_2277_, v_x_2274_, v_x_2275_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(lean_object* v_x_2279_, lean_object* v_x_2280_, lean_object* v_x_2281_){
_start:
{
uint64_t v___x_2282_; size_t v___x_2283_; size_t v___x_2284_; lean_object* v___x_2285_; 
v___x_2282_ = l_Lean_instHashableFVarId_hash(v_x_2280_);
v___x_2283_ = lean_uint64_to_usize(v___x_2282_);
v___x_2284_ = ((size_t)1ULL);
v___x_2285_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2279_, v___x_2283_, v___x_2284_, v_x_2280_, v_x_2281_);
return v___x_2285_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_2286_, lean_object* v_k_2287_, uint8_t v_miss_2288_, size_t v_i_2289_){
_start:
{
size_t v___x_2290_; uint8_t v___x_2291_; 
v___x_2290_ = lean_array_size(v_keys_2286_);
v___x_2291_ = lean_usize_dec_lt(v_i_2289_, v___x_2290_);
if (v___x_2291_ == 0)
{
return v_miss_2288_;
}
else
{
lean_object* v_key_2292_; uint8_t v___x_2293_; 
v_key_2292_ = lean_array_uget_borrowed(v_keys_2286_, v_i_2289_);
v___x_2293_ = l_Lean_instBEqFVarId_beq(v_k_2287_, v_key_2292_);
if (v___x_2293_ == 0)
{
size_t v___x_2294_; size_t v___x_2295_; 
v___x_2294_ = ((size_t)1ULL);
v___x_2295_ = lean_usize_add(v_i_2289_, v___x_2294_);
v_i_2289_ = v___x_2295_;
goto _start;
}
else
{
return v___x_2293_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_2297_, lean_object* v_k_2298_, lean_object* v_miss_2299_, lean_object* v_i_2300_){
_start:
{
uint8_t v_miss_boxed_2301_; size_t v_i_boxed_2302_; uint8_t v_res_2303_; lean_object* v_r_2304_; 
v_miss_boxed_2301_ = lean_unbox(v_miss_2299_);
v_i_boxed_2302_ = lean_unbox_usize(v_i_2300_);
lean_dec(v_i_2300_);
v_res_2303_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_keys_2297_, v_k_2298_, v_miss_boxed_2301_, v_i_boxed_2302_);
lean_dec(v_k_2298_);
lean_dec_ref(v_keys_2297_);
v_r_2304_ = lean_box(v_res_2303_);
return v_r_2304_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(lean_object* v_x_2305_, size_t v_x_2306_, lean_object* v_x_2307_){
_start:
{
if (lean_ptr_tag(v_x_2305_) == 0)
{
lean_object* v_es_2308_; lean_object* v___x_2309_; size_t v___x_2310_; size_t v___x_2311_; lean_object* v_j_2312_; lean_object* v___x_2313_; 
v_es_2308_ = lean_ctor_get(v_x_2305_, 0);
v___x_2309_ = lean_box(2);
v___x_2310_ = ((size_t)31ULL);
v___x_2311_ = lean_usize_land(v_x_2306_, v___x_2310_);
v_j_2312_ = lean_usize_to_nat(v___x_2311_);
v___x_2313_ = lean_array_get_borrowed(v___x_2309_, v_es_2308_, v_j_2312_);
lean_dec(v_j_2312_);
switch(lean_obj_tag(v___x_2313_))
{
case 0:
{
lean_object* v_key_2314_; uint8_t v___x_2315_; 
v_key_2314_ = lean_ctor_get(v___x_2313_, 0);
v___x_2315_ = l_Lean_instBEqFVarId_beq(v_x_2307_, v_key_2314_);
return v___x_2315_;
}
case 1:
{
lean_object* v_node_2316_; size_t v___x_2317_; size_t v___x_2318_; 
v_node_2316_ = lean_ctor_get(v___x_2313_, 0);
v___x_2317_ = ((size_t)5ULL);
v___x_2318_ = lean_usize_shift_right(v_x_2306_, v___x_2317_);
v_x_2305_ = v_node_2316_;
v_x_2306_ = v___x_2318_;
goto _start;
}
case 2:
{
uint8_t v___x_2320_; 
v___x_2320_ = 0;
return v___x_2320_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2321_; uint8_t v___x_2322_; size_t v_i_2323_; uint8_t v___x_2324_; 
v_ks_2321_ = lean_ctor_get(v_x_2305_, 0);
v___x_2322_ = 0;
v_i_2323_ = ((size_t)0ULL);
v___x_2324_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_ks_2321_, v_x_2307_, v___x_2322_, v_i_2323_);
return v___x_2324_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg___boxed(lean_object* v_x_2325_, lean_object* v_x_2326_, lean_object* v_x_2327_){
_start:
{
size_t v_x_6113__boxed_2328_; uint8_t v_res_2329_; lean_object* v_r_2330_; 
v_x_6113__boxed_2328_ = lean_unbox_usize(v_x_2326_);
lean_dec(v_x_2326_);
v_res_2329_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2325_, v_x_6113__boxed_2328_, v_x_2327_);
lean_dec(v_x_2327_);
lean_dec_ref(v_x_2325_);
v_r_2330_ = lean_box(v_res_2329_);
return v_r_2330_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(lean_object* v_x_2331_, lean_object* v_x_2332_){
_start:
{
uint64_t v___x_2333_; size_t v___x_2334_; uint8_t v___x_2335_; 
v___x_2333_ = l_Lean_instHashableFVarId_hash(v_x_2332_);
v___x_2334_ = lean_uint64_to_usize(v___x_2333_);
v___x_2335_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2331_, v___x_2334_, v_x_2332_);
return v___x_2335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg___boxed(lean_object* v_x_2336_, lean_object* v_x_2337_){
_start:
{
uint8_t v_res_2338_; lean_object* v_r_2339_; 
v_res_2338_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_x_2336_, v_x_2337_);
lean_dec(v_x_2337_);
lean_dec_ref(v_x_2336_);
v_r_2339_ = lean_box(v_res_2338_);
return v_r_2339_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1(void){
_start:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; 
v___x_2341_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_2342_ = lean_unsigned_to_nat(59u);
v___x_2343_ = lean_unsigned_to_nat(312u);
v___x_2344_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__0));
v___x_2345_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_2346_ = l_mkPanicMessageWithDecl(v___x_2345_, v___x_2344_, v___x_2343_, v___x_2342_, v___x_2341_);
return v___x_2346_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(lean_object* v_c_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_){
_start:
{
switch(lean_ptr_tag(v_c_2347_))
{
case 0:
{
lean_object* v_decl_2354_; lean_object* v_k_2355_; lean_object* v___y_2356_; uint8_t v___y_2357_; 
v_decl_2354_ = lean_ctor_get(v_c_2347_, 0);
v_k_2355_ = lean_ctor_get(v_c_2347_, 1);
lean_inc_ref(v_k_2355_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2355_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v___y_2356_ = _res.v0;
v___y_2357_ = _res.v1;
}
if (v___y_2357_ == 0)
{
size_t v___x_2358_; size_t v___x_2359_; uint8_t v___x_2360_; 
v___x_2358_ = lean_ptr_addr(v_k_2355_);
v___x_2359_ = lean_ptr_addr(v___y_2356_);
v___x_2360_ = lean_usize_dec_eq(v___x_2358_, v___x_2359_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2362_; uint8_t v_isShared_2363_; uint8_t v_isSharedCheck_2368_; 
lean_inc_ref(v_decl_2354_);
v_isSharedCheck_2368_ = !lean_is_exclusive(v_c_2347_);
if (v_isSharedCheck_2368_ == 0)
{
lean_object* v_unused_2369_; lean_object* v_unused_2370_; 
v_unused_2369_ = lean_ctor_get(v_c_2347_, 1);
lean_dec(v_unused_2369_);
v_unused_2370_ = lean_ctor_get(v_c_2347_, 0);
lean_dec(v_unused_2370_);
v___x_2362_ = v_c_2347_;
v_isShared_2363_ = v_isSharedCheck_2368_;
goto v_resetjp_2361_;
}
else
{
lean_dec(v_c_2347_);
v___x_2362_ = lean_box(0);
v_isShared_2363_ = v_isSharedCheck_2368_;
goto v_resetjp_2361_;
}
v_resetjp_2361_:
{
lean_object* v___x_2365_; 
if (v_isShared_2363_ == 0)
{
lean_ctor_set(v___x_2362_, 1, v___y_2356_);
v___x_2365_ = v___x_2362_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v_decl_2354_);
lean_ctor_set(v_reuseFailAlloc_2367_, 1, v___y_2356_);
v___x_2365_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
uint8_t v_tag_2366_; 
v_tag_2366_ = 0;
struct lean_results_1 _res = {v___x_2365_, v_tag_2366_};
return _res;
}
}
}
else
{
uint8_t v_tag_2371_; 
lean_dec(v___y_2356_);
v_tag_2371_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2371_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2347_, 2);
struct lean_results_1 _res = {v___y_2356_, v___y_2357_};
return _res;
}
}
case 2:
{
lean_object* v_decl_2372_; lean_object* v_k_2373_; lean_object* v_params_2374_; lean_object* v_type_2375_; lean_object* v_value_2376_; uint8_t v___x_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; 
v_decl_2372_ = lean_ctor_get(v_c_2347_, 0);
v_k_2373_ = lean_ctor_get(v_c_2347_, 1);
v_params_2374_ = lean_ctor_get(v_decl_2372_, 2);
v_type_2375_ = lean_ctor_get(v_decl_2372_, 3);
v_value_2376_ = lean_ctor_get(v_decl_2372_, 4);
v___x_2377_ = 1;
lean_inc_ref(v_value_2376_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_value_2376_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
if (v___y_2379_ == 0)
{
lean_object* v___y_2380_; uint8_t v___y_2381_; 
lean_inc_ref(v_params_2374_);
lean_inc_ref(v_type_2375_);
lean_inc_ref(v_decl_2372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2377_, v_decl_2372_, v_type_2375_, v_params_2374_, v___y_2378_, v_a_2350_);
v___y_2380_ = _res.v0;
v___y_2381_ = _res.v1;
}
if (v___y_2381_ == 0)
{
lean_object* v___y_2382_; uint8_t v___y_2383_; 
lean_inc_ref(v_k_2373_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2373_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
if (v___y_2383_ == 0)
{
size_t v___x_2384_; size_t v___x_2385_; uint8_t v___x_2386_; 
v___x_2384_ = lean_ptr_addr(v_k_2373_);
v___x_2385_ = lean_ptr_addr(v___y_2382_);
v___x_2386_ = lean_usize_dec_eq(v___x_2384_, v___x_2385_);
if (v___x_2386_ == 0)
{
lean_object* v___x_2388_; uint8_t v_isShared_2389_; uint8_t v_isSharedCheck_2394_; 
v_isSharedCheck_2394_ = !lean_is_exclusive(v_c_2347_);
if (v_isSharedCheck_2394_ == 0)
{
lean_object* v_unused_2395_; lean_object* v_unused_2396_; 
v_unused_2395_ = lean_ctor_get(v_c_2347_, 1);
lean_dec(v_unused_2395_);
v_unused_2396_ = lean_ctor_get(v_c_2347_, 0);
lean_dec(v_unused_2396_);
v___x_2388_ = v_c_2347_;
v_isShared_2389_ = v_isSharedCheck_2394_;
goto v_resetjp_2387_;
}
else
{
lean_dec(v_c_2347_);
v___x_2388_ = lean_box(0);
v_isShared_2389_ = v_isSharedCheck_2394_;
goto v_resetjp_2387_;
}
v_resetjp_2387_:
{
lean_object* v___x_2391_; 
if (v_isShared_2389_ == 0)
{
lean_ctor_set(v___x_2388_, 1, v___y_2382_);
lean_ctor_set(v___x_2388_, 0, v___y_2380_);
v___x_2391_ = v___x_2388_;
goto v_reusejp_2390_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___y_2380_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v___y_2382_);
v___x_2391_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2390_;
}
v_reusejp_2390_:
{
uint8_t v_tag_2392_; 
v_tag_2392_ = 0;
struct lean_results_1 _res = {v___x_2391_, v_tag_2392_};
return _res;
}
}
}
else
{
size_t v___x_2397_; size_t v___x_2398_; uint8_t v___x_2399_; 
v___x_2397_ = lean_ptr_addr(v_decl_2372_);
v___x_2398_ = lean_ptr_addr(v___y_2380_);
v___x_2399_ = lean_usize_dec_eq(v___x_2397_, v___x_2398_);
if (v___x_2399_ == 0)
{
lean_object* v___x_2401_; uint8_t v_isShared_2402_; uint8_t v_isSharedCheck_2407_; 
v_isSharedCheck_2407_ = !lean_is_exclusive(v_c_2347_);
if (v_isSharedCheck_2407_ == 0)
{
lean_object* v_unused_2408_; lean_object* v_unused_2409_; 
v_unused_2408_ = lean_ctor_get(v_c_2347_, 1);
lean_dec(v_unused_2408_);
v_unused_2409_ = lean_ctor_get(v_c_2347_, 0);
lean_dec(v_unused_2409_);
v___x_2401_ = v_c_2347_;
v_isShared_2402_ = v_isSharedCheck_2407_;
goto v_resetjp_2400_;
}
else
{
lean_dec(v_c_2347_);
v___x_2401_ = lean_box(0);
v_isShared_2402_ = v_isSharedCheck_2407_;
goto v_resetjp_2400_;
}
v_resetjp_2400_:
{
lean_object* v___x_2404_; 
if (v_isShared_2402_ == 0)
{
lean_ctor_set(v___x_2401_, 1, v___y_2382_);
lean_ctor_set(v___x_2401_, 0, v___y_2380_);
v___x_2404_ = v___x_2401_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___y_2380_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___y_2382_);
v___x_2404_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
uint8_t v_tag_2405_; 
v_tag_2405_ = 0;
struct lean_results_1 _res = {v___x_2404_, v_tag_2405_};
return _res;
}
}
}
else
{
uint8_t v_tag_2410_; 
lean_dec(v___y_2382_);
lean_dec(v___y_2380_);
v_tag_2410_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2410_};
return _res;
}
}
}
else
{
lean_dec(v___y_2380_);
lean_dec_ref_known(v_c_2347_, 2);
struct lean_results_1 _res = {v___y_2382_, v___y_2383_};
return _res;
}
}
else
{
uint8_t v_tag_2411_; 
lean_dec_ref_known(v_c_2347_, 2);
v_tag_2411_ = 1;
struct lean_results_1 _res = {v___y_2380_, v_tag_2411_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2347_, 2);
struct lean_results_1 _res = {v___y_2378_, v___y_2379_};
return _res;
}
}
case 3:
{
uint8_t v_tag_2412_; 
v_tag_2412_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2412_};
return _res;
}
case 4:
{
lean_object* v_cases_2413_; lean_object* v_typeName_2414_; lean_object* v_resultType_2415_; lean_object* v_discr_2416_; lean_object* v_alts_2417_; lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2455_; 
v_cases_2413_ = lean_ctor_get(v_c_2347_, 0);
lean_inc_ref(v_cases_2413_);
v_typeName_2414_ = lean_ctor_get(v_cases_2413_, 0);
v_resultType_2415_ = lean_ctor_get(v_cases_2413_, 1);
v_discr_2416_ = lean_ctor_get(v_cases_2413_, 2);
v_alts_2417_ = lean_ctor_get(v_cases_2413_, 3);
v_isSharedCheck_2455_ = !lean_is_exclusive(v_cases_2413_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2419_ = v_cases_2413_;
v_isShared_2420_ = v_isSharedCheck_2455_;
goto v_resetjp_2418_;
}
else
{
lean_inc(v_alts_2417_);
lean_inc(v_discr_2416_);
lean_inc(v_resultType_2415_);
lean_inc(v_typeName_2414_);
lean_dec(v_cases_2413_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2455_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v_alreadyFound_2421_; uint8_t v_relaxedReuse_2422_; lean_object* v_ownedness_2423_; uint8_t v___x_2424_; uint8_t v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; uint8_t v___x_2428_; uint8_t v___x_2429_; uint8_t v___x_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; size_t v_sz_2434_; size_t v___x_2435_; lean_object* v___y_2436_; uint8_t v___y_2437_; 
v_alreadyFound_2421_ = lean_ctor_get(v_a_2348_, 0);
v_relaxedReuse_2422_ = lean_ctor_get_uint8(v_a_2348_, sizeof(void*)*2);
v_ownedness_2423_ = lean_ctor_get(v_a_2348_, 1);
v___x_2424_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_alreadyFound_2421_, v_discr_2416_);
v___x_2425_ = 0;
v___x_2426_ = lean_box(v___x_2425_);
v___x_2427_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_ownedness_2423_, v_discr_2416_, v___x_2426_);
lean_dec(v___x_2426_);
v___x_2428_ = 1;
v___x_2429_ = lean_unbox(v___x_2427_);
lean_dec(v___x_2427_);
v___x_2430_ = l_Lean_Compiler_LCNF_instBEqOwnedness_beq(v___x_2429_, v___x_2428_);
v___x_2431_ = lean_box(0);
lean_inc_n(v_discr_2416_, 2);
lean_inc_ref(v_alreadyFound_2421_);
v___x_2432_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v_alreadyFound_2421_, v_discr_2416_, v___x_2431_);
lean_inc_ref(v_ownedness_2423_);
v___x_2433_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2433_, 0, v___x_2432_);
lean_ctor_set(v___x_2433_, 1, v_ownedness_2423_);
lean_ctor_set_uint8(v___x_2433_, sizeof(void*)*2, v_relaxedReuse_2422_);
v_sz_2434_ = lean_array_size(v_alts_2417_);
v___x_2435_ = ((size_t)0ULL);
lean_inc_ref(v_alts_2417_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(v___x_2424_, v___x_2430_, v_discr_2416_, v_sz_2434_, v___x_2435_, v_alts_2417_, v___x_2433_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v___y_2436_ = _res.v0;
v___y_2437_ = _res.v1;
}
lean_dec_ref_known(v___x_2433_, 2);
if (v___y_2437_ == 0)
{
size_t v___x_2438_; size_t v___x_2439_; uint8_t v___x_2440_; 
v___x_2438_ = lean_ptr_addr(v_alts_2417_);
lean_dec_ref(v_alts_2417_);
v___x_2439_ = lean_ptr_addr(v___y_2436_);
v___x_2440_ = lean_usize_dec_eq(v___x_2438_, v___x_2439_);
if (v___x_2440_ == 0)
{
lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2451_; 
v_isSharedCheck_2451_ = !lean_is_exclusive(v_c_2347_);
if (v_isSharedCheck_2451_ == 0)
{
lean_object* v_unused_2452_; 
v_unused_2452_ = lean_ctor_get(v_c_2347_, 0);
lean_dec(v_unused_2452_);
v___x_2442_ = v_c_2347_;
v_isShared_2443_ = v_isSharedCheck_2451_;
goto v_resetjp_2441_;
}
else
{
lean_dec(v_c_2347_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2451_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v___x_2445_; 
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 3, v___y_2436_);
v___x_2445_ = v___x_2419_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v_typeName_2414_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v_resultType_2415_);
lean_ctor_set(v_reuseFailAlloc_2450_, 2, v_discr_2416_);
lean_ctor_set(v_reuseFailAlloc_2450_, 3, v___y_2436_);
v___x_2445_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
lean_object* v___x_2447_; 
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 0, v___x_2445_);
v___x_2447_ = v___x_2442_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v___x_2445_);
v___x_2447_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
uint8_t v_tag_2448_; 
v_tag_2448_ = 0;
struct lean_results_1 _res = {v___x_2447_, v_tag_2448_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2453_; 
lean_dec(v___y_2436_);
lean_del_object(v___x_2419_);
lean_dec(v_discr_2416_);
lean_dec_ref(v_resultType_2415_);
lean_dec(v_typeName_2414_);
v_tag_2453_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2453_};
return _res;
}
}
else
{
uint8_t v_tag_2454_; 
lean_del_object(v___x_2419_);
lean_dec_ref(v_alts_2417_);
lean_dec(v_discr_2416_);
lean_dec_ref(v_resultType_2415_);
lean_dec(v_typeName_2414_);
lean_dec_ref_known(v_c_2347_, 1);
v_tag_2454_ = 1;
struct lean_results_1 _res = {v___y_2436_, v_tag_2454_};
return _res;
}
}
}
case 5:
{
uint8_t v_tag_2456_; 
v_tag_2456_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2456_};
return _res;
}
case 6:
{
uint8_t v_tag_2457_; 
v_tag_2457_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2457_};
return _res;
}
case 8:
{
lean_object* v_fvarId_2458_; lean_object* v_i_2459_; lean_object* v_y_2460_; lean_object* v_k_2461_; lean_object* v___y_2462_; uint8_t v___y_2463_; 
v_fvarId_2458_ = lean_ctor_get(v_c_2347_, 0);
v_i_2459_ = lean_ctor_get(v_c_2347_, 1);
v_y_2460_ = lean_ctor_get(v_c_2347_, 2);
v_k_2461_ = lean_ctor_get(v_c_2347_, 3);
lean_inc_ref(v_k_2461_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2461_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v___y_2462_ = _res.v0;
v___y_2463_ = _res.v1;
}
if (v___y_2463_ == 0)
{
size_t v___x_2464_; size_t v___x_2465_; uint8_t v___x_2466_; 
v___x_2464_ = lean_ptr_addr(v_k_2461_);
v___x_2465_ = lean_ptr_addr(v___y_2462_);
v___x_2466_ = lean_usize_dec_eq(v___x_2464_, v___x_2465_);
if (v___x_2466_ == 0)
{
lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2474_; 
lean_inc(v_y_2460_);
lean_inc(v_i_2459_);
lean_inc(v_fvarId_2458_);
v_isSharedCheck_2474_ = !lean_is_exclusive(v_c_2347_);
if (v_isSharedCheck_2474_ == 0)
{
lean_object* v_unused_2475_; lean_object* v_unused_2476_; lean_object* v_unused_2477_; lean_object* v_unused_2478_; 
v_unused_2475_ = lean_ctor_get(v_c_2347_, 3);
lean_dec(v_unused_2475_);
v_unused_2476_ = lean_ctor_get(v_c_2347_, 2);
lean_dec(v_unused_2476_);
v_unused_2477_ = lean_ctor_get(v_c_2347_, 1);
lean_dec(v_unused_2477_);
v_unused_2478_ = lean_ctor_get(v_c_2347_, 0);
lean_dec(v_unused_2478_);
v___x_2468_ = v_c_2347_;
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
else
{
lean_dec(v_c_2347_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v___x_2471_; 
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 3, v___y_2462_);
v___x_2471_ = v___x_2468_;
goto v_reusejp_2470_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v_fvarId_2458_);
lean_ctor_set(v_reuseFailAlloc_2473_, 1, v_i_2459_);
lean_ctor_set(v_reuseFailAlloc_2473_, 2, v_y_2460_);
lean_ctor_set(v_reuseFailAlloc_2473_, 3, v___y_2462_);
v___x_2471_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2470_;
}
v_reusejp_2470_:
{
uint8_t v_tag_2472_; 
v_tag_2472_ = 0;
struct lean_results_1 _res = {v___x_2471_, v_tag_2472_};
return _res;
}
}
}
else
{
uint8_t v_tag_2479_; 
lean_dec(v___y_2462_);
v_tag_2479_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2479_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2347_, 4);
struct lean_results_1 _res = {v___y_2462_, v___y_2463_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_2480_; lean_object* v_i_2481_; lean_object* v_offset_2482_; lean_object* v_y_2483_; lean_object* v_ty_2484_; lean_object* v_k_2485_; lean_object* v___y_2486_; uint8_t v___y_2487_; 
v_fvarId_2480_ = lean_ctor_get(v_c_2347_, 0);
v_i_2481_ = lean_ctor_get(v_c_2347_, 1);
v_offset_2482_ = lean_ctor_get(v_c_2347_, 2);
v_y_2483_ = lean_ctor_get(v_c_2347_, 3);
v_ty_2484_ = lean_ctor_get(v_c_2347_, 4);
v_k_2485_ = lean_ctor_get(v_c_2347_, 5);
lean_inc_ref(v_k_2485_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2485_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
if (v___y_2487_ == 0)
{
size_t v___x_2488_; size_t v___x_2489_; uint8_t v___x_2490_; 
v___x_2488_ = lean_ptr_addr(v_k_2485_);
v___x_2489_ = lean_ptr_addr(v___y_2486_);
v___x_2490_ = lean_usize_dec_eq(v___x_2488_, v___x_2489_);
if (v___x_2490_ == 0)
{
lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2498_; 
lean_inc_ref(v_ty_2484_);
lean_inc(v_y_2483_);
lean_inc(v_offset_2482_);
lean_inc(v_i_2481_);
lean_inc(v_fvarId_2480_);
v_isSharedCheck_2498_ = !lean_is_exclusive(v_c_2347_);
if (v_isSharedCheck_2498_ == 0)
{
lean_object* v_unused_2499_; lean_object* v_unused_2500_; lean_object* v_unused_2501_; lean_object* v_unused_2502_; lean_object* v_unused_2503_; lean_object* v_unused_2504_; 
v_unused_2499_ = lean_ctor_get(v_c_2347_, 5);
lean_dec(v_unused_2499_);
v_unused_2500_ = lean_ctor_get(v_c_2347_, 4);
lean_dec(v_unused_2500_);
v_unused_2501_ = lean_ctor_get(v_c_2347_, 3);
lean_dec(v_unused_2501_);
v_unused_2502_ = lean_ctor_get(v_c_2347_, 2);
lean_dec(v_unused_2502_);
v_unused_2503_ = lean_ctor_get(v_c_2347_, 1);
lean_dec(v_unused_2503_);
v_unused_2504_ = lean_ctor_get(v_c_2347_, 0);
lean_dec(v_unused_2504_);
v___x_2492_ = v_c_2347_;
v_isShared_2493_ = v_isSharedCheck_2498_;
goto v_resetjp_2491_;
}
else
{
lean_dec(v_c_2347_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2498_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2495_; 
if (v_isShared_2493_ == 0)
{
lean_ctor_set(v___x_2492_, 5, v___y_2486_);
v___x_2495_ = v___x_2492_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v_fvarId_2480_);
lean_ctor_set(v_reuseFailAlloc_2497_, 1, v_i_2481_);
lean_ctor_set(v_reuseFailAlloc_2497_, 2, v_offset_2482_);
lean_ctor_set(v_reuseFailAlloc_2497_, 3, v_y_2483_);
lean_ctor_set(v_reuseFailAlloc_2497_, 4, v_ty_2484_);
lean_ctor_set(v_reuseFailAlloc_2497_, 5, v___y_2486_);
v___x_2495_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
uint8_t v_tag_2496_; 
v_tag_2496_ = 0;
struct lean_results_1 _res = {v___x_2495_, v_tag_2496_};
return _res;
}
}
}
else
{
uint8_t v_tag_2505_; 
lean_dec(v___y_2486_);
v_tag_2505_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2505_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2347_, 6);
struct lean_results_1 _res = {v___y_2486_, v___y_2487_};
return _res;
}
}
case 14:
{
lean_object* v_results_2506_; lean_object* v_fn_2507_; lean_object* v_args_2508_; lean_object* v_k_2509_; lean_object* v___y_2510_; uint8_t v___y_2511_; 
v_results_2506_ = lean_ctor_get(v_c_2347_, 0);
v_fn_2507_ = lean_ctor_get(v_c_2347_, 1);
v_args_2508_ = lean_ctor_get(v_c_2347_, 2);
v_k_2509_ = lean_ctor_get(v_c_2347_, 3);
lean_inc_ref(v_k_2509_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2509_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v___y_2510_ = _res.v0;
v___y_2511_ = _res.v1;
}
if (v___y_2511_ == 0)
{
size_t v___x_2512_; size_t v___x_2513_; uint8_t v___x_2514_; 
v___x_2512_ = lean_ptr_addr(v_k_2509_);
v___x_2513_ = lean_ptr_addr(v___y_2510_);
v___x_2514_ = lean_usize_dec_eq(v___x_2512_, v___x_2513_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2522_; 
lean_inc_ref(v_args_2508_);
lean_inc(v_fn_2507_);
lean_inc_ref(v_results_2506_);
v_isSharedCheck_2522_ = !lean_is_exclusive(v_c_2347_);
if (v_isSharedCheck_2522_ == 0)
{
lean_object* v_unused_2523_; lean_object* v_unused_2524_; lean_object* v_unused_2525_; lean_object* v_unused_2526_; 
v_unused_2523_ = lean_ctor_get(v_c_2347_, 3);
lean_dec(v_unused_2523_);
v_unused_2524_ = lean_ctor_get(v_c_2347_, 2);
lean_dec(v_unused_2524_);
v_unused_2525_ = lean_ctor_get(v_c_2347_, 1);
lean_dec(v_unused_2525_);
v_unused_2526_ = lean_ctor_get(v_c_2347_, 0);
lean_dec(v_unused_2526_);
v___x_2516_ = v_c_2347_;
v_isShared_2517_ = v_isSharedCheck_2522_;
goto v_resetjp_2515_;
}
else
{
lean_dec(v_c_2347_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2522_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v___x_2519_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 3, v___y_2510_);
v___x_2519_ = v___x_2516_;
goto v_reusejp_2518_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v_results_2506_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v_fn_2507_);
lean_ctor_set(v_reuseFailAlloc_2521_, 2, v_args_2508_);
lean_ctor_set(v_reuseFailAlloc_2521_, 3, v___y_2510_);
v___x_2519_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2518_;
}
v_reusejp_2518_:
{
uint8_t v_tag_2520_; 
v_tag_2520_ = 0;
struct lean_results_1 _res = {v___x_2519_, v_tag_2520_};
return _res;
}
}
}
else
{
uint8_t v_tag_2527_; 
lean_dec(v___y_2510_);
v_tag_2527_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2527_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_2347_, 4);
struct lean_results_1 _res = {v___y_2510_, v___y_2511_};
return _res;
}
}
case 15:
{
uint8_t v_tag_2528_; 
v_tag_2528_ = 0;
struct lean_results_1 _res = {v_c_2347_, v_tag_2528_};
return _res;
}
default: 
{
lean_object* v___x_2529_; 
lean_dec_ref(v_c_2347_);
v___x_2529_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(v___x_2529_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed(lean_object* v_c_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
lean_object* v_res_2539_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_c_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_);
v_res_2539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2539_, 0, _res.v0);
}
lean_dec(v_a_2537_);
lean_dec_ref(v_a_2536_);
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec_ref(v_a_2533_);
return v_res_2539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(uint8_t v___x_2540_, uint8_t v___x_2541_, lean_object* v_discr_2542_, size_t v_sz_2543_, size_t v_i_2544_, lean_object* v_bs_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_){
_start:
{
uint8_t v___x_2552_; 
v___x_2552_ = lean_usize_dec_lt(v_i_2544_, v_sz_2543_);
if (v___x_2552_ == 0)
{
uint8_t v_tag_2553_; 
lean_dec(v_discr_2542_);
v_tag_2553_ = 0;
struct lean_results_1 _res = {v_bs_2545_, v_tag_2553_};
return _res;
}
else
{
lean_object* v___f_2554_; uint8_t v___x_2555_; lean_object* v_v_2556_; lean_object* v___x_2557_; lean_object* v_bs_x27_2558_; lean_object* v_a_2560_; lean_object* v___y_2566_; uint8_t v___y_2567_; 
v___f_2554_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed), 7, 0);
v___x_2555_ = 1;
v_v_2556_ = lean_array_uget(v_bs_2545_, v_i_2544_);
v___x_2557_ = lean_unsigned_to_nat(0u);
v_bs_x27_2558_ = lean_array_uset(v_bs_2545_, v_i_2544_, v___x_2557_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_v_2556_, v___f_2554_, v___y_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
v___y_2566_ = _res.v0;
v___y_2567_ = _res.v1;
}
if (v___y_2567_ == 0)
{
if (lean_obj_tag(v___y_2566_) == 1)
{
lean_object* v_info_2568_; lean_object* v_code_2569_; uint8_t v_relaxedReuse_2576_; 
v_info_2568_ = lean_ctor_get(v___y_2566_, 0);
v_code_2569_ = lean_ctor_get(v___y_2566_, 1);
v_relaxedReuse_2576_ = lean_ctor_get_uint8(v___y_2546_, sizeof(void*)*2);
if (v_relaxedReuse_2576_ == 0)
{
uint8_t v___x_2577_; 
lean_inc_ref(v_code_2569_);
v___x_2577_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_reconstructsDiscr(v_discr_2542_, v_info_2568_, v_code_2569_);
if (v___x_2577_ == 0)
{
goto v___jp_2570_;
}
else
{
lean_object* v___y_2578_; uint8_t v___y_2579_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_2555_, v_code_2569_, v___y_2548_);
v___y_2578_ = _res.v0;
v___y_2579_ = _res.v1;
}
if (v___y_2579_ == 0)
{
lean_object* v___x_2580_; lean_object* v___x_2581_; 
lean_dec(v___y_2578_);
lean_inc(v_discr_2542_);
v___x_2580_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2580_, 0, v_discr_2542_);
v___x_2581_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v___y_2566_, v___x_2580_);
v_a_2560_ = v___x_2581_;
goto v___jp_2559_;
}
else
{
uint8_t v_tag_2582_; 
lean_dec_ref_known(v___y_2566_, 2);
lean_dec_ref(v_bs_x27_2558_);
lean_dec(v_discr_2542_);
v_tag_2582_ = 1;
struct lean_results_1 _res = {v___y_2578_, v_tag_2582_};
return _res;
}
}
}
else
{
goto v___jp_2570_;
}
v___jp_2570_:
{
uint8_t v___x_2571_; 
v___x_2571_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_info_2568_);
if (v___x_2571_ == 0)
{
if (v___x_2540_ == 0)
{
if (v___x_2541_ == 0)
{
lean_object* v___y_2572_; uint8_t v___y_2573_; 
lean_inc_ref(v_code_2569_);
lean_inc_ref(v_info_2568_);
lean_inc(v_discr_2542_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(v_discr_2542_, v_info_2568_, v_code_2569_, v___y_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
v___y_2572_ = _res.v0;
v___y_2573_ = _res.v1;
}
if (v___y_2573_ == 0)
{
lean_object* v___x_2574_; 
v___x_2574_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v___y_2566_, v___y_2572_);
v_a_2560_ = v___x_2574_;
goto v___jp_2559_;
}
else
{
uint8_t v_tag_2575_; 
lean_dec_ref_known(v___y_2566_, 2);
lean_dec_ref(v_bs_x27_2558_);
lean_dec(v_discr_2542_);
v_tag_2575_ = 1;
struct lean_results_1 _res = {v___y_2572_, v_tag_2575_};
return _res;
}
}
else
{
v_a_2560_ = v___y_2566_;
goto v___jp_2559_;
}
}
else
{
v_a_2560_ = v___y_2566_;
goto v___jp_2559_;
}
}
else
{
v_a_2560_ = v___y_2566_;
goto v___jp_2559_;
}
}
}
else
{
v_a_2560_ = v___y_2566_;
goto v___jp_2559_;
}
}
else
{
uint8_t v_tag_2583_; 
lean_dec_ref(v_bs_x27_2558_);
lean_dec(v_discr_2542_);
v_tag_2583_ = 1;
struct lean_results_1 _res = {v___y_2566_, v_tag_2583_};
return _res;
}
v___jp_2559_:
{
size_t v___x_2561_; size_t v___x_2562_; lean_object* v___x_2563_; 
v___x_2561_ = ((size_t)1ULL);
v___x_2562_ = lean_usize_add(v_i_2544_, v___x_2561_);
v___x_2563_ = lean_array_uset(v_bs_x27_2558_, v_i_2544_, v_a_2560_);
v_i_2544_ = v___x_2562_;
v_bs_2545_ = v___x_2563_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3___boxed(lean_object* v___x_2584_, lean_object* v___x_2585_, lean_object* v_discr_2586_, lean_object* v_sz_2587_, lean_object* v_i_2588_, lean_object* v_bs_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_){
_start:
{
uint8_t v___x_6267__boxed_2596_; uint8_t v___x_6268__boxed_2597_; size_t v_sz_boxed_2598_; size_t v_i_boxed_2599_; lean_object* v_res_2600_; 
v___x_6267__boxed_2596_ = lean_unbox(v___x_2584_);
v___x_6268__boxed_2597_ = lean_unbox(v___x_2585_);
v_sz_boxed_2598_ = lean_unbox_usize(v_sz_2587_);
lean_dec(v_sz_2587_);
v_i_boxed_2599_ = lean_unbox_usize(v_i_2588_);
lean_dec(v_i_2588_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(v___x_6267__boxed_2596_, v___x_6268__boxed_2597_, v_discr_2586_, v_sz_boxed_2598_, v_i_boxed_2599_, v_bs_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_);
v_res_2600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2600_, 0, _res.v0);
}
lean_dec(v___y_2594_);
lean_dec_ref(v___y_2593_);
lean_dec(v___y_2592_);
lean_dec_ref(v___y_2591_);
lean_dec_ref(v___y_2590_);
return v_res_2600_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0(lean_object* v_00_u03b2_2601_, lean_object* v_x_2602_, lean_object* v_x_2603_){
_start:
{
uint8_t v___x_2604_; 
v___x_2604_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_x_2602_, v_x_2603_);
return v___x_2604_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___boxed(lean_object* v_00_u03b2_2605_, lean_object* v_x_2606_, lean_object* v_x_2607_){
_start:
{
uint8_t v_res_2608_; lean_object* v_r_2609_; 
v_res_2608_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0(v_00_u03b2_2605_, v_x_2606_, v_x_2607_);
lean_dec(v_x_2607_);
lean_dec_ref(v_x_2606_);
v_r_2609_ = lean_box(v_res_2608_);
return v_r_2609_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1(lean_object* v_00_u03b2_2610_, lean_object* v_m_2611_, lean_object* v_a_2612_, lean_object* v_fallback_2613_){
_start:
{
lean_object* v___x_2614_; 
v___x_2614_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_m_2611_, v_a_2612_, v_fallback_2613_);
return v___x_2614_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___boxed(lean_object* v_00_u03b2_2615_, lean_object* v_m_2616_, lean_object* v_a_2617_, lean_object* v_fallback_2618_){
_start:
{
lean_object* v_res_2619_; 
v_res_2619_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1(v_00_u03b2_2615_, v_m_2616_, v_a_2617_, v_fallback_2618_);
lean_dec(v_fallback_2618_);
lean_dec(v_a_2617_);
lean_dec_ref(v_m_2616_);
return v_res_2619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2(lean_object* v_00_u03b2_2620_, lean_object* v_x_2621_, lean_object* v_x_2622_, lean_object* v_x_2623_){
_start:
{
lean_object* v___x_2624_; 
v___x_2624_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v_x_2621_, v_x_2622_, v_x_2623_);
return v___x_2624_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0(lean_object* v_00_u03b2_2625_, lean_object* v_x_2626_, size_t v_x_2627_, lean_object* v_x_2628_){
_start:
{
uint8_t v___x_2629_; 
v___x_2629_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2626_, v_x_2627_, v_x_2628_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2630_, lean_object* v_x_2631_, lean_object* v_x_2632_, lean_object* v_x_2633_){
_start:
{
size_t v_x_6781__boxed_2634_; uint8_t v_res_2635_; lean_object* v_r_2636_; 
v_x_6781__boxed_2634_ = lean_unbox_usize(v_x_2632_);
lean_dec(v_x_2632_);
v_res_2635_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0(v_00_u03b2_2630_, v_x_2631_, v_x_6781__boxed_2634_, v_x_2633_);
lean_dec(v_x_2633_);
lean_dec_ref(v_x_2631_);
v_r_2636_ = lean_box(v_res_2635_);
return v_r_2636_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2(lean_object* v_00_u03b2_2637_, lean_object* v_a_2638_, lean_object* v_fallback_2639_, lean_object* v_x_2640_){
_start:
{
lean_object* v___x_2641_; 
v___x_2641_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_2638_, v_fallback_2639_, v_x_2640_);
return v___x_2641_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2642_, lean_object* v_a_2643_, lean_object* v_fallback_2644_, lean_object* v_x_2645_){
_start:
{
lean_object* v_res_2646_; 
v_res_2646_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2(v_00_u03b2_2642_, v_a_2643_, v_fallback_2644_, v_x_2645_);
lean_dec(v_x_2645_);
lean_dec(v_fallback_2644_);
lean_dec(v_a_2643_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4(lean_object* v_00_u03b2_2647_, lean_object* v_x_2648_, size_t v_x_2649_, size_t v_x_2650_, lean_object* v_x_2651_, lean_object* v_x_2652_){
_start:
{
lean_object* v___x_2653_; 
v___x_2653_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2648_, v_x_2649_, v_x_2650_, v_x_2651_, v_x_2652_);
return v___x_2653_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___boxed(lean_object* v_00_u03b2_2654_, lean_object* v_x_2655_, lean_object* v_x_2656_, lean_object* v_x_2657_, lean_object* v_x_2658_, lean_object* v_x_2659_){
_start:
{
size_t v_x_6797__boxed_2660_; size_t v_x_6798__boxed_2661_; lean_object* v_res_2662_; 
v_x_6797__boxed_2660_ = lean_unbox_usize(v_x_2656_);
lean_dec(v_x_2656_);
v_x_6798__boxed_2661_ = lean_unbox_usize(v_x_2657_);
lean_dec(v_x_2657_);
v_res_2662_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4(v_00_u03b2_2654_, v_x_2655_, v_x_6797__boxed_2660_, v_x_6798__boxed_2661_, v_x_2658_, v_x_2659_);
return v_res_2662_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2663_, lean_object* v_keys_2664_, lean_object* v_vals_2665_, lean_object* v_heq_2666_, lean_object* v_k_2667_, uint8_t v_miss_2668_, size_t v_i_2669_){
_start:
{
uint8_t v___x_2670_; 
v___x_2670_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_keys_2664_, v_k_2667_, v_miss_2668_, v_i_2669_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2671_, lean_object* v_keys_2672_, lean_object* v_vals_2673_, lean_object* v_heq_2674_, lean_object* v_k_2675_, lean_object* v_miss_2676_, lean_object* v_i_2677_){
_start:
{
uint8_t v_miss_boxed_2678_; size_t v_i_boxed_2679_; uint8_t v_res_2680_; lean_object* v_r_2681_; 
v_miss_boxed_2678_ = lean_unbox(v_miss_2676_);
v_i_boxed_2679_ = lean_unbox_usize(v_i_2677_);
lean_dec(v_i_2677_);
v_res_2680_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2(v_00_u03b2_2671_, v_keys_2672_, v_vals_2673_, v_heq_2674_, v_k_2675_, v_miss_boxed_2678_, v_i_boxed_2679_);
lean_dec(v_k_2675_);
lean_dec_ref(v_vals_2673_);
lean_dec_ref(v_keys_2672_);
v_r_2681_ = lean_box(v_res_2680_);
return v_r_2681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_2682_, lean_object* v_n_2683_, lean_object* v_k_2684_, lean_object* v_v_2685_){
_start:
{
lean_object* v___x_2686_; 
v___x_2686_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(v_n_2683_, v_k_2684_, v_v_2685_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_2687_, size_t v_depth_2688_, lean_object* v_keys_2689_, lean_object* v_vals_2690_, lean_object* v_heq_2691_, lean_object* v_i_2692_, lean_object* v_entries_2693_){
_start:
{
lean_object* v___x_2694_; 
v___x_2694_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_depth_2688_, v_keys_2689_, v_vals_2690_, v_i_2692_, v_entries_2693_);
return v___x_2694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___boxed(lean_object* v_00_u03b2_2695_, lean_object* v_depth_2696_, lean_object* v_keys_2697_, lean_object* v_vals_2698_, lean_object* v_heq_2699_, lean_object* v_i_2700_, lean_object* v_entries_2701_){
_start:
{
size_t v_depth_boxed_2702_; lean_object* v_res_2703_; 
v_depth_boxed_2702_ = lean_unbox_usize(v_depth_2696_);
lean_dec(v_depth_2696_);
v_res_2703_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8(v_00_u03b2_2695_, v_depth_boxed_2702_, v_keys_2697_, v_vals_2698_, v_heq_2699_, v_i_2700_, v_entries_2701_);
lean_dec_ref(v_vals_2698_);
lean_dec_ref(v_keys_2697_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b2_2704_, lean_object* v_x_2705_, lean_object* v_x_2706_, lean_object* v_x_2707_, lean_object* v_x_2708_){
_start:
{
lean_object* v___x_2709_; 
v___x_2709_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(v_x_2705_, v_x_2706_, v_x_2707_, v_x_2708_);
return v___x_2709_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(lean_object* v_msg_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_){
_start:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v_toApplicative_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2783_; 
v___x_2719_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_2720_ = l_StateRefT_x27_instMonad___redArg(v___x_2719_);
v_toApplicative_2721_ = lean_ctor_get(v___x_2720_, 0);
v_isSharedCheck_2783_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2783_ == 0)
{
lean_object* v_unused_2784_; 
v_unused_2784_ = lean_ctor_get(v___x_2720_, 1);
lean_dec(v_unused_2784_);
v___x_2723_ = v___x_2720_;
v_isShared_2724_ = v_isSharedCheck_2783_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_toApplicative_2721_);
lean_dec(v___x_2720_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2783_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v_toFunctor_2725_; lean_object* v_toSeq_2726_; lean_object* v_toSeqLeft_2727_; lean_object* v_toSeqRight_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2781_; 
v_toFunctor_2725_ = lean_ctor_get(v_toApplicative_2721_, 0);
v_toSeq_2726_ = lean_ctor_get(v_toApplicative_2721_, 2);
v_toSeqLeft_2727_ = lean_ctor_get(v_toApplicative_2721_, 3);
v_toSeqRight_2728_ = lean_ctor_get(v_toApplicative_2721_, 4);
v_isSharedCheck_2781_ = !lean_is_exclusive(v_toApplicative_2721_);
if (v_isSharedCheck_2781_ == 0)
{
lean_object* v_unused_2782_; 
v_unused_2782_ = lean_ctor_get(v_toApplicative_2721_, 1);
lean_dec(v_unused_2782_);
v___x_2730_ = v_toApplicative_2721_;
v_isShared_2731_ = v_isSharedCheck_2781_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_toSeqRight_2728_);
lean_inc(v_toSeqLeft_2727_);
lean_inc(v_toSeq_2726_);
lean_inc(v_toFunctor_2725_);
lean_dec(v_toApplicative_2721_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2781_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___f_2732_; lean_object* v___f_2733_; lean_object* v___f_2734_; lean_object* v___f_2735_; lean_object* v___x_2736_; lean_object* v___f_2737_; lean_object* v___f_2738_; lean_object* v___f_2739_; lean_object* v___x_2741_; 
v___f_2732_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_2733_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_2725_);
v___f_2734_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2734_, 0, v_toFunctor_2725_);
v___f_2735_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2735_, 0, v_toFunctor_2725_);
v___x_2736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___f_2734_);
lean_ctor_set(v___x_2736_, 1, v___f_2735_);
v___f_2737_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2737_, 0, v_toSeqRight_2728_);
v___f_2738_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2738_, 0, v_toSeqLeft_2727_);
v___f_2739_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2739_, 0, v_toSeq_2726_);
if (v_isShared_2731_ == 0)
{
lean_ctor_set(v___x_2730_, 4, v___f_2737_);
lean_ctor_set(v___x_2730_, 3, v___f_2738_);
lean_ctor_set(v___x_2730_, 2, v___f_2739_);
lean_ctor_set(v___x_2730_, 1, v___f_2732_);
lean_ctor_set(v___x_2730_, 0, v___x_2736_);
v___x_2741_ = v___x_2730_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v___x_2736_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v___f_2732_);
lean_ctor_set(v_reuseFailAlloc_2780_, 2, v___f_2739_);
lean_ctor_set(v_reuseFailAlloc_2780_, 3, v___f_2738_);
lean_ctor_set(v_reuseFailAlloc_2780_, 4, v___f_2737_);
v___x_2741_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
lean_object* v___x_2743_; 
if (v_isShared_2724_ == 0)
{
lean_ctor_set(v___x_2723_, 1, v___f_2733_);
lean_ctor_set(v___x_2723_, 0, v___x_2741_);
v___x_2743_ = v___x_2723_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2779_; 
v_reuseFailAlloc_2779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2779_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2779_, 1, v___f_2733_);
v___x_2743_ = v_reuseFailAlloc_2779_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
lean_object* v___x_2744_; lean_object* v_toApplicative_2745_; lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2777_; 
v___x_2744_ = l_StateRefT_x27_instMonad___redArg(v___x_2743_);
v_toApplicative_2745_ = lean_ctor_get(v___x_2744_, 0);
v_isSharedCheck_2777_ = !lean_is_exclusive(v___x_2744_);
if (v_isSharedCheck_2777_ == 0)
{
lean_object* v_unused_2778_; 
v_unused_2778_ = lean_ctor_get(v___x_2744_, 1);
lean_dec(v_unused_2778_);
v___x_2747_ = v___x_2744_;
v_isShared_2748_ = v_isSharedCheck_2777_;
goto v_resetjp_2746_;
}
else
{
lean_inc(v_toApplicative_2745_);
lean_dec(v___x_2744_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2777_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v_toFunctor_2749_; lean_object* v_toSeq_2750_; lean_object* v_toSeqLeft_2751_; lean_object* v_toSeqRight_2752_; lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2775_; 
v_toFunctor_2749_ = lean_ctor_get(v_toApplicative_2745_, 0);
v_toSeq_2750_ = lean_ctor_get(v_toApplicative_2745_, 2);
v_toSeqLeft_2751_ = lean_ctor_get(v_toApplicative_2745_, 3);
v_toSeqRight_2752_ = lean_ctor_get(v_toApplicative_2745_, 4);
v_isSharedCheck_2775_ = !lean_is_exclusive(v_toApplicative_2745_);
if (v_isSharedCheck_2775_ == 0)
{
lean_object* v_unused_2776_; 
v_unused_2776_ = lean_ctor_get(v_toApplicative_2745_, 1);
lean_dec(v_unused_2776_);
v___x_2754_ = v_toApplicative_2745_;
v_isShared_2755_ = v_isSharedCheck_2775_;
goto v_resetjp_2753_;
}
else
{
lean_inc(v_toSeqRight_2752_);
lean_inc(v_toSeqLeft_2751_);
lean_inc(v_toSeq_2750_);
lean_inc(v_toFunctor_2749_);
lean_dec(v_toApplicative_2745_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2775_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v___f_2756_; lean_object* v___f_2757_; lean_object* v___f_2758_; lean_object* v___f_2759_; lean_object* v___x_2760_; lean_object* v___f_2761_; lean_object* v___f_2762_; lean_object* v___f_2763_; lean_object* v___x_2765_; 
v___f_2756_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__0));
v___f_2757_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__1));
lean_inc_ref(v_toFunctor_2749_);
v___f_2758_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2758_, 0, v_toFunctor_2749_);
v___f_2759_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2759_, 0, v_toFunctor_2749_);
v___x_2760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2760_, 0, v___f_2758_);
lean_ctor_set(v___x_2760_, 1, v___f_2759_);
v___f_2761_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2761_, 0, v_toSeqRight_2752_);
v___f_2762_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2762_, 0, v_toSeqLeft_2751_);
v___f_2763_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2763_, 0, v_toSeq_2750_);
if (v_isShared_2755_ == 0)
{
lean_ctor_set(v___x_2754_, 4, v___f_2761_);
lean_ctor_set(v___x_2754_, 3, v___f_2762_);
lean_ctor_set(v___x_2754_, 2, v___f_2763_);
lean_ctor_set(v___x_2754_, 1, v___f_2756_);
lean_ctor_set(v___x_2754_, 0, v___x_2760_);
v___x_2765_ = v___x_2754_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2774_; 
v_reuseFailAlloc_2774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2774_, 0, v___x_2760_);
lean_ctor_set(v_reuseFailAlloc_2774_, 1, v___f_2756_);
lean_ctor_set(v_reuseFailAlloc_2774_, 2, v___f_2763_);
lean_ctor_set(v_reuseFailAlloc_2774_, 3, v___f_2762_);
lean_ctor_set(v_reuseFailAlloc_2774_, 4, v___f_2761_);
v___x_2765_ = v_reuseFailAlloc_2774_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
lean_object* v___x_2767_; 
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 1, v___f_2757_);
lean_ctor_set(v___x_2747_, 0, v___x_2765_);
v___x_2767_ = v___x_2747_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v___x_2765_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v___f_2757_);
v___x_2767_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_1829__overap_2771_; lean_object* v___x_2772_; 
v___x_2768_ = l_StateRefT_x27_instMonad___redArg(v___x_2767_);
v___x_2769_ = lean_box(0);
v___x_2770_ = l_instInhabitedOfMonad___redArg(v___x_2768_, v___x_2769_);
v___x_1829__overap_2771_ = lean_panic_fn_borrowed(v___x_2770_, v_msg_2712_);
lean_dec(v___x_2770_);
lean_inc(v___y_2717_);
lean_inc_ref(v___y_2716_);
lean_inc(v___y_2715_);
lean_inc_ref(v___y_2714_);
lean_inc(v___y_2713_);
v___x_2772_ = lean_apply_6(v___x_1829__overap_2771_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2772_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2772_);
lean_dec_ref(v___x_2772_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___boxed(lean_object* v_msg_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v_res_2792_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(v_msg_2785_, v___y_2786_, v___y_2787_, v___y_2788_, v___y_2789_, v___y_2790_);
v_res_2792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2792_, 0, _res.v0);
}
lean_dec(v___y_2790_);
lean_dec_ref(v___y_2789_);
lean_dec(v___y_2788_);
lean_dec_ref(v___y_2787_);
lean_dec(v___y_2786_);
return v_res_2792_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1(void){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2794_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_2795_ = lean_unsigned_to_nat(61u);
v___x_2796_ = lean_unsigned_to_nat(335u);
v___x_2797_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0));
v___x_2798_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_2799_ = l_mkPanicMessageWithDecl(v___x_2798_, v___x_2797_, v___x_2796_, v___x_2795_, v___x_2794_);
return v___x_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(lean_object* v_c_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
switch(lean_ptr_tag(v_c_2800_))
{
case 0:
{
lean_object* v_decl_2807_; lean_object* v_value_2808_; 
v_decl_2807_ = lean_ctor_get(v_c_2800_, 0);
v_value_2808_ = lean_ctor_get(v_decl_2807_, 3);
if (lean_obj_tag(v_value_2808_) == 11)
{
lean_object* v_k_2809_; lean_object* v_var_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; 
lean_inc_ref(v_value_2808_);
v_k_2809_ = lean_ctor_get(v_c_2800_, 1);
lean_inc_ref(v_k_2809_);
lean_dec_ref_known(v_c_2800_, 2);
v_var_2810_ = lean_ctor_get(v_value_2808_, 1);
lean_inc(v_var_2810_);
lean_dec_ref_known(v_value_2808_, 2);
v___x_2811_ = lean_st_ref_take(v_a_2801_);
v___x_2812_ = lean_box(0);
v___x_2813_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v___x_2811_, v_var_2810_, v___x_2812_);
v___x_2814_ = lean_st_ref_put(v_a_2801_, v___x_2813_);
v_c_2800_ = v_k_2809_;
goto _start;
}
else
{
lean_object* v_k_2817_; 
v_k_2817_ = lean_ctor_get(v_c_2800_, 1);
lean_inc_ref(v_k_2817_);
lean_dec_ref_known(v_c_2800_, 2);
v_c_2800_ = v_k_2817_;
goto _start;
}
}
case 2:
{
lean_object* v_decl_2820_; lean_object* v_k_2821_; lean_object* v_value_2822_; lean_object* v___y_2823_; uint8_t v___y_2824_; 
v_decl_2820_ = lean_ctor_get(v_c_2800_, 0);
lean_inc_ref(v_decl_2820_);
v_k_2821_ = lean_ctor_get(v_c_2800_, 1);
lean_inc_ref(v_k_2821_);
lean_dec_ref_known(v_c_2800_, 2);
v_value_2822_ = lean_ctor_get(v_decl_2820_, 4);
lean_inc_ref(v_value_2822_);
lean_dec_ref(v_decl_2820_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_value_2822_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_);
v___y_2823_ = _res.v0;
v___y_2824_ = _res.v1;
}
if (v___y_2824_ == 0)
{
lean_dec(v___y_2823_);
v_c_2800_ = v_k_2821_;
goto _start;
}
else
{
lean_dec_ref(v_k_2821_);
struct lean_results_1 _res = {v___y_2823_, v___y_2824_};
return _res;
}
}
case 3:
{
lean_object* v___x_2827_; uint8_t v_tag_2828_; 
lean_dec_ref_known(v_c_2800_, 2);
v___x_2827_ = lean_box(0);
v_tag_2828_ = 0;
struct lean_results_1 _res = {v___x_2827_, v_tag_2828_};
return _res;
}
case 4:
{
lean_object* v_cases_2829_; lean_object* v_alts_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; uint8_t v___x_2834_; 
v_cases_2829_ = lean_ctor_get(v_c_2800_, 0);
lean_inc_ref(v_cases_2829_);
lean_dec_ref_known(v_c_2800_, 1);
v_alts_2830_ = lean_ctor_get(v_cases_2829_, 3);
lean_inc_ref(v_alts_2830_);
lean_dec_ref(v_cases_2829_);
v___x_2831_ = lean_unsigned_to_nat(0u);
v___x_2832_ = lean_array_get_size(v_alts_2830_);
v___x_2833_ = lean_box(0);
v___x_2834_ = lean_nat_dec_lt(v___x_2831_, v___x_2832_);
if (v___x_2834_ == 0)
{
uint8_t v_tag_2835_; 
lean_dec_ref(v_alts_2830_);
v_tag_2835_ = 0;
struct lean_results_1 _res = {v___x_2833_, v_tag_2835_};
return _res;
}
else
{
size_t v___x_2836_; size_t v___x_2837_; lean_object* v___y_2838_; uint8_t v___y_2839_; 
v___x_2836_ = ((size_t)0ULL);
v___x_2837_ = lean_usize_of_nat(v___x_2832_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(v_alts_2830_, v___x_2836_, v___x_2837_, v___x_2833_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
lean_dec_ref(v_alts_2830_);
struct lean_results_1 _res = {v___y_2838_, v___y_2839_};
return _res;
}
}
case 5:
{
lean_object* v___x_2840_; uint8_t v_tag_2841_; 
lean_dec_ref_known(v_c_2800_, 1);
v___x_2840_ = lean_box(0);
v_tag_2841_ = 0;
struct lean_results_1 _res = {v___x_2840_, v_tag_2841_};
return _res;
}
case 6:
{
lean_object* v___x_2842_; uint8_t v_tag_2843_; 
lean_dec_ref_known(v_c_2800_, 1);
v___x_2842_ = lean_box(0);
v_tag_2843_ = 0;
struct lean_results_1 _res = {v___x_2842_, v_tag_2843_};
return _res;
}
case 8:
{
lean_object* v_k_2844_; 
v_k_2844_ = lean_ctor_get(v_c_2800_, 3);
lean_inc_ref(v_k_2844_);
lean_dec_ref_known(v_c_2800_, 4);
v_c_2800_ = v_k_2844_;
goto _start;
}
case 9:
{
lean_object* v_k_2847_; 
v_k_2847_ = lean_ctor_get(v_c_2800_, 5);
lean_inc_ref(v_k_2847_);
lean_dec_ref_known(v_c_2800_, 6);
v_c_2800_ = v_k_2847_;
goto _start;
}
case 14:
{
lean_object* v_k_2850_; 
v_k_2850_ = lean_ctor_get(v_c_2800_, 3);
lean_inc_ref(v_k_2850_);
lean_dec_ref_known(v_c_2800_, 4);
v_c_2800_ = v_k_2850_;
goto _start;
}
case 15:
{
lean_object* v___x_2853_; uint8_t v_tag_2854_; 
lean_dec_ref_known(v_c_2800_, 1);
v___x_2853_ = lean_box(0);
v_tag_2854_ = 0;
struct lean_results_1 _res = {v___x_2853_, v_tag_2854_};
return _res;
}
default: 
{
lean_object* v___x_2855_; 
lean_dec_ref(v_c_2800_);
v___x_2855_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(v___x_2855_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(lean_object* v_as_2858_, size_t v_i_2859_, size_t v_stop_2860_, lean_object* v_b_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_){
_start:
{
lean_object* v___y_2869_; uint8_t v___x_2876_; 
v___x_2876_ = lean_usize_dec_eq(v_i_2859_, v_stop_2860_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2877_; 
v___x_2877_ = lean_array_uget_borrowed(v_as_2858_, v_i_2859_);
switch(lean_obj_tag(v___x_2877_))
{
case 0:
{
lean_object* v_code_2878_; 
v_code_2878_ = lean_ctor_get(v___x_2877_, 2);
lean_inc_ref(v_code_2878_);
v___y_2869_ = v_code_2878_;
goto v___jp_2868_;
}
case 1:
{
lean_object* v_code_2879_; 
v_code_2879_ = lean_ctor_get(v___x_2877_, 1);
lean_inc_ref(v_code_2879_);
v___y_2869_ = v_code_2879_;
goto v___jp_2868_;
}
case 2:
{
lean_object* v_code_2880_; 
v_code_2880_ = lean_ctor_get(v___x_2877_, 0);
lean_inc_ref(v_code_2880_);
v___y_2869_ = v_code_2880_;
goto v___jp_2868_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2881_; 
v_tag_2881_ = 0;
struct lean_results_1 _res = {v_b_2861_, v_tag_2881_};
return _res;
}
v___jp_2868_:
{
lean_object* v___y_2870_; uint8_t v___y_2871_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v___y_2869_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_);
v___y_2870_ = _res.v0;
v___y_2871_ = _res.v1;
}
if (v___y_2871_ == 0)
{
size_t v___x_2872_; size_t v___x_2873_; 
v___x_2872_ = ((size_t)1ULL);
v___x_2873_ = lean_usize_add(v_i_2859_, v___x_2872_);
v_i_2859_ = v___x_2873_;
v_b_2861_ = v___y_2870_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2870_, v___y_2871_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0___boxed(lean_object* v_as_2882_, lean_object* v_i_2883_, lean_object* v_stop_2884_, lean_object* v_b_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
size_t v_i_boxed_2892_; size_t v_stop_boxed_2893_; lean_object* v_res_2894_; 
v_i_boxed_2892_ = lean_unbox_usize(v_i_2883_);
lean_dec(v_i_2883_);
v_stop_boxed_2893_ = lean_unbox_usize(v_stop_2884_);
lean_dec(v_stop_2884_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(v_as_2882_, v_i_boxed_2892_, v_stop_boxed_2893_, v_b_2885_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_);
v_res_2894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2894_, 0, _res.v0);
}
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec_ref(v___y_2887_);
lean_dec(v___y_2886_);
lean_dec_ref(v_as_2882_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___boxed(lean_object* v_c_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_){
_start:
{
lean_object* v_res_2902_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_c_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_);
v_res_2902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2902_, 0, _res.v0);
}
lean_dec(v_a_2900_);
lean_dec_ref(v_a_2899_);
lean_dec(v_a_2898_);
lean_dec_ref(v_a_2897_);
lean_dec(v_a_2896_);
return v_res_2902_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2903_; 
v___x_2903_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2903_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2904_; lean_object* v___x_2905_; 
v___x_2904_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0);
v___x_2905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2904_);
return v___x_2905_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg(){
_start:
{
lean_object* v___x_2907_; 
v___x_2907_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1);
return v___x_2907_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___boxed(lean_object* v___dummy_2908_){
_start:
{
lean_object* v_res_2909_; 
v_res_2909_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg();
return v_res_2909_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2910_; 
v___x_2910_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg();
return v___x_2910_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0(lean_object* v_00_u03b2_2911_){
_start:
{
lean_object* v___x_2912_; 
v___x_2912_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
return v___x_2912_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(lean_object* v_f_2913_, lean_object* v_v_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
if (lean_ptr_tag(v_v_2914_) == 0)
{
lean_object* v_code_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2933_; 
v_code_2921_ = lean_ctor_get(v_v_2914_, 0);
v_isSharedCheck_2933_ = !lean_is_exclusive(v_v_2914_);
if (v_isSharedCheck_2933_ == 0)
{
v___x_2923_ = v_v_2914_;
v_isShared_2924_ = v_isSharedCheck_2933_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_code_2921_);
lean_dec(v_v_2914_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2933_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2925_; 
lean_inc(v___y_2919_);
lean_inc_ref(v___y_2918_);
lean_inc(v___y_2917_);
lean_inc_ref(v___y_2916_);
lean_inc_ref(v___y_2915_);
v___x_2925_ = lean_apply_7(v_f_2913_, v_code_2921_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, lean_box(0));
if (lean_ptr_tag(v___x_2925_) == 0)
{
lean_object* v_a_2926_; lean_object* v___x_2928_; 
v_a_2926_ = lean_ctor_get(v___x_2925_, 0);
lean_inc(v_a_2926_);
lean_dec_ref_known(v___x_2925_, 1);
if (v_isShared_2924_ == 0)
{
lean_ctor_set(v___x_2923_, 0, v_a_2926_);
v___x_2928_ = v___x_2923_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v_a_2926_);
v___x_2928_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
uint8_t v_tag_2929_; 
v_tag_2929_ = 0;
struct lean_results_1 _res = {v___x_2928_, v_tag_2929_};
return _res;
}
}
else
{
lean_object* v_a_2931_; uint8_t v_tag_2932_; 
lean_del_object(v___x_2923_);
v_a_2931_ = lean_ctor_get(v___x_2925_, 0);
lean_inc(v_a_2931_);
lean_dec_ref_known(v___x_2925_, 1);
v_tag_2932_ = 1;
struct lean_results_1 _res = {v_a_2931_, v_tag_2932_};
return _res;
}
}
}
else
{
uint8_t v_tag_2934_; 
lean_dec_ref(v_f_2913_);
v_tag_2934_ = 0;
struct lean_results_1 _res = {v_v_2914_, v_tag_2934_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg___boxed(lean_object* v_f_2935_, lean_object* v_v_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_){
_start:
{
lean_object* v_res_2943_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v_f_2935_, v_v_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_);
v_res_2943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2943_, 0, _res.v0);
}
lean_dec(v___y_2941_);
lean_dec_ref(v___y_2940_);
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec_ref(v___y_2937_);
return v_res_2943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(uint8_t v_pu_2944_, lean_object* v_f_2945_, lean_object* v_v_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v_f_2945_, v_v_2946_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___boxed(lean_object* v_pu_2955_, lean_object* v_f_2956_, lean_object* v_v_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_){
_start:
{
uint8_t v_pu_boxed_2964_; lean_object* v_res_2965_; 
v_pu_boxed_2964_ = lean_unbox(v_pu_2955_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(v_pu_boxed_2964_, v_f_2956_, v_v_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_);
v_res_2965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2965_, 0, _res.v0);
}
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2961_);
lean_dec(v___y_2960_);
lean_dec_ref(v___y_2959_);
lean_dec_ref(v___y_2958_);
return v_res_2965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(lean_object* v_code_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_){
_start:
{
lean_object* v_alreadyFound_2974_; uint8_t v_relaxedReuse_2975_; lean_object* v_ownedness_2976_; lean_object* v___y_2977_; lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2980_; uint8_t v_relaxedReuse_2984_; 
v_relaxedReuse_2984_ = lean_ctor_get_uint8(v___y_2967_, sizeof(void*)*2);
if (v_relaxedReuse_2984_ == 0)
{
lean_object* v_ownedness_2985_; lean_object* v___x_2986_; 
v_ownedness_2985_ = lean_ctor_get(v___y_2967_, 1);
v___x_2986_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v_alreadyFound_2974_ = v___x_2986_;
v_relaxedReuse_2975_ = v_relaxedReuse_2984_;
v_ownedness_2976_ = v_ownedness_2985_;
v___y_2977_ = v___y_2968_;
v___y_2978_ = v___y_2969_;
v___y_2979_ = v___y_2970_;
v___y_2980_ = v___y_2971_;
goto v___jp_2973_;
}
else
{
lean_object* v_ownedness_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___y_2990_; uint8_t v___y_2991_; 
v_ownedness_2987_ = lean_ctor_get(v___y_2967_, 1);
v___x_2988_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v___x_2989_ = lean_st_mk_ref(v___x_2988_);
lean_inc_ref(v_code_2966_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_code_2966_, v___x_2989_, v___y_2968_, v___y_2969_, v___y_2970_, v___y_2971_);
v___y_2990_ = _res.v0;
v___y_2991_ = _res.v1;
}
if (v___y_2991_ == 0)
{
lean_object* v___x_2992_; 
lean_dec(v___y_2990_);
v___x_2992_ = lean_st_ref_get(v___x_2989_);
lean_dec(v___x_2989_);
v_alreadyFound_2974_ = v___x_2992_;
v_relaxedReuse_2975_ = v_relaxedReuse_2984_;
v_ownedness_2976_ = v_ownedness_2987_;
v___y_2977_ = v___y_2968_;
v___y_2978_ = v___y_2969_;
v___y_2979_ = v___y_2970_;
v___y_2980_ = v___y_2971_;
goto v___jp_2973_;
}
else
{
uint8_t v_tag_2993_; 
lean_dec(v___x_2989_);
lean_dec_ref(v_code_2966_);
v_tag_2993_ = 1;
struct lean_results_1 _res = {v___y_2990_, v_tag_2993_};
return _res;
}
}
v___jp_2973_:
{
lean_object* v___x_2981_; lean_object* v___y_2982_; uint8_t v___y_2983_; 
lean_inc_ref(v_ownedness_2976_);
v___x_2981_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2981_, 0, v_alreadyFound_2974_);
lean_ctor_set(v___x_2981_, 1, v_ownedness_2976_);
lean_ctor_set_uint8(v___x_2981_, sizeof(void*)*2, v_relaxedReuse_2975_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_code_2966_, v___x_2981_, v___y_2977_, v___y_2978_, v___y_2979_, v___y_2980_);
v___y_2982_ = _res.v0;
v___y_2983_ = _res.v1;
}
lean_dec_ref_known(v___x_2981_, 2);
struct lean_results_1 _res = {v___y_2982_, v___y_2983_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0___boxed(lean_object* v_code_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_){
_start:
{
lean_object* v_res_3001_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(v_code_2994_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_);
v_res_3001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3001_, 0, _res.v0);
}
lean_dec(v___y_2999_);
lean_dec_ref(v___y_2998_);
lean_dec(v___y_2997_);
lean_dec_ref(v___y_2996_);
lean_dec_ref(v___y_2995_);
return v_res_3001_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(lean_object* v_decl_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_){
_start:
{
lean_object* v_toSignature_3010_; lean_object* v_value_3011_; uint8_t v_recursive_3012_; lean_object* v_inlineAttr_x3f_3013_; lean_object* v___x_3015_; uint8_t v_isShared_3016_; uint8_t v_isSharedCheck_3025_; 
v_toSignature_3010_ = lean_ctor_get(v_decl_3003_, 0);
v_value_3011_ = lean_ctor_get(v_decl_3003_, 1);
v_recursive_3012_ = lean_ctor_get_uint8(v_decl_3003_, sizeof(void*)*3);
v_inlineAttr_x3f_3013_ = lean_ctor_get(v_decl_3003_, 2);
v_isSharedCheck_3025_ = !lean_is_exclusive(v_decl_3003_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3015_ = v_decl_3003_;
v_isShared_3016_ = v_isSharedCheck_3025_;
goto v_resetjp_3014_;
}
else
{
lean_inc(v_inlineAttr_x3f_3013_);
lean_inc(v_value_3011_);
lean_inc(v_toSignature_3010_);
lean_dec(v_decl_3003_);
v___x_3015_ = lean_box(0);
v_isShared_3016_ = v_isSharedCheck_3025_;
goto v_resetjp_3014_;
}
v_resetjp_3014_:
{
lean_object* v___f_3017_; lean_object* v___y_3018_; uint8_t v___y_3019_; 
v___f_3017_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v___f_3017_, v_value_3011_, v_a_3004_, v_a_3005_, v_a_3006_, v_a_3007_, v_a_3008_);
v___y_3018_ = _res.v0;
v___y_3019_ = _res.v1;
}
if (v___y_3019_ == 0)
{
lean_object* v___x_3021_; 
if (v_isShared_3016_ == 0)
{
lean_ctor_set(v___x_3015_, 1, v___y_3018_);
v___x_3021_ = v___x_3015_;
goto v_reusejp_3020_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v_toSignature_3010_);
lean_ctor_set(v_reuseFailAlloc_3023_, 1, v___y_3018_);
lean_ctor_set(v_reuseFailAlloc_3023_, 2, v_inlineAttr_x3f_3013_);
lean_ctor_set_uint8(v_reuseFailAlloc_3023_, sizeof(void*)*3, v_recursive_3012_);
v___x_3021_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3020_;
}
v_reusejp_3020_:
{
uint8_t v_tag_3022_; 
v_tag_3022_ = 0;
struct lean_results_1 _res = {v___x_3021_, v_tag_3022_};
return _res;
}
}
else
{
uint8_t v_tag_3024_; 
lean_del_object(v___x_3015_);
lean_dec(v_inlineAttr_x3f_3013_);
lean_dec_ref(v_toSignature_3010_);
v_tag_3024_ = 1;
struct lean_results_1 _res = {v___y_3018_, v_tag_3024_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___boxed(lean_object* v_decl_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_){
_start:
{
lean_object* v_res_3033_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v_decl_3026_, v_a_3027_, v_a_3028_, v_a_3029_, v_a_3030_, v_a_3031_);
v_res_3033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3033_, 0, _res.v0);
}
lean_dec(v_a_3031_);
lean_dec_ref(v_a_3030_);
lean_dec(v_a_3029_);
lean_dec_ref(v_a_3028_);
lean_dec_ref(v_a_3027_);
return v_res_3033_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(lean_object* v_decl_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_){
_start:
{
lean_object* v___y_3040_; uint8_t v___y_3041_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_3035_);
v___y_3040_ = _res.v0;
v___y_3041_ = _res.v1;
}
if (v___y_3041_ == 0)
{
uint8_t v_resetReuse_3042_; 
v_resetReuse_3042_ = lean_ctor_get_uint8(v___y_3040_, sizeof(void*)*4 + 2);
lean_dec(v___y_3040_);
if (v_resetReuse_3042_ == 0)
{
uint8_t v_tag_3043_; 
v_tag_3043_ = 0;
struct lean_results_1 _res = {v_decl_3034_, v_tag_3043_};
return _res;
}
else
{
lean_object* v___y_3044_; uint8_t v___y_3045_; 
lean_inc_ref(v_decl_3034_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_analyzePropagatedBorrows(v_decl_3034_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_);
v___y_3044_ = _res.v0;
v___y_3045_ = _res.v1;
}
if (v___y_3045_ == 0)
{
lean_object* v___y_3046_; uint8_t v___y_3047_; 
lean_inc(v___y_3044_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_applyOwnedness(v_decl_3034_, v___y_3044_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_);
v___y_3046_ = _res.v0;
v___y_3047_ = _res.v1;
}
if (v___y_3047_ == 0)
{
lean_object* v___x_3048_; uint8_t v___x_3049_; lean_object* v___x_3050_; lean_object* v___y_3051_; uint8_t v___y_3052_; 
v___x_3048_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v___x_3049_ = 0;
lean_inc(v___y_3044_);
v___x_3050_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3050_, 0, v___x_3048_);
lean_ctor_set(v___x_3050_, 1, v___y_3044_);
lean_ctor_set_uint8(v___x_3050_, sizeof(void*)*2, v___x_3049_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v___y_3046_, v___x_3050_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_);
v___y_3051_ = _res.v0;
v___y_3052_ = _res.v1;
}
lean_dec_ref_known(v___x_3050_, 2);
if (v___y_3052_ == 0)
{
lean_object* v___x_3053_; lean_object* v___y_3054_; uint8_t v___y_3055_; 
v___x_3053_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3053_, 0, v___x_3048_);
lean_ctor_set(v___x_3053_, 1, v___y_3044_);
lean_ctor_set_uint8(v___x_3053_, sizeof(void*)*2, v_resetReuse_3042_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v___y_3051_, v___x_3053_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_);
v___y_3054_ = _res.v0;
v___y_3055_ = _res.v1;
}
lean_dec_ref_known(v___x_3053_, 2);
struct lean_results_1 _res = {v___y_3054_, v___y_3055_};
return _res;
}
else
{
lean_dec(v___y_3044_);
struct lean_results_1 _res = {v___y_3051_, v___y_3052_};
return _res;
}
}
else
{
lean_dec(v___y_3044_);
struct lean_results_1 _res = {v___y_3046_, v___y_3047_};
return _res;
}
}
else
{
uint8_t v_tag_3056_; 
lean_dec_ref(v_decl_3034_);
v_tag_3056_ = 1;
struct lean_results_1 _res = {v___y_3044_, v_tag_3056_};
return _res;
}
}
}
else
{
uint8_t v_tag_3057_; 
lean_dec_ref(v_decl_3034_);
v_tag_3057_ = 1;
struct lean_results_1 _res = {v___y_3040_, v_tag_3057_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse___boxed(lean_object* v_decl_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_){
_start:
{
lean_object* v_res_3064_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(v_decl_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
v_res_3064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3064_, 0, _res.v0);
}
lean_dec(v_a_3062_);
lean_dec_ref(v_a_3061_);
lean_dec(v_a_3060_);
lean_dec_ref(v_a_3059_);
return v_res_3064_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_insertResetReuse___closed__3(void){
_start:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; uint8_t v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
v___x_3069_ = lean_unsigned_to_nat(0u);
v___x_3070_ = ((lean_object*)(l_Lean_Compiler_LCNF_insertResetReuse___closed__2));
v___x_3071_ = 2;
v___x_3072_ = ((lean_object*)(l_Lean_Compiler_LCNF_insertResetReuse___closed__1));
v___x_3073_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_3072_, v___x_3071_, v___x_3070_, v___x_3069_);
return v___x_3073_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_insertResetReuse(void){
_start:
{
lean_object* v___x_3074_; 
v___x_3074_ = lean_obj_once(&l_Lean_Compiler_LCNF_insertResetReuse___closed__3, &l_Lean_Compiler_LCNF_insertResetReuse___closed__3_once, _init_l_Lean_Compiler_LCNF_insertResetReuse___closed__3);
return v___x_3074_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v___x_3130_ = lean_unsigned_to_nat(2506150707u);
v___x_3131_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3132_ = l_Lean_Name_num___override(v___x_3131_, v___x_3130_);
return v___x_3132_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; 
v___x_3134_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3135_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_3136_ = l_Lean_Name_str___override(v___x_3135_, v___x_3134_);
return v___x_3136_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; 
v___x_3138_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3139_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_3140_ = l_Lean_Name_str___override(v___x_3139_, v___x_3138_);
return v___x_3140_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; 
v___x_3141_ = lean_unsigned_to_nat(2u);
v___x_3142_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_3143_ = l_Lean_Name_num___override(v___x_3142_, v___x_3141_);
return v___x_3143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3145_; uint8_t v___x_3146_; lean_object* v___x_3147_; 
v___x_3145_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3146_ = 1;
v___x_3147_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3145_, v___x_3146_, v___x_3147_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2____boxed(lean_object* v_a_3150_){
_start:
{
lean_object* v_res_3151_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_();
v_res_3151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3151_, 0, _res.v0);
}
return v_res_3151_;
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
