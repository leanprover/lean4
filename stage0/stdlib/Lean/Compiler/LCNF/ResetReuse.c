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
lean_object* l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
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
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_isFVarLiveIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_analyzePropagatedBorrows(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_applyOwnedness(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint8_t l_Lean_Compiler_LCNF_instBEqOwnedness_beq(uint8_t, uint8_t);
uint8_t l_Lean_Compiler_LCNF_CtorInfo_isScalar(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.D.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 100, .m_capacity = 100, .m_length = 99, .m_data = "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.Decl.insertResetReuseCore.collectResets"};
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(lean_object* v_c_u2081_1_, lean_object* v_c_u2082_2_, lean_object* v_a_3_){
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
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lean_box(v___x_13_);
v___x_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
return v___x_15_;
}
else
{
uint8_t v___x_16_; 
v___x_16_ = lean_nat_dec_eq(v_usize_7_, v_usize_11_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = lean_box(v___x_16_);
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
return v___x_18_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = lean_nat_dec_eq(v_ssize_8_, v_ssize_12_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_box(v___x_19_);
v___x_21_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
return v___x_21_;
}
else
{
uint8_t v_relaxedReuse_22_; 
v_relaxedReuse_22_ = lean_ctor_get_uint8(v_a_3_, sizeof(void*)*2);
if (v_relaxedReuse_22_ == 0)
{
lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_23_ = l_Lean_Name_getPrefix(v_name_5_);
v___x_24_ = l_Lean_Name_getPrefix(v_name_9_);
v___x_25_ = lean_name_eq(v___x_23_, v___x_24_);
lean_dec(v___x_24_);
lean_dec(v___x_23_);
v___x_26_ = lean_box(v___x_25_);
v___x_27_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
return v___x_27_;
}
else
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = lean_box(v_relaxedReuse_22_);
v___x_29_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
return v___x_29_;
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
v_res_34_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_c_u2081_30_, v_c_u2082_31_, v_a_32_);
lean_dec_ref(v_a_32_);
lean_dec_ref(v_c_u2082_31_);
lean_dec_ref(v_c_u2081_30_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(lean_object* v_c_u2081_35_, lean_object* v_c_u2082_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_c_u2081_35_, v_c_u2082_36_, v_a_37_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___boxed(lean_object* v_c_u2081_44_, lean_object* v_c_u2082_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse(v_c_u2081_44_, v_c_u2082_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_a_46_);
lean_dec_ref(v_c_u2082_45_);
lean_dec_ref(v_c_u2081_44_);
return v_res_52_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0(lean_object* v_msg_54_){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_56_ = lean_panic_fn_borrowed(v___x_55_, v_msg_54_);
return v___x_56_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0(void){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_instMonadEIO___redArg();
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(lean_object* v_msg_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v_toApplicative_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_106_; 
v___x_67_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_68_ = l_StateRefT_x27_instMonad___redArg(v___x_67_);
v_toApplicative_69_ = lean_ctor_get(v___x_68_, 0);
v_isSharedCheck_106_ = !lean_is_exclusive(v___x_68_);
if (v_isSharedCheck_106_ == 0)
{
lean_object* v_unused_107_; 
v_unused_107_ = lean_ctor_get(v___x_68_, 1);
lean_dec(v_unused_107_);
v___x_71_ = v___x_68_;
v_isShared_72_ = v_isSharedCheck_106_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_toApplicative_69_);
lean_dec(v___x_68_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_106_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v_toFunctor_73_; lean_object* v_toSeq_74_; lean_object* v_toSeqLeft_75_; lean_object* v_toSeqRight_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_104_; 
v_toFunctor_73_ = lean_ctor_get(v_toApplicative_69_, 0);
v_toSeq_74_ = lean_ctor_get(v_toApplicative_69_, 2);
v_toSeqLeft_75_ = lean_ctor_get(v_toApplicative_69_, 3);
v_toSeqRight_76_ = lean_ctor_get(v_toApplicative_69_, 4);
v_isSharedCheck_104_ = !lean_is_exclusive(v_toApplicative_69_);
if (v_isSharedCheck_104_ == 0)
{
lean_object* v_unused_105_; 
v_unused_105_ = lean_ctor_get(v_toApplicative_69_, 1);
lean_dec(v_unused_105_);
v___x_78_ = v_toApplicative_69_;
v_isShared_79_ = v_isSharedCheck_104_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_toSeqRight_76_);
lean_inc(v_toSeqLeft_75_);
lean_inc(v_toSeq_74_);
lean_inc(v_toFunctor_73_);
lean_dec(v_toApplicative_69_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_104_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___f_80_; lean_object* v___f_81_; lean_object* v___f_82_; lean_object* v___f_83_; lean_object* v___x_84_; lean_object* v___f_85_; lean_object* v___f_86_; lean_object* v___f_87_; lean_object* v___x_89_; 
v___f_80_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_81_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_73_);
v___f_82_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_82_, 0, v_toFunctor_73_);
v___f_83_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_83_, 0, v_toFunctor_73_);
v___x_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_84_, 0, v___f_82_);
lean_ctor_set(v___x_84_, 1, v___f_83_);
v___f_85_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_85_, 0, v_toSeqRight_76_);
v___f_86_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_86_, 0, v_toSeqLeft_75_);
v___f_87_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_87_, 0, v_toSeq_74_);
if (v_isShared_79_ == 0)
{
lean_ctor_set(v___x_78_, 4, v___f_85_);
lean_ctor_set(v___x_78_, 3, v___f_86_);
lean_ctor_set(v___x_78_, 2, v___f_87_);
lean_ctor_set(v___x_78_, 1, v___f_80_);
lean_ctor_set(v___x_78_, 0, v___x_84_);
v___x_89_ = v___x_78_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v___f_80_);
lean_ctor_set(v_reuseFailAlloc_103_, 2, v___f_87_);
lean_ctor_set(v_reuseFailAlloc_103_, 3, v___f_86_);
lean_ctor_set(v_reuseFailAlloc_103_, 4, v___f_85_);
v___x_89_ = v_reuseFailAlloc_103_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_91_; 
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 1, v___f_81_);
lean_ctor_set(v___x_71_, 0, v___x_89_);
v___x_91_ = v___x_71_;
goto v_reusejp_90_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v___x_89_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v___f_81_);
v___x_91_ = v_reuseFailAlloc_102_;
goto v_reusejp_90_;
}
v_reusejp_90_:
{
lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___f_98_; lean_object* v___f_99_; lean_object* v___x_2936__overap_100_; lean_object* v___x_101_; 
v___x_92_ = l_StateRefT_x27_instMonad___redArg(v___x_91_);
v___x_93_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_94_ = 0;
v___x_95_ = lean_box(v___x_94_);
v___x_96_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_93_);
lean_ctor_set(v___x_96_, 1, v___x_95_);
v___x_97_ = l_instInhabitedOfMonad___redArg(v___x_92_, v___x_96_);
v___f_98_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_98_, 0, v___x_97_);
v___f_99_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_99_, 0, v___f_98_);
v___x_2936__overap_100_ = lean_panic_fn_borrowed(v___f_99_, v_msg_60_);
lean_dec_ref(v___f_99_);
lean_inc(v___y_65_);
lean_inc_ref(v___y_64_);
lean_inc(v___y_63_);
lean_inc_ref(v___y_62_);
lean_inc_ref(v___y_61_);
v___x_101_ = lean_apply_6(v___x_2936__overap_100_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, lean_box(0));
return v___x_101_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___boxed(lean_object* v_msg_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v_msg_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_);
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec_ref(v___y_109_);
return v_res_115_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(lean_object* v_as_116_, size_t v_i_117_, size_t v_stop_118_){
_start:
{
uint8_t v___x_119_; 
v___x_119_ = lean_usize_dec_eq(v_i_117_, v_stop_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = lean_array_uget_borrowed(v_as_116_, v_i_117_);
v___x_121_ = lean_unbox(v___x_120_);
if (v___x_121_ == 0)
{
size_t v___x_122_; size_t v___x_123_; 
v___x_122_ = ((size_t)1ULL);
v___x_123_ = lean_usize_add(v_i_117_, v___x_122_);
v_i_117_ = v___x_123_;
goto _start;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = lean_unbox(v___x_120_);
return v___x_125_;
}
}
else
{
uint8_t v___x_126_; 
v___x_126_ = 0;
return v___x_126_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2___boxed(lean_object* v_as_127_, lean_object* v_i_128_, lean_object* v_stop_129_){
_start:
{
size_t v_i_boxed_130_; size_t v_stop_boxed_131_; uint8_t v_res_132_; lean_object* v_r_133_; 
v_i_boxed_130_ = lean_unbox_usize(v_i_128_);
lean_dec(v_i_128_);
v_stop_boxed_131_ = lean_unbox_usize(v_stop_129_);
lean_dec(v_stop_129_);
v_res_132_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(v_as_127_, v_i_boxed_130_, v_stop_boxed_131_);
lean_dec_ref(v_as_127_);
v_r_133_ = lean_box(v_res_132_);
return v_r_133_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_137_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_138_ = lean_unsigned_to_nat(9u);
v___x_139_ = lean_unsigned_to_nat(667u);
v___x_140_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__1));
v___x_141_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__0));
v___x_142_ = l_mkPanicMessageWithDecl(v___x_141_, v___x_140_, v___x_139_, v___x_138_, v___x_137_);
return v___x_142_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_145_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_146_ = lean_unsigned_to_nat(61u);
v___x_147_ = lean_unsigned_to_nat(125u);
v___x_148_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__5));
v___x_149_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_150_ = l_mkPanicMessageWithDecl(v___x_149_, v___x_148_, v___x_147_, v___x_146_, v___x_145_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(lean_object* v_info_151_, lean_object* v_w_152_, lean_object* v_c_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
uint8_t v___y_161_; lean_object* v___y_162_; lean_object* v_k_167_; lean_object* v___y_168_; lean_object* v___y_169_; lean_object* v___y_170_; lean_object* v___y_171_; lean_object* v___y_172_; 
switch(lean_ptr_tag(v_c_153_))
{
case 0:
{
lean_object* v_decl_409_; lean_object* v_value_410_; 
v_decl_409_ = lean_ctor_get(v_c_153_, 0);
lean_inc_ref(v_decl_409_);
v_value_410_ = lean_ctor_get(v_decl_409_, 3);
lean_inc(v_value_410_);
if (lean_obj_tag(v_value_410_) == 5)
{
lean_object* v_k_411_; lean_object* v_fvarId_412_; lean_object* v_binderName_413_; lean_object* v_type_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_469_; 
v_k_411_ = lean_ctor_get(v_c_153_, 1);
v_fvarId_412_ = lean_ctor_get(v_decl_409_, 0);
v_binderName_413_ = lean_ctor_get(v_decl_409_, 1);
v_type_414_ = lean_ctor_get(v_decl_409_, 2);
v_isSharedCheck_469_ = !lean_is_exclusive(v_decl_409_);
if (v_isSharedCheck_469_ == 0)
{
lean_object* v_unused_470_; 
v_unused_470_ = lean_ctor_get(v_decl_409_, 3);
lean_dec(v_unused_470_);
v___x_416_ = v_decl_409_;
v_isShared_417_ = v_isSharedCheck_469_;
goto v_resetjp_415_;
}
else
{
lean_inc(v_type_414_);
lean_inc(v_binderName_413_);
lean_inc(v_fvarId_412_);
lean_dec(v_decl_409_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_469_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
lean_object* v_i_418_; lean_object* v_args_419_; lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_468_; 
v_i_418_ = lean_ctor_get(v_value_410_, 0);
v_args_419_ = lean_ctor_get(v_value_410_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v_value_410_);
if (v_isSharedCheck_468_ == 0)
{
v___x_421_ = v_value_410_;
v_isShared_422_ = v_isSharedCheck_468_;
goto v_resetjp_420_;
}
else
{
lean_inc(v_args_419_);
lean_inc(v_i_418_);
lean_dec(v_value_410_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_468_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
uint8_t v___x_423_; lean_object* v___x_425_; 
v___x_423_ = 1;
lean_inc_ref(v_args_419_);
lean_inc_ref(v_i_418_);
if (v_isShared_422_ == 0)
{
v___x_425_ = v___x_421_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_i_418_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_args_419_);
v___x_425_ = v_reuseFailAlloc_467_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
lean_object* v___x_427_; 
lean_inc_ref(v_type_414_);
if (v_isShared_417_ == 0)
{
lean_ctor_set(v___x_416_, 3, v___x_425_);
v___x_427_ = v___x_416_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_fvarId_412_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_binderName_413_);
lean_ctor_set(v_reuseFailAlloc_466_, 2, v_type_414_);
lean_ctor_set(v_reuseFailAlloc_466_, 3, v___x_425_);
v___x_427_ = v_reuseFailAlloc_466_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_428_; 
v___x_428_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_mayReuse___redArg(v_info_151_, v_i_418_, v_a_154_);
if (lean_ptr_tag(v___x_428_) == 0)
{
lean_object* v_a_429_; uint8_t v___y_431_; uint8_t v___x_452_; 
v_a_429_ = lean_ctor_get(v___x_428_, 0);
lean_inc(v_a_429_);
lean_dec_ref_known(v___x_428_, 1);
v___x_452_ = lean_unbox(v_a_429_);
if (v___x_452_ == 0)
{
lean_dec(v_a_429_);
lean_dec_ref(v___x_427_);
lean_dec_ref(v_args_419_);
lean_dec_ref(v_i_418_);
lean_dec_ref(v_type_414_);
lean_inc_ref(v_k_411_);
v_k_167_ = v_k_411_;
v___y_168_ = v_a_154_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
goto v___jp_166_;
}
else
{
lean_object* v_cidx_453_; lean_object* v_cidx_454_; uint8_t v___x_455_; 
lean_inc_ref(v_k_411_);
lean_dec_ref_known(v_c_153_, 2);
v_cidx_453_ = lean_ctor_get(v_info_151_, 1);
v_cidx_454_ = lean_ctor_get(v_i_418_, 1);
v___x_455_ = lean_nat_dec_eq(v_cidx_453_, v_cidx_454_);
if (v___x_455_ == 0)
{
uint8_t v___x_456_; 
v___x_456_ = lean_unbox(v_a_429_);
v___y_431_ = v___x_456_;
goto v___jp_430_;
}
else
{
uint8_t v___x_457_; 
v___x_457_ = 0;
v___y_431_ = v___x_457_;
goto v___jp_430_;
}
}
v___jp_430_:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_alloc_ctor(12, 3, 1);
lean_ctor_set(v___x_432_, 0, v_w_152_);
lean_ctor_set(v___x_432_, 1, v_i_418_);
lean_ctor_set(v___x_432_, 2, v_args_419_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*3, v___y_431_);
v___x_433_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_423_, v___x_427_, v_type_414_, v___x_432_, v_a_156_);
if (lean_ptr_tag(v___x_433_) == 0)
{
lean_object* v_a_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_443_; 
v_a_434_ = lean_ctor_get(v___x_433_, 0);
v_isSharedCheck_443_ = !lean_is_exclusive(v___x_433_);
if (v_isSharedCheck_443_ == 0)
{
v___x_436_ = v___x_433_;
v_isShared_437_ = v_isSharedCheck_443_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_a_434_);
lean_dec(v___x_433_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_443_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_438_, 0, v_a_434_);
lean_ctor_set(v___x_438_, 1, v_k_411_);
v___x_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v_a_429_);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_439_);
v___x_441_ = v___x_436_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_439_);
v___x_441_ = v_reuseFailAlloc_442_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
return v___x_441_;
}
}
}
else
{
lean_object* v_a_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_451_; 
lean_dec(v_a_429_);
lean_dec_ref(v_k_411_);
v_a_444_ = lean_ctor_get(v___x_433_, 0);
v_isSharedCheck_451_ = !lean_is_exclusive(v___x_433_);
if (v_isSharedCheck_451_ == 0)
{
v___x_446_ = v___x_433_;
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_a_444_);
lean_dec(v___x_433_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_451_;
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
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v_a_444_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
return v___x_449_;
}
}
}
}
}
else
{
lean_object* v_a_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_465_; 
lean_dec_ref(v___x_427_);
lean_dec_ref(v_args_419_);
lean_dec_ref(v_i_418_);
lean_dec_ref(v_type_414_);
lean_dec_ref_known(v_c_153_, 2);
lean_dec(v_w_152_);
v_a_458_ = lean_ctor_get(v___x_428_, 0);
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_428_);
if (v_isSharedCheck_465_ == 0)
{
v___x_460_ = v___x_428_;
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_a_458_);
lean_dec(v___x_428_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
if (v_isShared_461_ == 0)
{
v___x_463_ = v___x_460_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_a_458_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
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
lean_object* v_k_471_; 
lean_dec(v_value_410_);
lean_dec_ref(v_decl_409_);
v_k_471_ = lean_ctor_get(v_c_153_, 1);
lean_inc_ref(v_k_471_);
v_k_167_ = v_k_471_;
v___y_168_ = v_a_154_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
goto v___jp_166_;
}
}
case 2:
{
lean_object* v_decl_472_; lean_object* v_k_473_; lean_object* v_params_474_; lean_object* v_type_475_; lean_object* v_value_476_; uint8_t v___x_477_; lean_object* v___x_478_; 
v_decl_472_ = lean_ctor_get(v_c_153_, 0);
v_k_473_ = lean_ctor_get(v_c_153_, 1);
v_params_474_ = lean_ctor_get(v_decl_472_, 2);
v_type_475_ = lean_ctor_get(v_decl_472_, 3);
v_value_476_ = lean_ctor_get(v_decl_472_, 4);
v___x_477_ = 1;
lean_inc_ref(v_value_476_);
lean_inc(v_w_152_);
v___x_478_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_151_, v_w_152_, v_value_476_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
if (lean_ptr_tag(v___x_478_) == 0)
{
lean_object* v_a_479_; lean_object* v_snd_480_; uint8_t v___x_481_; 
v_a_479_ = lean_ctor_get(v___x_478_, 0);
lean_inc(v_a_479_);
lean_dec_ref_known(v___x_478_, 1);
v_snd_480_ = lean_ctor_get(v_a_479_, 1);
lean_inc(v_snd_480_);
v___x_481_ = lean_unbox(v_snd_480_);
if (v___x_481_ == 0)
{
lean_dec(v_snd_480_);
lean_dec(v_a_479_);
lean_inc_ref(v_k_473_);
v_k_167_ = v_k_473_;
v___y_168_ = v_a_154_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
goto v___jp_166_;
}
else
{
lean_object* v_fst_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_532_; 
lean_dec(v_w_152_);
v_fst_482_ = lean_ctor_get(v_a_479_, 0);
v_isSharedCheck_532_ = !lean_is_exclusive(v_a_479_);
if (v_isSharedCheck_532_ == 0)
{
lean_object* v_unused_533_; 
v_unused_533_ = lean_ctor_get(v_a_479_, 1);
lean_dec(v_unused_533_);
v___x_484_ = v_a_479_;
v_isShared_485_ = v_isSharedCheck_532_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_fst_482_);
lean_dec(v_a_479_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_532_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___x_486_; 
lean_inc_ref(v_params_474_);
lean_inc_ref(v_type_475_);
lean_inc_ref(v_decl_472_);
v___x_486_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_477_, v_decl_472_, v_type_475_, v_params_474_, v_fst_482_, v_a_156_);
if (lean_ptr_tag(v___x_486_) == 0)
{
lean_object* v_a_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_523_; 
v_a_487_ = lean_ctor_get(v___x_486_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_486_);
if (v_isSharedCheck_523_ == 0)
{
v___x_489_ = v___x_486_;
v_isShared_490_ = v_isSharedCheck_523_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_a_487_);
lean_dec(v___x_486_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_523_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
lean_object* v___y_492_; size_t v___x_499_; size_t v___x_500_; uint8_t v___x_501_; 
v___x_499_ = lean_ptr_addr(v_k_473_);
v___x_500_ = lean_ptr_addr(v_k_473_);
v___x_501_ = lean_usize_dec_eq(v___x_499_, v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_508_; 
lean_inc_ref(v_k_473_);
v_isSharedCheck_508_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_508_ == 0)
{
lean_object* v_unused_509_; lean_object* v_unused_510_; 
v_unused_509_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_509_);
v_unused_510_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_510_);
v___x_503_ = v_c_153_;
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
else
{
lean_dec(v_c_153_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_506_; 
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v_a_487_);
v___x_506_ = v___x_503_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_a_487_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_k_473_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
v___y_492_ = v___x_506_;
goto v___jp_491_;
}
}
}
else
{
size_t v___x_511_; size_t v___x_512_; uint8_t v___x_513_; 
v___x_511_ = lean_ptr_addr(v_decl_472_);
v___x_512_ = lean_ptr_addr(v_a_487_);
v___x_513_ = lean_usize_dec_eq(v___x_511_, v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_520_; 
lean_inc_ref(v_k_473_);
v_isSharedCheck_520_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_520_ == 0)
{
lean_object* v_unused_521_; lean_object* v_unused_522_; 
v_unused_521_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_521_);
v_unused_522_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_522_);
v___x_515_ = v_c_153_;
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
else
{
lean_dec(v_c_153_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_518_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 0, v_a_487_);
v___x_518_ = v___x_515_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_a_487_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_k_473_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
v___y_492_ = v___x_518_;
goto v___jp_491_;
}
}
}
else
{
lean_dec(v_a_487_);
v___y_492_ = v_c_153_;
goto v___jp_491_;
}
}
v___jp_491_:
{
lean_object* v___x_494_; 
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 0, v___y_492_);
v___x_494_ = v___x_484_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___y_492_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_snd_480_);
v___x_494_ = v_reuseFailAlloc_498_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_496_; 
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 0, v___x_494_);
v___x_496_ = v___x_489_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v___x_494_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
}
}
else
{
lean_object* v_a_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_531_; 
lean_del_object(v___x_484_);
lean_dec(v_snd_480_);
lean_dec_ref_known(v_c_153_, 2);
v_a_524_ = lean_ctor_get(v___x_486_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_486_);
if (v_isSharedCheck_531_ == 0)
{
v___x_526_ = v___x_486_;
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_a_524_);
lean_dec(v___x_486_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
if (v_isShared_527_ == 0)
{
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_524_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_c_153_, 2);
lean_dec(v_w_152_);
return v___x_478_;
}
}
case 3:
{
uint8_t v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
lean_dec(v_w_152_);
v___x_534_ = 0;
v___x_535_ = lean_box(v___x_534_);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v_c_153_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
v___x_537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_537_, 0, v___x_536_);
return v___x_537_;
}
case 4:
{
lean_object* v_cases_538_; lean_object* v_typeName_539_; lean_object* v_resultType_540_; lean_object* v_discr_541_; lean_object* v_alts_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_594_; 
v_cases_538_ = lean_ctor_get(v_c_153_, 0);
lean_inc_ref(v_cases_538_);
v_typeName_539_ = lean_ctor_get(v_cases_538_, 0);
v_resultType_540_ = lean_ctor_get(v_cases_538_, 1);
v_discr_541_ = lean_ctor_get(v_cases_538_, 2);
v_alts_542_ = lean_ctor_get(v_cases_538_, 3);
v_isSharedCheck_594_ = !lean_is_exclusive(v_cases_538_);
if (v_isSharedCheck_594_ == 0)
{
v___x_544_ = v_cases_538_;
v_isShared_545_ = v_isSharedCheck_594_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_alts_542_);
lean_inc(v_discr_541_);
lean_inc(v_resultType_540_);
lean_inc(v_typeName_539_);
lean_dec(v_cases_538_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_594_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
size_t v_sz_546_; size_t v___x_547_; lean_object* v___x_548_; 
v_sz_546_ = lean_array_size(v_alts_542_);
v___x_547_ = ((size_t)0ULL);
lean_inc_ref(v_alts_542_);
v___x_548_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(v_info_151_, v_w_152_, v_sz_546_, v___x_547_, v_alts_542_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
if (lean_ptr_tag(v___x_548_) == 0)
{
lean_object* v_a_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_585_; 
v_a_549_ = lean_ctor_get(v___x_548_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v___x_548_);
if (v_isSharedCheck_585_ == 0)
{
v___x_551_ = v___x_548_;
v_isShared_552_ = v_isSharedCheck_585_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_a_549_);
lean_dec(v___x_548_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_585_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___y_554_; uint8_t v___y_555_; lean_object* v___x_561_; lean_object* v_fst_562_; lean_object* v_snd_563_; lean_object* v___y_565_; size_t v___x_571_; size_t v___x_572_; uint8_t v___x_573_; 
v___x_561_ = l_Array_unzip___redArg(v_a_549_);
lean_dec(v_a_549_);
v_fst_562_ = lean_ctor_get(v___x_561_, 0);
lean_inc(v_fst_562_);
v_snd_563_ = lean_ctor_get(v___x_561_, 1);
lean_inc(v_snd_563_);
lean_dec_ref(v___x_561_);
v___x_571_ = lean_ptr_addr(v_alts_542_);
lean_dec_ref(v_alts_542_);
v___x_572_ = lean_ptr_addr(v_fst_562_);
v___x_573_ = lean_usize_dec_eq(v___x_571_, v___x_572_);
if (v___x_573_ == 0)
{
lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_583_; 
v_isSharedCheck_583_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_583_ == 0)
{
lean_object* v_unused_584_; 
v_unused_584_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_584_);
v___x_575_ = v_c_153_;
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
else
{
lean_dec(v_c_153_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_578_; 
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 3, v_fst_562_);
v___x_578_ = v___x_544_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_typeName_539_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_resultType_540_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_discr_541_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v_fst_562_);
v___x_578_ = v_reuseFailAlloc_582_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_580_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_578_);
v___x_580_ = v___x_575_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v___x_578_);
v___x_580_ = v_reuseFailAlloc_581_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
v___y_565_ = v___x_580_;
goto v___jp_564_;
}
}
}
}
else
{
lean_dec(v_fst_562_);
lean_del_object(v___x_544_);
lean_dec(v_discr_541_);
lean_dec_ref(v_resultType_540_);
lean_dec(v_typeName_539_);
v___y_565_ = v_c_153_;
goto v___jp_564_;
}
v___jp_553_:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_556_ = lean_box(v___y_555_);
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___y_554_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 0, v___x_557_);
v___x_559_ = v___x_551_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
v___jp_564_:
{
lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_566_ = lean_unsigned_to_nat(0u);
v___x_567_ = lean_array_get_size(v_snd_563_);
v___x_568_ = lean_nat_dec_lt(v___x_566_, v___x_567_);
if (v___x_568_ == 0)
{
lean_dec(v_snd_563_);
v___y_554_ = v___y_565_;
v___y_555_ = v___x_568_;
goto v___jp_553_;
}
else
{
if (v___x_568_ == 0)
{
lean_dec(v_snd_563_);
v___y_554_ = v___y_565_;
v___y_555_ = v___x_568_;
goto v___jp_553_;
}
else
{
size_t v___x_569_; uint8_t v___x_570_; 
v___x_569_ = lean_usize_of_nat(v___x_567_);
v___x_570_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__2(v_snd_563_, v___x_547_, v___x_569_);
lean_dec(v_snd_563_);
v___y_554_ = v___y_565_;
v___y_555_ = v___x_570_;
goto v___jp_553_;
}
}
}
}
}
else
{
lean_object* v_a_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_593_; 
lean_del_object(v___x_544_);
lean_dec_ref(v_alts_542_);
lean_dec(v_discr_541_);
lean_dec_ref(v_resultType_540_);
lean_dec(v_typeName_539_);
lean_dec_ref_known(v_c_153_, 1);
v_a_586_ = lean_ctor_get(v___x_548_, 0);
v_isSharedCheck_593_ = !lean_is_exclusive(v___x_548_);
if (v_isSharedCheck_593_ == 0)
{
v___x_588_ = v___x_548_;
v_isShared_589_ = v_isSharedCheck_593_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_a_586_);
lean_dec(v___x_548_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_593_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_591_; 
if (v_isShared_589_ == 0)
{
v___x_591_ = v___x_588_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_a_586_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
return v___x_591_;
}
}
}
}
}
case 5:
{
uint8_t v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
lean_dec(v_w_152_);
v___x_595_ = 0;
v___x_596_ = lean_box(v___x_595_);
v___x_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_597_, 0, v_c_153_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
v___x_598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_598_, 0, v___x_597_);
return v___x_598_;
}
case 6:
{
uint8_t v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
lean_dec(v_w_152_);
v___x_599_ = 0;
v___x_600_ = lean_box(v___x_599_);
v___x_601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_601_, 0, v_c_153_);
lean_ctor_set(v___x_601_, 1, v___x_600_);
v___x_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
case 8:
{
lean_object* v_k_603_; 
v_k_603_ = lean_ctor_get(v_c_153_, 3);
lean_inc_ref(v_k_603_);
v_k_167_ = v_k_603_;
v___y_168_ = v_a_154_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
goto v___jp_166_;
}
case 9:
{
lean_object* v_k_604_; 
v_k_604_ = lean_ctor_get(v_c_153_, 5);
lean_inc_ref(v_k_604_);
v_k_167_ = v_k_604_;
v___y_168_ = v_a_154_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
goto v___jp_166_;
}
case 14:
{
lean_object* v_k_605_; 
v_k_605_ = lean_ctor_get(v_c_153_, 3);
lean_inc_ref(v_k_605_);
v_k_167_ = v_k_605_;
v___y_168_ = v_a_154_;
v___y_169_ = v_a_155_;
v___y_170_ = v_a_156_;
v___y_171_ = v_a_157_;
v___y_172_ = v_a_158_;
goto v___jp_166_;
}
case 15:
{
uint8_t v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
lean_dec(v_w_152_);
v___x_606_ = 0;
v___x_607_ = lean_box(v___x_606_);
v___x_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_608_, 0, v_c_153_);
lean_ctor_set(v___x_608_, 1, v___x_607_);
v___x_609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
return v___x_609_;
}
default: 
{
lean_object* v___x_610_; lean_object* v___x_611_; 
lean_dec_ref(v_c_153_);
lean_dec(v_w_152_);
v___x_610_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__6);
v___x_611_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v___x_610_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
return v___x_611_;
}
}
v___jp_160_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_163_ = lean_box(v___y_161_);
v___x_164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_164_, 0, v___y_162_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
v___x_165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
return v___x_165_;
}
v___jp_166_:
{
lean_object* v___x_173_; 
v___x_173_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_151_, v_w_152_, v_k_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_);
if (lean_ptr_tag(v___x_173_) == 0)
{
lean_object* v_a_174_; 
v_a_174_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_a_174_);
lean_dec_ref_known(v___x_173_, 1);
switch(lean_ptr_tag(v_c_153_))
{
case 0:
{
lean_object* v_fst_175_; lean_object* v_snd_176_; lean_object* v_decl_177_; lean_object* v_k_178_; size_t v___x_179_; size_t v___x_180_; uint8_t v___x_181_; 
v_fst_175_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_175_);
v_snd_176_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_176_);
lean_dec(v_a_174_);
v_decl_177_ = lean_ctor_get(v_c_153_, 0);
v_k_178_ = lean_ctor_get(v_c_153_, 1);
v___x_179_ = lean_ptr_addr(v_k_178_);
v___x_180_ = lean_ptr_addr(v_fst_175_);
v___x_181_ = lean_usize_dec_eq(v___x_179_, v___x_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_189_; 
lean_inc_ref(v_decl_177_);
v_isSharedCheck_189_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_189_ == 0)
{
lean_object* v_unused_190_; lean_object* v_unused_191_; 
v_unused_190_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_190_);
v_unused_191_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_191_);
v___x_183_ = v_c_153_;
v_isShared_184_ = v_isSharedCheck_189_;
goto v_resetjp_182_;
}
else
{
lean_dec(v_c_153_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_189_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v___x_186_; 
if (v_isShared_184_ == 0)
{
lean_ctor_set(v___x_183_, 1, v_fst_175_);
v___x_186_ = v___x_183_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_decl_177_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_fst_175_);
v___x_186_ = v_reuseFailAlloc_188_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
uint8_t v___x_187_; 
v___x_187_ = lean_unbox(v_snd_176_);
lean_dec(v_snd_176_);
v___y_161_ = v___x_187_;
v___y_162_ = v___x_186_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_192_; 
lean_dec(v_fst_175_);
v___x_192_ = lean_unbox(v_snd_176_);
lean_dec(v_snd_176_);
v___y_161_ = v___x_192_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 1:
{
lean_object* v_fst_193_; lean_object* v_snd_194_; lean_object* v_decl_195_; lean_object* v_k_196_; size_t v___x_197_; size_t v___x_198_; uint8_t v___x_199_; 
v_fst_193_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_193_);
v_snd_194_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_194_);
lean_dec(v_a_174_);
v_decl_195_ = lean_ctor_get(v_c_153_, 0);
v_k_196_ = lean_ctor_get(v_c_153_, 1);
v___x_197_ = lean_ptr_addr(v_k_196_);
v___x_198_ = lean_ptr_addr(v_fst_193_);
v___x_199_ = lean_usize_dec_eq(v___x_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_207_; 
lean_inc_ref(v_decl_195_);
v_isSharedCheck_207_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; lean_object* v_unused_209_; 
v_unused_208_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_209_);
v___x_201_ = v_c_153_;
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
else
{
lean_dec(v_c_153_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_204_; 
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v_fst_193_);
v___x_204_ = v___x_201_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_decl_195_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_fst_193_);
v___x_204_ = v_reuseFailAlloc_206_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
uint8_t v___x_205_; 
v___x_205_ = lean_unbox(v_snd_194_);
lean_dec(v_snd_194_);
v___y_161_ = v___x_205_;
v___y_162_ = v___x_204_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_210_; 
lean_dec(v_fst_193_);
v___x_210_ = lean_unbox(v_snd_194_);
lean_dec(v_snd_194_);
v___y_161_ = v___x_210_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 2:
{
lean_object* v_fst_211_; lean_object* v_snd_212_; lean_object* v_decl_213_; lean_object* v_k_214_; size_t v___x_215_; size_t v___x_216_; uint8_t v___x_217_; 
v_fst_211_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_211_);
v_snd_212_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_212_);
lean_dec(v_a_174_);
v_decl_213_ = lean_ctor_get(v_c_153_, 0);
v_k_214_ = lean_ctor_get(v_c_153_, 1);
v___x_215_ = lean_ptr_addr(v_k_214_);
v___x_216_ = lean_ptr_addr(v_fst_211_);
v___x_217_ = lean_usize_dec_eq(v___x_215_, v___x_216_);
if (v___x_217_ == 0)
{
lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_225_; 
lean_inc_ref(v_decl_213_);
v_isSharedCheck_225_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_225_ == 0)
{
lean_object* v_unused_226_; lean_object* v_unused_227_; 
v_unused_226_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_227_);
v___x_219_ = v_c_153_;
v_isShared_220_ = v_isSharedCheck_225_;
goto v_resetjp_218_;
}
else
{
lean_dec(v_c_153_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_225_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v___x_222_; 
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 1, v_fst_211_);
v___x_222_ = v___x_219_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v_decl_213_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_fst_211_);
v___x_222_ = v_reuseFailAlloc_224_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
uint8_t v___x_223_; 
v___x_223_ = lean_unbox(v_snd_212_);
lean_dec(v_snd_212_);
v___y_161_ = v___x_223_;
v___y_162_ = v___x_222_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_228_; 
lean_dec(v_fst_211_);
v___x_228_ = lean_unbox(v_snd_212_);
lean_dec(v_snd_212_);
v___y_161_ = v___x_228_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 7:
{
lean_object* v_fst_229_; lean_object* v_snd_230_; lean_object* v_fvarId_231_; lean_object* v_i_232_; lean_object* v_y_233_; lean_object* v_k_234_; size_t v___x_235_; size_t v___x_236_; uint8_t v___x_237_; 
v_fst_229_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_229_);
v_snd_230_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_230_);
lean_dec(v_a_174_);
v_fvarId_231_ = lean_ctor_get(v_c_153_, 0);
v_i_232_ = lean_ctor_get(v_c_153_, 1);
v_y_233_ = lean_ctor_get(v_c_153_, 2);
v_k_234_ = lean_ctor_get(v_c_153_, 3);
v___x_235_ = lean_ptr_addr(v_k_234_);
v___x_236_ = lean_ptr_addr(v_fst_229_);
v___x_237_ = lean_usize_dec_eq(v___x_235_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_245_; 
lean_inc(v_y_233_);
lean_inc(v_i_232_);
lean_inc(v_fvarId_231_);
v_isSharedCheck_245_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_245_ == 0)
{
lean_object* v_unused_246_; lean_object* v_unused_247_; lean_object* v_unused_248_; lean_object* v_unused_249_; 
v_unused_246_ = lean_ctor_get(v_c_153_, 3);
lean_dec(v_unused_246_);
v_unused_247_ = lean_ctor_get(v_c_153_, 2);
lean_dec(v_unused_247_);
v_unused_248_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_248_);
v_unused_249_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_249_);
v___x_239_ = v_c_153_;
v_isShared_240_ = v_isSharedCheck_245_;
goto v_resetjp_238_;
}
else
{
lean_dec(v_c_153_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_245_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v___x_242_; 
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 3, v_fst_229_);
v___x_242_ = v___x_239_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v_fvarId_231_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v_i_232_);
lean_ctor_set(v_reuseFailAlloc_244_, 2, v_y_233_);
lean_ctor_set(v_reuseFailAlloc_244_, 3, v_fst_229_);
v___x_242_ = v_reuseFailAlloc_244_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
uint8_t v___x_243_; 
v___x_243_ = lean_unbox(v_snd_230_);
lean_dec(v_snd_230_);
v___y_161_ = v___x_243_;
v___y_162_ = v___x_242_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_250_; 
lean_dec(v_fst_229_);
v___x_250_ = lean_unbox(v_snd_230_);
lean_dec(v_snd_230_);
v___y_161_ = v___x_250_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 9:
{
lean_object* v_fst_251_; lean_object* v_snd_252_; lean_object* v_fvarId_253_; lean_object* v_i_254_; lean_object* v_offset_255_; lean_object* v_y_256_; lean_object* v_ty_257_; lean_object* v_k_258_; size_t v___x_259_; size_t v___x_260_; uint8_t v___x_261_; 
v_fst_251_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_251_);
v_snd_252_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_252_);
lean_dec(v_a_174_);
v_fvarId_253_ = lean_ctor_get(v_c_153_, 0);
v_i_254_ = lean_ctor_get(v_c_153_, 1);
v_offset_255_ = lean_ctor_get(v_c_153_, 2);
v_y_256_ = lean_ctor_get(v_c_153_, 3);
v_ty_257_ = lean_ctor_get(v_c_153_, 4);
v_k_258_ = lean_ctor_get(v_c_153_, 5);
v___x_259_ = lean_ptr_addr(v_k_258_);
v___x_260_ = lean_ptr_addr(v_fst_251_);
v___x_261_ = lean_usize_dec_eq(v___x_259_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_269_; 
lean_inc_ref(v_ty_257_);
lean_inc(v_y_256_);
lean_inc(v_offset_255_);
lean_inc(v_i_254_);
lean_inc(v_fvarId_253_);
v_isSharedCheck_269_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_269_ == 0)
{
lean_object* v_unused_270_; lean_object* v_unused_271_; lean_object* v_unused_272_; lean_object* v_unused_273_; lean_object* v_unused_274_; lean_object* v_unused_275_; 
v_unused_270_ = lean_ctor_get(v_c_153_, 5);
lean_dec(v_unused_270_);
v_unused_271_ = lean_ctor_get(v_c_153_, 4);
lean_dec(v_unused_271_);
v_unused_272_ = lean_ctor_get(v_c_153_, 3);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_c_153_, 2);
lean_dec(v_unused_273_);
v_unused_274_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_274_);
v_unused_275_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_275_);
v___x_263_ = v_c_153_;
v_isShared_264_ = v_isSharedCheck_269_;
goto v_resetjp_262_;
}
else
{
lean_dec(v_c_153_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_269_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_266_; 
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 5, v_fst_251_);
v___x_266_ = v___x_263_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_fvarId_253_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_i_254_);
lean_ctor_set(v_reuseFailAlloc_268_, 2, v_offset_255_);
lean_ctor_set(v_reuseFailAlloc_268_, 3, v_y_256_);
lean_ctor_set(v_reuseFailAlloc_268_, 4, v_ty_257_);
lean_ctor_set(v_reuseFailAlloc_268_, 5, v_fst_251_);
v___x_266_ = v_reuseFailAlloc_268_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
uint8_t v___x_267_; 
v___x_267_ = lean_unbox(v_snd_252_);
lean_dec(v_snd_252_);
v___y_161_ = v___x_267_;
v___y_162_ = v___x_266_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_276_; 
lean_dec(v_fst_251_);
v___x_276_ = lean_unbox(v_snd_252_);
lean_dec(v_snd_252_);
v___y_161_ = v___x_276_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 8:
{
lean_object* v_fst_277_; lean_object* v_snd_278_; lean_object* v_fvarId_279_; lean_object* v_i_280_; lean_object* v_y_281_; lean_object* v_k_282_; size_t v___x_283_; size_t v___x_284_; uint8_t v___x_285_; 
v_fst_277_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_277_);
v_snd_278_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_278_);
lean_dec(v_a_174_);
v_fvarId_279_ = lean_ctor_get(v_c_153_, 0);
v_i_280_ = lean_ctor_get(v_c_153_, 1);
v_y_281_ = lean_ctor_get(v_c_153_, 2);
v_k_282_ = lean_ctor_get(v_c_153_, 3);
v___x_283_ = lean_ptr_addr(v_k_282_);
v___x_284_ = lean_ptr_addr(v_fst_277_);
v___x_285_ = lean_usize_dec_eq(v___x_283_, v___x_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_293_; 
lean_inc(v_y_281_);
lean_inc(v_i_280_);
lean_inc(v_fvarId_279_);
v_isSharedCheck_293_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_293_ == 0)
{
lean_object* v_unused_294_; lean_object* v_unused_295_; lean_object* v_unused_296_; lean_object* v_unused_297_; 
v_unused_294_ = lean_ctor_get(v_c_153_, 3);
lean_dec(v_unused_294_);
v_unused_295_ = lean_ctor_get(v_c_153_, 2);
lean_dec(v_unused_295_);
v_unused_296_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_297_);
v___x_287_ = v_c_153_;
v_isShared_288_ = v_isSharedCheck_293_;
goto v_resetjp_286_;
}
else
{
lean_dec(v_c_153_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_293_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_290_; 
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 3, v_fst_277_);
v___x_290_ = v___x_287_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_fvarId_279_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_i_280_);
lean_ctor_set(v_reuseFailAlloc_292_, 2, v_y_281_);
lean_ctor_set(v_reuseFailAlloc_292_, 3, v_fst_277_);
v___x_290_ = v_reuseFailAlloc_292_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
uint8_t v___x_291_; 
v___x_291_ = lean_unbox(v_snd_278_);
lean_dec(v_snd_278_);
v___y_161_ = v___x_291_;
v___y_162_ = v___x_290_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_298_; 
lean_dec(v_fst_277_);
v___x_298_ = lean_unbox(v_snd_278_);
lean_dec(v_snd_278_);
v___y_161_ = v___x_298_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 10:
{
lean_object* v_fst_299_; lean_object* v_snd_300_; lean_object* v_fvarId_301_; lean_object* v_cidx_302_; lean_object* v_k_303_; size_t v___x_304_; size_t v___x_305_; uint8_t v___x_306_; 
v_fst_299_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_299_);
v_snd_300_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_300_);
lean_dec(v_a_174_);
v_fvarId_301_ = lean_ctor_get(v_c_153_, 0);
v_cidx_302_ = lean_ctor_get(v_c_153_, 1);
v_k_303_ = lean_ctor_get(v_c_153_, 2);
v___x_304_ = lean_ptr_addr(v_k_303_);
v___x_305_ = lean_ptr_addr(v_fst_299_);
v___x_306_ = lean_usize_dec_eq(v___x_304_, v___x_305_);
if (v___x_306_ == 0)
{
lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_314_; 
lean_inc(v_cidx_302_);
lean_inc(v_fvarId_301_);
v_isSharedCheck_314_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; lean_object* v_unused_316_; lean_object* v_unused_317_; 
v_unused_315_ = lean_ctor_get(v_c_153_, 2);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_316_);
v_unused_317_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_317_);
v___x_308_ = v_c_153_;
v_isShared_309_ = v_isSharedCheck_314_;
goto v_resetjp_307_;
}
else
{
lean_dec(v_c_153_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_314_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v___x_311_; 
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 2, v_fst_299_);
v___x_311_ = v___x_308_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_fvarId_301_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_cidx_302_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v_fst_299_);
v___x_311_ = v_reuseFailAlloc_313_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
uint8_t v___x_312_; 
v___x_312_ = lean_unbox(v_snd_300_);
lean_dec(v_snd_300_);
v___y_161_ = v___x_312_;
v___y_162_ = v___x_311_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_318_; 
lean_dec(v_fst_299_);
v___x_318_ = lean_unbox(v_snd_300_);
lean_dec(v_snd_300_);
v___y_161_ = v___x_318_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 11:
{
lean_object* v_fst_319_; lean_object* v_snd_320_; lean_object* v_fvarId_321_; lean_object* v_n_322_; uint8_t v_check_323_; uint8_t v_persistent_324_; lean_object* v_k_325_; size_t v___x_326_; size_t v___x_327_; uint8_t v___x_328_; 
v_fst_319_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_319_);
v_snd_320_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_320_);
lean_dec(v_a_174_);
v_fvarId_321_ = lean_ctor_get(v_c_153_, 0);
v_n_322_ = lean_ctor_get(v_c_153_, 1);
v_check_323_ = lean_ctor_get_uint8(v_c_153_, sizeof(void*)*3);
v_persistent_324_ = lean_ctor_get_uint8(v_c_153_, sizeof(void*)*3 + 1);
v_k_325_ = lean_ctor_get(v_c_153_, 2);
v___x_326_ = lean_ptr_addr(v_k_325_);
v___x_327_ = lean_ptr_addr(v_fst_319_);
v___x_328_ = lean_usize_dec_eq(v___x_326_, v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_336_; 
lean_inc(v_n_322_);
lean_inc(v_fvarId_321_);
v_isSharedCheck_336_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_336_ == 0)
{
lean_object* v_unused_337_; lean_object* v_unused_338_; lean_object* v_unused_339_; 
v_unused_337_ = lean_ctor_get(v_c_153_, 2);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_338_);
v_unused_339_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_339_);
v___x_330_ = v_c_153_;
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
else
{
lean_dec(v_c_153_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 2, v_fst_319_);
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_fvarId_321_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_n_322_);
lean_ctor_set(v_reuseFailAlloc_335_, 2, v_fst_319_);
lean_ctor_set_uint8(v_reuseFailAlloc_335_, sizeof(void*)*3, v_check_323_);
lean_ctor_set_uint8(v_reuseFailAlloc_335_, sizeof(void*)*3 + 1, v_persistent_324_);
v___x_333_ = v_reuseFailAlloc_335_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
uint8_t v___x_334_; 
v___x_334_ = lean_unbox(v_snd_320_);
lean_dec(v_snd_320_);
v___y_161_ = v___x_334_;
v___y_162_ = v___x_333_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_340_; 
lean_dec(v_fst_319_);
v___x_340_ = lean_unbox(v_snd_320_);
lean_dec(v_snd_320_);
v___y_161_ = v___x_340_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 12:
{
lean_object* v_fst_341_; lean_object* v_snd_342_; lean_object* v_fvarId_343_; lean_object* v_n_344_; uint8_t v_check_345_; uint8_t v_persistent_346_; lean_object* v_objs_x3f_347_; lean_object* v_k_348_; size_t v___x_349_; size_t v___x_350_; uint8_t v___x_351_; 
v_fst_341_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_341_);
v_snd_342_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_342_);
lean_dec(v_a_174_);
v_fvarId_343_ = lean_ctor_get(v_c_153_, 0);
v_n_344_ = lean_ctor_get(v_c_153_, 1);
v_check_345_ = lean_ctor_get_uint8(v_c_153_, sizeof(void*)*4);
v_persistent_346_ = lean_ctor_get_uint8(v_c_153_, sizeof(void*)*4 + 1);
v_objs_x3f_347_ = lean_ctor_get(v_c_153_, 2);
v_k_348_ = lean_ctor_get(v_c_153_, 3);
v___x_349_ = lean_ptr_addr(v_k_348_);
v___x_350_ = lean_ptr_addr(v_fst_341_);
v___x_351_ = lean_usize_dec_eq(v___x_349_, v___x_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_359_; 
lean_inc(v_objs_x3f_347_);
lean_inc(v_n_344_);
lean_inc(v_fvarId_343_);
v_isSharedCheck_359_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_359_ == 0)
{
lean_object* v_unused_360_; lean_object* v_unused_361_; lean_object* v_unused_362_; lean_object* v_unused_363_; 
v_unused_360_ = lean_ctor_get(v_c_153_, 3);
lean_dec(v_unused_360_);
v_unused_361_ = lean_ctor_get(v_c_153_, 2);
lean_dec(v_unused_361_);
v_unused_362_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_363_);
v___x_353_ = v_c_153_;
v_isShared_354_ = v_isSharedCheck_359_;
goto v_resetjp_352_;
}
else
{
lean_dec(v_c_153_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_359_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_356_; 
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 3, v_fst_341_);
v___x_356_ = v___x_353_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_fvarId_343_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_n_344_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_objs_x3f_347_);
lean_ctor_set(v_reuseFailAlloc_358_, 3, v_fst_341_);
lean_ctor_set_uint8(v_reuseFailAlloc_358_, sizeof(void*)*4, v_check_345_);
lean_ctor_set_uint8(v_reuseFailAlloc_358_, sizeof(void*)*4 + 1, v_persistent_346_);
v___x_356_ = v_reuseFailAlloc_358_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
uint8_t v___x_357_; 
v___x_357_ = lean_unbox(v_snd_342_);
lean_dec(v_snd_342_);
v___y_161_ = v___x_357_;
v___y_162_ = v___x_356_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_364_; 
lean_dec(v_fst_341_);
v___x_364_ = lean_unbox(v_snd_342_);
lean_dec(v_snd_342_);
v___y_161_ = v___x_364_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 14:
{
lean_object* v_fst_365_; lean_object* v_snd_366_; lean_object* v_results_367_; lean_object* v_fn_368_; lean_object* v_args_369_; lean_object* v_k_370_; size_t v___x_371_; size_t v___x_372_; uint8_t v___x_373_; 
v_fst_365_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_365_);
v_snd_366_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_366_);
lean_dec(v_a_174_);
v_results_367_ = lean_ctor_get(v_c_153_, 0);
v_fn_368_ = lean_ctor_get(v_c_153_, 1);
v_args_369_ = lean_ctor_get(v_c_153_, 2);
v_k_370_ = lean_ctor_get(v_c_153_, 3);
v___x_371_ = lean_ptr_addr(v_k_370_);
v___x_372_ = lean_ptr_addr(v_fst_365_);
v___x_373_ = lean_usize_dec_eq(v___x_371_, v___x_372_);
if (v___x_373_ == 0)
{
lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_381_; 
lean_inc_ref(v_args_369_);
lean_inc(v_fn_368_);
lean_inc_ref(v_results_367_);
v_isSharedCheck_381_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_381_ == 0)
{
lean_object* v_unused_382_; lean_object* v_unused_383_; lean_object* v_unused_384_; lean_object* v_unused_385_; 
v_unused_382_ = lean_ctor_get(v_c_153_, 3);
lean_dec(v_unused_382_);
v_unused_383_ = lean_ctor_get(v_c_153_, 2);
lean_dec(v_unused_383_);
v_unused_384_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_384_);
v_unused_385_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_385_);
v___x_375_ = v_c_153_;
v_isShared_376_ = v_isSharedCheck_381_;
goto v_resetjp_374_;
}
else
{
lean_dec(v_c_153_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_381_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___x_378_; 
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 3, v_fst_365_);
v___x_378_ = v___x_375_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_results_367_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_fn_368_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v_args_369_);
lean_ctor_set(v_reuseFailAlloc_380_, 3, v_fst_365_);
v___x_378_ = v_reuseFailAlloc_380_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
uint8_t v___x_379_; 
v___x_379_ = lean_unbox(v_snd_366_);
lean_dec(v_snd_366_);
v___y_161_ = v___x_379_;
v___y_162_ = v___x_378_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_386_; 
lean_dec(v_fst_365_);
v___x_386_ = lean_unbox(v_snd_366_);
lean_dec(v_snd_366_);
v___y_161_ = v___x_386_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
case 13:
{
lean_object* v_fst_387_; lean_object* v_snd_388_; lean_object* v_fvarId_389_; lean_object* v_k_390_; size_t v___x_391_; size_t v___x_392_; uint8_t v___x_393_; 
v_fst_387_ = lean_ctor_get(v_a_174_, 0);
lean_inc(v_fst_387_);
v_snd_388_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_388_);
lean_dec(v_a_174_);
v_fvarId_389_ = lean_ctor_get(v_c_153_, 0);
v_k_390_ = lean_ctor_get(v_c_153_, 1);
v___x_391_ = lean_ptr_addr(v_k_390_);
v___x_392_ = lean_ptr_addr(v_fst_387_);
v___x_393_ = lean_usize_dec_eq(v___x_391_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_401_; 
lean_inc(v_fvarId_389_);
v_isSharedCheck_401_ = !lean_is_exclusive(v_c_153_);
if (v_isSharedCheck_401_ == 0)
{
lean_object* v_unused_402_; lean_object* v_unused_403_; 
v_unused_402_ = lean_ctor_get(v_c_153_, 1);
lean_dec(v_unused_402_);
v_unused_403_ = lean_ctor_get(v_c_153_, 0);
lean_dec(v_unused_403_);
v___x_395_ = v_c_153_;
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
else
{
lean_dec(v_c_153_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_398_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 1, v_fst_387_);
v___x_398_ = v___x_395_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v_fvarId_389_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v_fst_387_);
v___x_398_ = v_reuseFailAlloc_400_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
uint8_t v___x_399_; 
v___x_399_ = lean_unbox(v_snd_388_);
lean_dec(v_snd_388_);
v___y_161_ = v___x_399_;
v___y_162_ = v___x_398_;
goto v___jp_160_;
}
}
}
else
{
uint8_t v___x_404_; 
lean_dec(v_fst_387_);
v___x_404_ = lean_unbox(v_snd_388_);
lean_dec(v_snd_388_);
v___y_161_ = v___x_404_;
v___y_162_ = v_c_153_;
goto v___jp_160_;
}
}
default: 
{
lean_object* v_snd_405_; lean_object* v___x_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
lean_dec_ref(v_c_153_);
v_snd_405_ = lean_ctor_get(v_a_174_, 1);
lean_inc(v_snd_405_);
lean_dec(v_a_174_);
v___x_406_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__3);
v___x_407_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0(v___x_406_);
v___x_408_ = lean_unbox(v_snd_405_);
lean_dec(v_snd_405_);
v___y_161_ = v___x_408_;
v___y_162_ = v___x_407_;
goto v___jp_160_;
}
}
}
else
{
lean_dec_ref(v_c_153_);
return v___x_173_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(lean_object* v_info_612_, lean_object* v_w_613_, size_t v_sz_614_, size_t v_i_615_, lean_object* v_bs_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
uint8_t v___x_623_; 
v___x_623_ = lean_usize_dec_lt(v_i_615_, v_sz_614_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; 
lean_dec(v_w_613_);
v___x_624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_624_, 0, v_bs_616_);
return v___x_624_;
}
else
{
lean_object* v_v_625_; lean_object* v___x_626_; lean_object* v_bs_x27_627_; lean_object* v___y_629_; 
v_v_625_ = lean_array_uget(v_bs_616_, v_i_615_);
v___x_626_ = lean_unsigned_to_nat(0u);
v_bs_x27_627_ = lean_array_uset(v_bs_616_, v_i_615_, v___x_626_);
switch(lean_obj_tag(v_v_625_))
{
case 0:
{
lean_object* v_code_654_; 
v_code_654_ = lean_ctor_get(v_v_625_, 2);
lean_inc_ref(v_code_654_);
v___y_629_ = v_code_654_;
goto v___jp_628_;
}
case 1:
{
lean_object* v_code_655_; 
v_code_655_ = lean_ctor_get(v_v_625_, 1);
lean_inc_ref(v_code_655_);
v___y_629_ = v_code_655_;
goto v___jp_628_;
}
case 2:
{
lean_object* v_code_656_; 
v_code_656_ = lean_ctor_get(v_v_625_, 0);
lean_inc_ref(v_code_656_);
v___y_629_ = v_code_656_;
goto v___jp_628_;
}
default: LEAN_UNREACHABLE();
}
v___jp_628_:
{
lean_object* v___x_630_; 
lean_inc(v_w_613_);
v___x_630_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_612_, v_w_613_, v___y_629_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
if (lean_ptr_tag(v___x_630_) == 0)
{
lean_object* v_a_631_; lean_object* v_fst_632_; lean_object* v_snd_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_645_; 
v_a_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc(v_a_631_);
lean_dec_ref_known(v___x_630_, 1);
v_fst_632_ = lean_ctor_get(v_a_631_, 0);
v_snd_633_ = lean_ctor_get(v_a_631_, 1);
v_isSharedCheck_645_ = !lean_is_exclusive(v_a_631_);
if (v_isSharedCheck_645_ == 0)
{
v___x_635_ = v_a_631_;
v_isShared_636_ = v_isSharedCheck_645_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_snd_633_);
lean_inc(v_fst_632_);
lean_dec(v_a_631_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_645_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_639_; 
v___x_637_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_625_, v_fst_632_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_637_);
v___x_639_ = v___x_635_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v___x_637_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v_snd_633_);
v___x_639_ = v_reuseFailAlloc_644_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
size_t v___x_640_; size_t v___x_641_; lean_object* v___x_642_; 
v___x_640_ = ((size_t)1ULL);
v___x_641_ = lean_usize_add(v_i_615_, v___x_640_);
v___x_642_ = lean_array_uset(v_bs_x27_627_, v_i_615_, v___x_639_);
v_i_615_ = v___x_641_;
v_bs_616_ = v___x_642_;
goto _start;
}
}
}
else
{
lean_object* v_a_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_653_; 
lean_dec_ref(v_bs_x27_627_);
lean_dec(v_v_625_);
lean_dec(v_w_613_);
v_a_646_ = lean_ctor_get(v___x_630_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_630_);
if (v_isSharedCheck_653_ == 0)
{
v___x_648_ = v___x_630_;
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_a_646_);
lean_dec(v___x_630_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_651_; 
if (v_isShared_649_ == 0)
{
v___x_651_ = v___x_648_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_a_646_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1___boxed(lean_object* v_info_657_, lean_object* v_w_658_, lean_object* v_sz_659_, lean_object* v_i_660_, lean_object* v_bs_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
size_t v_sz_boxed_668_; size_t v_i_boxed_669_; lean_object* v_res_670_; 
v_sz_boxed_668_ = lean_unbox_usize(v_sz_659_);
lean_dec(v_sz_659_);
v_i_boxed_669_ = lean_unbox_usize(v_i_660_);
lean_dec(v_i_660_);
v_res_670_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__1(v_info_657_, v_w_658_, v_sz_boxed_668_, v_i_boxed_669_, v_bs_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_);
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec_ref(v___y_662_);
lean_dec_ref(v_info_657_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___boxed(lean_object* v_info_671_, lean_object* v_w_672_, lean_object* v_c_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_671_, v_w_672_, v_c_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_);
lean_dec(v_a_678_);
lean_dec_ref(v_a_677_);
lean_dec(v_a_676_);
lean_dec_ref(v_a_675_);
lean_dec_ref(v_a_674_);
lean_dec_ref(v_info_671_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(lean_object* v___y_681_){
_start:
{
lean_object* v___x_683_; lean_object* v_ngen_684_; lean_object* v_namePrefix_685_; lean_object* v_idx_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_716_; 
v___x_683_ = lean_st_ref_get(v___y_681_);
v_ngen_684_ = lean_ctor_get(v___x_683_, 2);
lean_inc_ref(v_ngen_684_);
lean_dec(v___x_683_);
v_namePrefix_685_ = lean_ctor_get(v_ngen_684_, 0);
v_idx_686_ = lean_ctor_get(v_ngen_684_, 1);
v_isSharedCheck_716_ = !lean_is_exclusive(v_ngen_684_);
if (v_isSharedCheck_716_ == 0)
{
v___x_688_ = v_ngen_684_;
v_isShared_689_ = v_isSharedCheck_716_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_idx_686_);
lean_inc(v_namePrefix_685_);
lean_dec(v_ngen_684_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_716_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v_r_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_694_; 
lean_inc(v_idx_686_);
lean_inc(v_namePrefix_685_);
v_r_690_ = l_Lean_Name_num___override(v_namePrefix_685_, v_idx_686_);
v___x_691_ = lean_unsigned_to_nat(1u);
v___x_692_ = lean_nat_add(v_idx_686_, v___x_691_);
lean_dec(v_idx_686_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 1, v___x_692_);
v___x_694_ = v___x_688_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_namePrefix_685_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v___x_692_);
v___x_694_ = v_reuseFailAlloc_715_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_695_; lean_object* v_env_696_; lean_object* v_nextMacroScope_697_; lean_object* v_auxDeclNGen_698_; lean_object* v_traceState_699_; lean_object* v_cache_700_; lean_object* v_recordedDeps_701_; lean_object* v_messages_702_; lean_object* v_infoState_703_; lean_object* v_snapshotTasks_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_713_; 
v___x_695_ = lean_st_ref_take(v___y_681_);
v_env_696_ = lean_ctor_get(v___x_695_, 0);
v_nextMacroScope_697_ = lean_ctor_get(v___x_695_, 1);
v_auxDeclNGen_698_ = lean_ctor_get(v___x_695_, 3);
v_traceState_699_ = lean_ctor_get(v___x_695_, 4);
v_cache_700_ = lean_ctor_get(v___x_695_, 5);
v_recordedDeps_701_ = lean_ctor_get(v___x_695_, 6);
v_messages_702_ = lean_ctor_get(v___x_695_, 7);
v_infoState_703_ = lean_ctor_get(v___x_695_, 8);
v_snapshotTasks_704_ = lean_ctor_get(v___x_695_, 9);
v_isSharedCheck_713_ = !lean_is_exclusive(v___x_695_);
if (v_isSharedCheck_713_ == 0)
{
lean_object* v_unused_714_; 
v_unused_714_ = lean_ctor_get(v___x_695_, 2);
lean_dec(v_unused_714_);
v___x_706_ = v___x_695_;
v_isShared_707_ = v_isSharedCheck_713_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_snapshotTasks_704_);
lean_inc(v_infoState_703_);
lean_inc(v_messages_702_);
lean_inc(v_recordedDeps_701_);
lean_inc(v_cache_700_);
lean_inc(v_traceState_699_);
lean_inc(v_auxDeclNGen_698_);
lean_inc(v_nextMacroScope_697_);
lean_inc(v_env_696_);
lean_dec(v___x_695_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_713_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_709_; 
if (v_isShared_707_ == 0)
{
lean_ctor_set(v___x_706_, 2, v___x_694_);
v___x_709_ = v___x_706_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_env_696_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_nextMacroScope_697_);
lean_ctor_set(v_reuseFailAlloc_712_, 2, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_712_, 3, v_auxDeclNGen_698_);
lean_ctor_set(v_reuseFailAlloc_712_, 4, v_traceState_699_);
lean_ctor_set(v_reuseFailAlloc_712_, 5, v_cache_700_);
lean_ctor_set(v_reuseFailAlloc_712_, 6, v_recordedDeps_701_);
lean_ctor_set(v_reuseFailAlloc_712_, 7, v_messages_702_);
lean_ctor_set(v_reuseFailAlloc_712_, 8, v_infoState_703_);
lean_ctor_set(v_reuseFailAlloc_712_, 9, v_snapshotTasks_704_);
v___x_709_ = v_reuseFailAlloc_712_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = lean_st_ref_put(v___y_681_, v___x_709_);
v___x_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_711_, 0, v_r_690_);
return v___x_711_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg___boxed(lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_717_);
lean_dec(v___y_717_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_){
_start:
{
lean_object* v___x_726_; lean_object* v_a_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_734_; 
v___x_726_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_724_);
v_a_727_ = lean_ctor_get(v___x_726_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_726_);
if (v_isSharedCheck_734_ == 0)
{
v___x_729_ = v___x_726_;
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_a_727_);
lean_dec(v___x_726_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_734_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_732_; 
if (v_isShared_730_ == 0)
{
v___x_732_ = v___x_729_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_a_727_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0___boxed(lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_);
lean_dec(v___y_739_);
lean_dec_ref(v___y_738_);
lean_dec(v___y_737_);
lean_dec_ref(v___y_736_);
lean_dec_ref(v___y_735_);
return v_res_741_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4(void){
_start:
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_748_ = lean_box(0);
v___x_749_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__3));
v___x_750_ = l_Lean_Expr_const___override(v___x_749_, v___x_748_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(lean_object* v_x_751_, lean_object* v_info_752_, lean_object* v_c_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0(v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_);
if (lean_ptr_tag(v___x_760_) == 0)
{
lean_object* v_a_761_; lean_object* v___x_762_; 
v_a_761_ = lean_ctor_get(v___x_760_, 0);
lean_inc_n(v_a_761_, 2);
lean_dec_ref_known(v___x_760_, 1);
v___x_762_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go(v_info_752_, v_a_761_, v_c_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_);
if (lean_ptr_tag(v___x_762_) == 0)
{
lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_817_; 
v_a_763_ = lean_ctor_get(v___x_762_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_762_);
if (v_isSharedCheck_817_ == 0)
{
v___x_765_ = v___x_762_;
v_isShared_766_ = v_isSharedCheck_817_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_dec(v___x_762_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_817_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v_snd_767_; uint8_t v___x_768_; 
v_snd_767_ = lean_ctor_get(v_a_763_, 1);
v___x_768_ = lean_unbox(v_snd_767_);
if (v___x_768_ == 0)
{
lean_object* v_fst_769_; lean_object* v___x_771_; 
lean_dec(v_a_761_);
lean_dec(v_x_751_);
v_fst_769_ = lean_ctor_get(v_a_763_, 0);
lean_inc(v_fst_769_);
lean_dec(v_a_763_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v_fst_769_);
v___x_771_ = v___x_765_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_fst_769_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
else
{
lean_object* v_fst_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_815_; 
lean_del_object(v___x_765_);
v_fst_773_ = lean_ctor_get(v_a_763_, 0);
v_isSharedCheck_815_ = !lean_is_exclusive(v_a_763_);
if (v_isSharedCheck_815_ == 0)
{
lean_object* v_unused_816_; 
v_unused_816_ = lean_ctor_get(v_a_763_, 1);
lean_dec(v_unused_816_);
v___x_775_ = v_a_763_;
v_isShared_776_ = v_isSharedCheck_815_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_fst_773_);
lean_dec(v_a_763_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_815_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__1));
v___x_778_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_777_, v_a_756_);
if (lean_ptr_tag(v___x_778_) == 0)
{
lean_object* v_a_779_; lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_806_; 
v_a_779_ = lean_ctor_get(v___x_778_, 0);
v_isSharedCheck_806_ = !lean_is_exclusive(v___x_778_);
if (v_isSharedCheck_806_ == 0)
{
v___x_781_ = v___x_778_;
v_isShared_782_ = v_isSharedCheck_806_;
goto v_resetjp_780_;
}
else
{
lean_inc(v_a_779_);
lean_dec(v___x_778_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_806_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v_size_783_; uint8_t v___x_784_; lean_object* v___x_785_; lean_object* v___x_787_; 
v_size_783_ = lean_ctor_get(v_info_752_, 2);
v___x_784_ = 1;
v___x_785_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___closed__4);
lean_inc(v_size_783_);
if (v_isShared_776_ == 0)
{
lean_ctor_set_tag(v___x_775_, 11);
lean_ctor_set(v___x_775_, 1, v_x_751_);
lean_ctor_set(v___x_775_, 0, v_size_783_);
v___x_787_ = v___x_775_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_size_783_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_x_751_);
v___x_787_ = v_reuseFailAlloc_805_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v_lctx_790_; lean_object* v_nextIdx_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_804_; 
v___x_788_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_788_, 0, v_a_761_);
lean_ctor_set(v___x_788_, 1, v_a_779_);
lean_ctor_set(v___x_788_, 2, v___x_785_);
lean_ctor_set(v___x_788_, 3, v___x_787_);
v___x_789_ = lean_st_ref_take(v_a_756_);
v_lctx_790_ = lean_ctor_get(v___x_789_, 0);
v_nextIdx_791_ = lean_ctor_get(v___x_789_, 1);
v_isSharedCheck_804_ = !lean_is_exclusive(v___x_789_);
if (v_isSharedCheck_804_ == 0)
{
v___x_793_ = v___x_789_;
v_isShared_794_ = v_isSharedCheck_804_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_nextIdx_791_);
lean_inc(v_lctx_790_);
lean_dec(v___x_789_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_804_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_795_; lean_object* v___x_797_; 
lean_inc_ref(v___x_788_);
v___x_795_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_784_, v_lctx_790_, v___x_788_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 0, v___x_795_);
v___x_797_ = v___x_793_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v_nextIdx_791_);
v___x_797_ = v_reuseFailAlloc_803_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_801_; 
v___x_798_ = lean_st_ref_put(v_a_756_, v___x_797_);
v___x_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_799_, 0, v___x_788_);
lean_ctor_set(v___x_799_, 1, v_fst_773_);
if (v_isShared_782_ == 0)
{
lean_ctor_set(v___x_781_, 0, v___x_799_);
v___x_801_ = v___x_781_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_799_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
}
}
}
else
{
lean_object* v_a_807_; lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_814_; 
lean_del_object(v___x_775_);
lean_dec(v_fst_773_);
lean_dec(v_a_761_);
lean_dec(v_x_751_);
v_a_807_ = lean_ctor_get(v___x_778_, 0);
v_isSharedCheck_814_ = !lean_is_exclusive(v___x_778_);
if (v_isSharedCheck_814_ == 0)
{
v___x_809_ = v___x_778_;
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
else
{
lean_inc(v_a_807_);
lean_dec(v___x_778_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
lean_object* v___x_812_; 
if (v_isShared_810_ == 0)
{
v___x_812_ = v___x_809_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_a_807_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
return v___x_812_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_825_; 
lean_dec(v_a_761_);
lean_dec(v_x_751_);
v_a_818_ = lean_ctor_get(v___x_762_, 0);
v_isSharedCheck_825_ = !lean_is_exclusive(v___x_762_);
if (v_isSharedCheck_825_ == 0)
{
v___x_820_ = v___x_762_;
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_a_818_);
lean_dec(v___x_762_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v___x_823_; 
if (v_isShared_821_ == 0)
{
v___x_823_ = v___x_820_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v_a_818_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
}
}
else
{
lean_object* v_a_826_; lean_object* v___x_828_; uint8_t v_isShared_829_; uint8_t v_isSharedCheck_833_; 
lean_dec_ref(v_c_753_);
lean_dec(v_x_751_);
v_a_826_ = lean_ctor_get(v___x_760_, 0);
v_isSharedCheck_833_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_833_ == 0)
{
v___x_828_ = v___x_760_;
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
else
{
lean_inc(v_a_826_);
lean_dec(v___x_760_);
v___x_828_ = lean_box(0);
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
v_resetjp_827_:
{
lean_object* v___x_831_; 
if (v_isShared_829_ == 0)
{
v___x_831_ = v___x_828_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_a_826_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S___boxed(lean_object* v_x_834_, lean_object* v_info_835_, lean_object* v_c_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_834_, v_info_835_, v_c_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_);
lean_dec(v_a_841_);
lean_dec_ref(v_a_840_);
lean_dec(v_a_839_);
lean_dec_ref(v_a_838_);
lean_dec_ref(v_a_837_);
lean_dec_ref(v_info_835_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___redArg(v___y_848_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0___boxed(lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_spec__0_spec__0(v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec_ref(v___y_851_);
return v_res_857_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(lean_object* v_x_858_, lean_object* v_as_859_, size_t v_i_860_, size_t v_stop_861_){
_start:
{
uint8_t v___x_862_; 
v___x_862_ = lean_usize_dec_eq(v_i_860_, v_stop_861_);
if (v___x_862_ == 0)
{
lean_object* v___x_863_; uint8_t v___x_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_863_ = lean_array_uget_borrowed(v_as_859_, v_i_860_);
v___x_864_ = 1;
lean_inc(v_x_858_);
v___x_865_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_858_);
v___x_866_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn(v___x_864_, v___x_863_, v___x_865_);
lean_dec(v___x_865_);
if (v___x_866_ == 0)
{
size_t v___x_867_; size_t v___x_868_; 
v___x_867_ = ((size_t)1ULL);
v___x_868_ = lean_usize_add(v_i_860_, v___x_867_);
v_i_860_ = v___x_868_;
goto _start;
}
else
{
lean_dec(v_x_858_);
return v___x_866_;
}
}
else
{
uint8_t v___x_870_; 
lean_dec(v_x_858_);
v___x_870_ = 0;
return v___x_870_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0___boxed(lean_object* v_x_871_, lean_object* v_as_872_, lean_object* v_i_873_, lean_object* v_stop_874_){
_start:
{
size_t v_i_boxed_875_; size_t v_stop_boxed_876_; uint8_t v_res_877_; lean_object* v_r_878_; 
v_i_boxed_875_ = lean_unbox_usize(v_i_873_);
lean_dec(v_i_873_);
v_stop_boxed_876_ = lean_unbox_usize(v_stop_874_);
lean_dec(v_stop_874_);
v_res_877_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_871_, v_as_872_, v_i_boxed_875_, v_stop_boxed_876_);
lean_dec_ref(v_as_872_);
v_r_878_ = lean_box(v_res_877_);
return v_r_878_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(lean_object* v_instr_879_, lean_object* v_x_880_){
_start:
{
if (lean_ptr_tag(v_instr_879_) == 0)
{
lean_object* v_decl_881_; lean_object* v_value_882_; 
v_decl_881_ = lean_ctor_get(v_instr_879_, 0);
v_value_882_ = lean_ctor_get(v_decl_881_, 3);
switch(lean_obj_tag(v_value_882_))
{
case 5:
{
lean_object* v_args_883_; lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; 
v_args_883_ = lean_ctor_get(v_value_882_, 1);
v___x_884_ = lean_unsigned_to_nat(0u);
v___x_885_ = lean_array_get_size(v_args_883_);
v___x_886_ = lean_nat_dec_lt(v___x_884_, v___x_885_);
if (v___x_886_ == 0)
{
lean_dec(v_x_880_);
return v___x_886_;
}
else
{
if (v___x_886_ == 0)
{
lean_dec(v_x_880_);
return v___x_886_;
}
else
{
size_t v___x_887_; size_t v___x_888_; uint8_t v___x_889_; 
v___x_887_ = ((size_t)0ULL);
v___x_888_ = lean_usize_of_nat(v___x_885_);
v___x_889_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_880_, v_args_883_, v___x_887_, v___x_888_);
return v___x_889_;
}
}
}
case 12:
{
lean_object* v_args_890_; lean_object* v___x_891_; lean_object* v___x_892_; uint8_t v___x_893_; 
v_args_890_ = lean_ctor_get(v_value_882_, 2);
v___x_891_ = lean_unsigned_to_nat(0u);
v___x_892_ = lean_array_get_size(v_args_890_);
v___x_893_ = lean_nat_dec_lt(v___x_891_, v___x_892_);
if (v___x_893_ == 0)
{
lean_dec(v_x_880_);
return v___x_893_;
}
else
{
if (v___x_893_ == 0)
{
lean_dec(v_x_880_);
return v___x_893_;
}
else
{
size_t v___x_894_; size_t v___x_895_; uint8_t v___x_896_; 
v___x_894_ = ((size_t)0ULL);
v___x_895_ = lean_usize_of_nat(v___x_892_);
v___x_896_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_880_, v_args_890_, v___x_894_, v___x_895_);
return v___x_896_;
}
}
}
default: 
{
uint8_t v___x_897_; 
lean_dec(v_x_880_);
v___x_897_ = 0;
return v___x_897_;
}
}
}
else
{
uint8_t v___x_898_; 
lean_dec(v_x_880_);
v___x_898_ = 0;
return v___x_898_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing___boxed(lean_object* v_instr_899_, lean_object* v_x_900_){
_start:
{
uint8_t v_res_901_; lean_object* v_r_902_; 
v_res_901_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_899_, v_x_900_);
lean_dec_ref(v_instr_899_);
v_r_902_ = lean_box(v_res_901_);
return v_r_902_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl(uint8_t v_x_903_){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = lean_box(v_x_903_);
v___x_905_ = lean_obj_tag_nat(v___x_904_);
lean_dec(v___x_904_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl___boxed(lean_object* v_x_906_){
_start:
{
uint8_t v_x_4__boxed_907_; lean_object* v_res_908_; 
v_x_4__boxed_907_ = lean_unbox(v_x_906_);
v_res_908_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorIdx___impl(v_x_4__boxed_907_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg(lean_object* v_k_909_){
_start:
{
lean_inc(v_k_909_);
return v_k_909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg___boxed(lean_object* v_k_910_){
_start:
{
lean_object* v_res_911_; 
v_res_911_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___redArg(v_k_910_);
lean_dec(v_k_910_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim(lean_object* v_motive_912_, lean_object* v_ctorIdx_913_, uint8_t v_t_914_, lean_object* v_h_915_, lean_object* v_k_916_){
_start:
{
lean_inc(v_k_916_);
return v_k_916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim___boxed(lean_object* v_motive_917_, lean_object* v_ctorIdx_918_, lean_object* v_t_919_, lean_object* v_h_920_, lean_object* v_k_921_){
_start:
{
uint8_t v_t_boxed_922_; lean_object* v_res_923_; 
v_t_boxed_922_ = lean_unbox(v_t_919_);
v_res_923_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ctorElim(v_motive_917_, v_ctorIdx_918_, v_t_boxed_922_, v_h_920_, v_k_921_);
lean_dec(v_k_921_);
lean_dec(v_ctorIdx_918_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg(lean_object* v_ownedArg_924_){
_start:
{
lean_inc(v_ownedArg_924_);
return v_ownedArg_924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg___boxed(lean_object* v_ownedArg_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___redArg(v_ownedArg_925_);
lean_dec(v_ownedArg_925_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim(lean_object* v_motive_927_, uint8_t v_t_928_, lean_object* v_h_929_, lean_object* v_ownedArg_930_){
_start:
{
lean_inc(v_ownedArg_930_);
return v_ownedArg_930_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim___boxed(lean_object* v_motive_931_, lean_object* v_t_932_, lean_object* v_h_933_, lean_object* v_ownedArg_934_){
_start:
{
uint8_t v_t_boxed_935_; lean_object* v_res_936_; 
v_t_boxed_935_ = lean_unbox(v_t_932_);
v_res_936_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_ownedArg_elim(v_motive_931_, v_t_boxed_935_, v_h_933_, v_ownedArg_934_);
lean_dec(v_ownedArg_934_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg(lean_object* v_other_937_){
_start:
{
lean_inc(v_other_937_);
return v_other_937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg___boxed(lean_object* v_other_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___redArg(v_other_938_);
lean_dec(v_other_938_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim(lean_object* v_motive_940_, uint8_t v_t_941_, lean_object* v_h_942_, lean_object* v_other_943_){
_start:
{
lean_inc(v_other_943_);
return v_other_943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim___boxed(lean_object* v_motive_944_, lean_object* v_t_945_, lean_object* v_h_946_, lean_object* v_other_947_){
_start:
{
uint8_t v_t_boxed_948_; lean_object* v_res_949_; 
v_t_boxed_948_ = lean_unbox(v_t_945_);
v_res_949_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_other_elim(v_motive_944_, v_t_boxed_948_, v_h_946_, v_other_947_);
lean_dec(v_other_947_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg(lean_object* v_none_950_){
_start:
{
lean_inc(v_none_950_);
return v_none_950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg___boxed(lean_object* v_none_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___redArg(v_none_951_);
lean_dec(v_none_951_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim(lean_object* v_motive_953_, uint8_t v_t_954_, lean_object* v_h_955_, lean_object* v_none_956_){
_start:
{
lean_inc(v_none_956_);
return v_none_956_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim___boxed(lean_object* v_motive_957_, lean_object* v_t_958_, lean_object* v_h_959_, lean_object* v_none_960_){
_start:
{
uint8_t v_t_boxed_961_; lean_object* v_res_962_; 
v_t_boxed_961_ = lean_unbox(v_t_958_);
v_res_962_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_UseClassification_none_elim(v_motive_957_, v_t_boxed_961_, v_h_959_, v_none_960_);
lean_dec(v_none_960_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(lean_object* v_x_963_, lean_object* v_as_964_, size_t v_sz_965_, size_t v_i_966_, lean_object* v_b_967_){
_start:
{
lean_object* v_a_970_; uint8_t v___x_974_; 
v___x_974_ = lean_usize_dec_lt(v_i_966_, v_sz_965_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; 
v___x_975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_975_, 0, v_b_967_);
return v___x_975_;
}
else
{
lean_object* v_snd_976_; lean_object* v_fst_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_1021_; 
v_snd_976_ = lean_ctor_get(v_b_967_, 1);
v_fst_977_ = lean_ctor_get(v_b_967_, 0);
v_isSharedCheck_1021_ = !lean_is_exclusive(v_b_967_);
if (v_isSharedCheck_1021_ == 0)
{
v___x_979_ = v_b_967_;
v_isShared_980_ = v_isSharedCheck_1021_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_snd_976_);
lean_inc(v_fst_977_);
lean_dec(v_b_967_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_1021_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v_array_981_; lean_object* v_start_982_; lean_object* v_stop_983_; uint8_t v___x_984_; 
v_array_981_ = lean_ctor_get(v_snd_976_, 0);
v_start_982_ = lean_ctor_get(v_snd_976_, 1);
v_stop_983_ = lean_ctor_get(v_snd_976_, 2);
v___x_984_ = lean_nat_dec_lt(v_start_982_, v_stop_983_);
if (v___x_984_ == 0)
{
lean_object* v___x_986_; 
if (v_isShared_980_ == 0)
{
v___x_986_ = v___x_979_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_fst_977_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v_snd_976_);
v___x_986_ = v_reuseFailAlloc_988_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v___x_987_; 
v___x_987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
return v___x_987_;
}
}
else
{
lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_1017_; 
lean_inc(v_stop_983_);
lean_inc(v_start_982_);
lean_inc_ref(v_array_981_);
v_isSharedCheck_1017_ = !lean_is_exclusive(v_snd_976_);
if (v_isSharedCheck_1017_ == 0)
{
lean_object* v_unused_1018_; lean_object* v_unused_1019_; lean_object* v_unused_1020_; 
v_unused_1018_ = lean_ctor_get(v_snd_976_, 2);
lean_dec(v_unused_1018_);
v_unused_1019_ = lean_ctor_get(v_snd_976_, 1);
lean_dec(v_unused_1019_);
v_unused_1020_ = lean_ctor_get(v_snd_976_, 0);
lean_dec(v_unused_1020_);
v___x_990_ = v_snd_976_;
v_isShared_991_ = v_isSharedCheck_1017_;
goto v_resetjp_989_;
}
else
{
lean_dec(v_snd_976_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_1017_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v_a_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_997_; 
v_a_992_ = lean_array_uget_borrowed(v_as_964_, v_i_966_);
v___x_993_ = lean_array_fget(v_array_981_, v_start_982_);
v___x_994_ = lean_unsigned_to_nat(1u);
v___x_995_ = lean_nat_add(v_start_982_, v___x_994_);
lean_dec(v_start_982_);
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 1, v___x_995_);
v___x_997_ = v___x_990_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_array_981_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1016_, 2, v_stop_983_);
v___x_997_ = v_reuseFailAlloc_1016_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
uint8_t v___y_999_; 
if (lean_obj_tag(v_a_992_) == 1)
{
lean_object* v_fvarId_1004_; uint8_t v___x_1005_; 
v_fvarId_1004_ = lean_ctor_get(v_a_992_, 0);
v___x_1005_ = l_Lean_instBEqFVarId_beq(v_fvarId_1004_, v_x_963_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
lean_dec(v___x_993_);
lean_del_object(v___x_979_);
v___x_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1006_, 0, v_fst_977_);
lean_ctor_set(v___x_1006_, 1, v___x_997_);
v_a_970_ = v___x_1006_;
goto v___jp_969_;
}
else
{
uint8_t v___x_1007_; 
v___x_1007_ = lean_unbox(v_fst_977_);
switch(v___x_1007_)
{
case 0:
{
uint8_t v_borrow_1008_; 
v_borrow_1008_ = lean_ctor_get_uint8(v___x_993_, sizeof(void*)*3);
lean_dec(v___x_993_);
if (v_borrow_1008_ == 0)
{
uint8_t v___x_1009_; 
v___x_1009_ = lean_unbox(v_fst_977_);
lean_dec(v_fst_977_);
v___y_999_ = v___x_1009_;
goto v___jp_998_;
}
else
{
uint8_t v___x_1010_; 
lean_dec(v_fst_977_);
v___x_1010_ = 1;
v___y_999_ = v___x_1010_;
goto v___jp_998_;
}
}
case 1:
{
uint8_t v___x_1011_; 
lean_dec(v___x_993_);
v___x_1011_ = lean_unbox(v_fst_977_);
lean_dec(v_fst_977_);
v___y_999_ = v___x_1011_;
goto v___jp_998_;
}
case 2:
{
uint8_t v_borrow_1012_; 
lean_dec(v_fst_977_);
v_borrow_1012_ = lean_ctor_get_uint8(v___x_993_, sizeof(void*)*3);
lean_dec(v___x_993_);
if (v_borrow_1012_ == 0)
{
uint8_t v___x_1013_; 
v___x_1013_ = 0;
v___y_999_ = v___x_1013_;
goto v___jp_998_;
}
else
{
uint8_t v___x_1014_; 
v___x_1014_ = 1;
v___y_999_ = v___x_1014_;
goto v___jp_998_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_1015_; 
lean_dec(v___x_993_);
lean_del_object(v___x_979_);
v___x_1015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1015_, 0, v_fst_977_);
lean_ctor_set(v___x_1015_, 1, v___x_997_);
v_a_970_ = v___x_1015_;
goto v___jp_969_;
}
v___jp_998_:
{
lean_object* v___x_1000_; lean_object* v___x_1002_; 
v___x_1000_ = lean_box(v___y_999_);
if (v_isShared_980_ == 0)
{
lean_ctor_set(v___x_979_, 1, v___x_997_);
lean_ctor_set(v___x_979_, 0, v___x_1000_);
v___x_1002_ = v___x_979_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_1000_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v___x_997_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
v_a_970_ = v___x_1002_;
goto v___jp_969_;
}
}
}
}
}
}
}
v___jp_969_:
{
size_t v___x_971_; size_t v___x_972_; 
v___x_971_ = ((size_t)1ULL);
v___x_972_ = lean_usize_add(v_i_966_, v___x_971_);
v_i_966_ = v___x_972_;
v_b_967_ = v_a_970_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg___boxed(lean_object* v_x_1022_, lean_object* v_as_1023_, lean_object* v_sz_1024_, lean_object* v_i_1025_, lean_object* v_b_1026_, lean_object* v___y_1027_){
_start:
{
size_t v_sz_boxed_1028_; size_t v_i_boxed_1029_; lean_object* v_res_1030_; 
v_sz_boxed_1028_ = lean_unbox_usize(v_sz_1024_);
lean_dec(v_sz_1024_);
v_i_boxed_1029_ = lean_unbox_usize(v_i_1025_);
lean_dec(v_i_1025_);
v_res_1030_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1022_, v_as_1023_, v_sz_boxed_1028_, v_i_boxed_1029_, v_b_1026_);
lean_dec_ref(v_as_1023_);
lean_dec(v_x_1022_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(lean_object* v_instr_1031_, lean_object* v_x_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
switch(lean_ptr_tag(v_instr_1031_))
{
case 0:
{
lean_object* v_decl_1049_; lean_object* v_value_1050_; 
v_decl_1049_ = lean_ctor_get(v_instr_1031_, 0);
v_value_1050_ = lean_ctor_get(v_decl_1049_, 3);
lean_inc(v_value_1050_);
switch(lean_obj_tag(v_value_1050_))
{
case 9:
{
lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1115_; 
v_isSharedCheck_1115_ = !lean_is_exclusive(v_instr_1031_);
if (v_isSharedCheck_1115_ == 0)
{
lean_object* v_unused_1116_; 
v_unused_1116_ = lean_ctor_get(v_instr_1031_, 0);
lean_dec(v_unused_1116_);
v___x_1052_ = v_instr_1031_;
v_isShared_1053_ = v_isSharedCheck_1115_;
goto v_resetjp_1051_;
}
else
{
lean_dec(v_instr_1031_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1115_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v_fn_1054_; lean_object* v_args_1055_; lean_object* v___x_1056_; 
v_fn_1054_ = lean_ctor_get(v_value_1050_, 0);
lean_inc(v_fn_1054_);
v_args_1055_ = lean_ctor_get(v_value_1050_, 1);
lean_inc_ref(v_args_1055_);
lean_dec_ref_known(v_value_1050_, 2);
v___x_1056_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1054_, v_a_1037_);
if (lean_ptr_tag(v___x_1056_) == 0)
{
lean_object* v_a_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1106_; 
v_a_1057_ = lean_ctor_get(v___x_1056_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1056_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1059_ = v___x_1056_;
v_isShared_1060_ = v_isSharedCheck_1106_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_a_1057_);
lean_dec(v___x_1056_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1106_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
if (lean_obj_tag(v_a_1057_) == 1)
{
lean_object* v_val_1067_; lean_object* v_params_1068_; uint8_t v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; size_t v_sz_1075_; size_t v___x_1076_; lean_object* v___x_1077_; 
lean_del_object(v___x_1059_);
lean_del_object(v___x_1052_);
v_val_1067_ = lean_ctor_get(v_a_1057_, 0);
lean_inc(v_val_1067_);
lean_dec_ref_known(v_a_1057_, 1);
v_params_1068_ = lean_ctor_get(v_val_1067_, 3);
lean_inc_ref(v_params_1068_);
lean_dec(v_val_1067_);
v___x_1069_ = 2;
v___x_1070_ = lean_unsigned_to_nat(0u);
v___x_1071_ = lean_array_get_size(v_params_1068_);
v___x_1072_ = l_Array_toSubarray___redArg(v_params_1068_, v___x_1070_, v___x_1071_);
v___x_1073_ = lean_box(v___x_1069_);
v___x_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
lean_ctor_set(v___x_1074_, 1, v___x_1072_);
v_sz_1075_ = lean_array_size(v_args_1055_);
v___x_1076_ = ((size_t)0ULL);
v___x_1077_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1032_, v_args_1055_, v_sz_1075_, v___x_1076_, v___x_1074_);
lean_dec_ref(v_args_1055_);
lean_dec(v_x_1032_);
if (lean_ptr_tag(v___x_1077_) == 0)
{
lean_object* v_a_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1086_; 
v_a_1078_ = lean_ctor_get(v___x_1077_, 0);
v_isSharedCheck_1086_ = !lean_is_exclusive(v___x_1077_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1080_ = v___x_1077_;
v_isShared_1081_ = v_isSharedCheck_1086_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_a_1078_);
lean_dec(v___x_1077_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1086_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
lean_object* v_fst_1082_; lean_object* v___x_1084_; 
v_fst_1082_ = lean_ctor_get(v_a_1078_, 0);
lean_inc(v_fst_1082_);
lean_dec(v_a_1078_);
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 0, v_fst_1082_);
v___x_1084_ = v___x_1080_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_fst_1082_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
return v___x_1084_;
}
}
}
else
{
lean_object* v_a_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1094_; 
v_a_1087_ = lean_ctor_get(v___x_1077_, 0);
v_isSharedCheck_1094_ = !lean_is_exclusive(v___x_1077_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1089_ = v___x_1077_;
v_isShared_1090_ = v_isSharedCheck_1094_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_a_1087_);
lean_dec(v___x_1077_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1094_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1092_; 
if (v_isShared_1090_ == 0)
{
v___x_1092_ = v___x_1089_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_a_1087_);
v___x_1092_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
return v___x_1092_;
}
}
}
}
else
{
lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
lean_dec(v_a_1057_);
v___x_1095_ = lean_unsigned_to_nat(0u);
v___x_1096_ = lean_array_get_size(v_args_1055_);
v___x_1097_ = lean_nat_dec_lt(v___x_1095_, v___x_1096_);
if (v___x_1097_ == 0)
{
lean_dec_ref(v_args_1055_);
lean_del_object(v___x_1052_);
lean_dec(v_x_1032_);
goto v___jp_1061_;
}
else
{
if (v___x_1097_ == 0)
{
lean_dec_ref(v_args_1055_);
lean_del_object(v___x_1052_);
lean_dec(v_x_1032_);
goto v___jp_1061_;
}
else
{
size_t v___x_1098_; size_t v___x_1099_; uint8_t v___x_1100_; 
v___x_1098_ = ((size_t)0ULL);
v___x_1099_ = lean_usize_of_nat(v___x_1096_);
v___x_1100_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_1032_, v_args_1055_, v___x_1098_, v___x_1099_);
lean_dec_ref(v_args_1055_);
if (v___x_1100_ == 0)
{
lean_del_object(v___x_1052_);
goto v___jp_1061_;
}
else
{
uint8_t v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1104_; 
lean_del_object(v___x_1059_);
v___x_1101_ = 0;
v___x_1102_ = lean_box(v___x_1101_);
if (v_isShared_1053_ == 0)
{
lean_ctor_set(v___x_1052_, 0, v___x_1102_);
v___x_1104_ = v___x_1052_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v___x_1102_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
return v___x_1104_;
}
}
}
}
}
v___jp_1061_:
{
uint8_t v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1065_; 
v___x_1062_ = 2;
v___x_1063_ = lean_box(v___x_1062_);
if (v_isShared_1060_ == 0)
{
lean_ctor_set(v___x_1059_, 0, v___x_1063_);
v___x_1065_ = v___x_1059_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v___x_1063_);
v___x_1065_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
return v___x_1065_;
}
}
}
}
else
{
lean_object* v_a_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1114_; 
lean_dec_ref(v_args_1055_);
lean_del_object(v___x_1052_);
lean_dec(v_x_1032_);
v_a_1107_ = lean_ctor_get(v___x_1056_, 0);
v_isSharedCheck_1114_ = !lean_is_exclusive(v___x_1056_);
if (v_isSharedCheck_1114_ == 0)
{
v___x_1109_ = v___x_1056_;
v_isShared_1110_ = v_isSharedCheck_1114_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_a_1107_);
lean_dec(v___x_1056_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1114_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v___x_1112_; 
if (v_isShared_1110_ == 0)
{
v___x_1112_ = v___x_1109_;
goto v_reusejp_1111_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v_a_1107_);
v___x_1112_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1111_;
}
v_reusejp_1111_:
{
return v___x_1112_;
}
}
}
}
}
case 10:
{
lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1142_; 
v_isSharedCheck_1142_ = !lean_is_exclusive(v_instr_1031_);
if (v_isSharedCheck_1142_ == 0)
{
lean_object* v_unused_1143_; 
v_unused_1143_ = lean_ctor_get(v_instr_1031_, 0);
lean_dec(v_unused_1143_);
v___x_1118_ = v_instr_1031_;
v_isShared_1119_ = v_isSharedCheck_1142_;
goto v_resetjp_1117_;
}
else
{
lean_dec(v_instr_1031_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1142_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v_fn_1120_; lean_object* v_args_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1141_; 
v_fn_1120_ = lean_ctor_get(v_value_1050_, 0);
v_args_1121_ = lean_ctor_get(v_value_1050_, 1);
v_isSharedCheck_1141_ = !lean_is_exclusive(v_value_1050_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1123_ = v_value_1050_;
v_isShared_1124_ = v_isSharedCheck_1141_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_args_1121_);
lean_inc(v_fn_1120_);
lean_dec(v_value_1050_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1141_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
uint8_t v___x_1125_; lean_object* v___x_1127_; 
v___x_1125_ = 1;
if (v_isShared_1124_ == 0)
{
v___x_1127_ = v___x_1123_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(10, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_fn_1120_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v_args_1121_);
v___x_1127_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1128_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_1032_);
v___x_1129_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v___x_1125_, v___x_1127_, v___x_1128_);
lean_dec(v___x_1128_);
lean_dec_ref(v___x_1127_);
if (v___x_1129_ == 0)
{
uint8_t v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1133_; 
v___x_1130_ = 2;
v___x_1131_ = lean_box(v___x_1130_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 0, v___x_1131_);
v___x_1133_ = v___x_1118_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1131_);
v___x_1133_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
return v___x_1133_;
}
}
else
{
uint8_t v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1138_; 
v___x_1135_ = 0;
v___x_1136_ = lean_box(v___x_1135_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 0, v___x_1136_);
v___x_1138_ = v___x_1118_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1136_);
v___x_1138_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
return v___x_1138_;
}
}
}
}
}
}
case 4:
{
lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1169_; 
v_isSharedCheck_1169_ = !lean_is_exclusive(v_instr_1031_);
if (v_isSharedCheck_1169_ == 0)
{
lean_object* v_unused_1170_; 
v_unused_1170_ = lean_ctor_get(v_instr_1031_, 0);
lean_dec(v_unused_1170_);
v___x_1145_ = v_instr_1031_;
v_isShared_1146_ = v_isSharedCheck_1169_;
goto v_resetjp_1144_;
}
else
{
lean_dec(v_instr_1031_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1169_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v_fvarId_1147_; lean_object* v_args_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1168_; 
v_fvarId_1147_ = lean_ctor_get(v_value_1050_, 0);
v_args_1148_ = lean_ctor_get(v_value_1050_, 1);
v_isSharedCheck_1168_ = !lean_is_exclusive(v_value_1050_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1150_ = v_value_1050_;
v_isShared_1151_ = v_isSharedCheck_1168_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_args_1148_);
lean_inc(v_fvarId_1147_);
lean_dec(v_value_1050_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1168_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
uint8_t v___x_1152_; lean_object* v___x_1154_; 
v___x_1152_ = 1;
if (v_isShared_1151_ == 0)
{
v___x_1154_ = v___x_1150_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_fvarId_1147_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_args_1148_);
v___x_1154_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
lean_object* v___x_1155_; uint8_t v___x_1156_; 
v___x_1155_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_1032_);
v___x_1156_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v___x_1152_, v___x_1154_, v___x_1155_);
lean_dec(v___x_1155_);
lean_dec_ref(v___x_1154_);
if (v___x_1156_ == 0)
{
uint8_t v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1160_; 
v___x_1157_ = 2;
v___x_1158_ = lean_box(v___x_1157_);
if (v_isShared_1146_ == 0)
{
lean_ctor_set(v___x_1145_, 0, v___x_1158_);
v___x_1160_ = v___x_1145_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v___x_1158_);
v___x_1160_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
return v___x_1160_;
}
}
else
{
uint8_t v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1165_; 
v___x_1162_ = 0;
v___x_1163_ = lean_box(v___x_1162_);
if (v_isShared_1146_ == 0)
{
lean_ctor_set(v___x_1145_, 0, v___x_1163_);
v___x_1165_ = v___x_1145_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1163_);
v___x_1165_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
return v___x_1165_;
}
}
}
}
}
}
default: 
{
lean_dec(v_value_1050_);
goto v___jp_1039_;
}
}
}
case 10:
{
lean_object* v_fn_1171_; lean_object* v_args_1172_; lean_object* v___x_1173_; 
v_fn_1171_ = lean_ctor_get(v_instr_1031_, 1);
lean_inc(v_fn_1171_);
v_args_1172_ = lean_ctor_get(v_instr_1031_, 2);
lean_inc_ref(v_args_1172_);
lean_dec_ref_known(v_instr_1031_, 3);
v___x_1173_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_1171_, v_a_1037_);
if (lean_ptr_tag(v___x_1173_) == 0)
{
lean_object* v_a_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1221_; 
v_a_1174_ = lean_ctor_get(v___x_1173_, 0);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1176_ = v___x_1173_;
v_isShared_1177_ = v_isSharedCheck_1221_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_a_1174_);
lean_dec(v___x_1173_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1221_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
if (lean_obj_tag(v_a_1174_) == 1)
{
lean_object* v_val_1184_; lean_object* v_params_1185_; uint8_t v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; size_t v_sz_1192_; size_t v___x_1193_; lean_object* v___x_1194_; 
lean_del_object(v___x_1176_);
v_val_1184_ = lean_ctor_get(v_a_1174_, 0);
lean_inc(v_val_1184_);
lean_dec_ref_known(v_a_1174_, 1);
v_params_1185_ = lean_ctor_get(v_val_1184_, 3);
lean_inc_ref(v_params_1185_);
lean_dec(v_val_1184_);
v___x_1186_ = 2;
v___x_1187_ = lean_unsigned_to_nat(0u);
v___x_1188_ = lean_array_get_size(v_params_1185_);
v___x_1189_ = l_Array_toSubarray___redArg(v_params_1185_, v___x_1187_, v___x_1188_);
v___x_1190_ = lean_box(v___x_1186_);
v___x_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
lean_ctor_set(v___x_1191_, 1, v___x_1189_);
v_sz_1192_ = lean_array_size(v_args_1172_);
v___x_1193_ = ((size_t)0ULL);
v___x_1194_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1032_, v_args_1172_, v_sz_1192_, v___x_1193_, v___x_1191_);
lean_dec_ref(v_args_1172_);
lean_dec(v_x_1032_);
if (lean_ptr_tag(v___x_1194_) == 0)
{
lean_object* v_a_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1203_; 
v_a_1195_ = lean_ctor_get(v___x_1194_, 0);
v_isSharedCheck_1203_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1197_ = v___x_1194_;
v_isShared_1198_ = v_isSharedCheck_1203_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_a_1195_);
lean_dec(v___x_1194_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1203_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v_fst_1199_; lean_object* v___x_1201_; 
v_fst_1199_ = lean_ctor_get(v_a_1195_, 0);
lean_inc(v_fst_1199_);
lean_dec(v_a_1195_);
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 0, v_fst_1199_);
v___x_1201_ = v___x_1197_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_fst_1199_);
v___x_1201_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
return v___x_1201_;
}
}
}
else
{
lean_object* v_a_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1211_; 
v_a_1204_ = lean_ctor_get(v___x_1194_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1206_ = v___x_1194_;
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_a_1204_);
lean_dec(v___x_1194_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___x_1209_; 
if (v_isShared_1207_ == 0)
{
v___x_1209_ = v___x_1206_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_a_1204_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
}
else
{
lean_object* v___x_1212_; lean_object* v___x_1213_; uint8_t v___x_1214_; 
lean_dec(v_a_1174_);
v___x_1212_ = lean_unsigned_to_nat(0u);
v___x_1213_ = lean_array_get_size(v_args_1172_);
v___x_1214_ = lean_nat_dec_lt(v___x_1212_, v___x_1213_);
if (v___x_1214_ == 0)
{
lean_dec_ref(v_args_1172_);
lean_dec(v_x_1032_);
goto v___jp_1178_;
}
else
{
if (v___x_1214_ == 0)
{
lean_dec_ref(v_args_1172_);
lean_dec(v_x_1032_);
goto v___jp_1178_;
}
else
{
size_t v___x_1215_; size_t v___x_1216_; uint8_t v___x_1217_; 
v___x_1215_ = ((size_t)0ULL);
v___x_1216_ = lean_usize_of_nat(v___x_1213_);
v___x_1217_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing_spec__0(v_x_1032_, v_args_1172_, v___x_1215_, v___x_1216_);
lean_dec_ref(v_args_1172_);
if (v___x_1217_ == 0)
{
goto v___jp_1178_;
}
else
{
uint8_t v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
lean_del_object(v___x_1176_);
v___x_1218_ = 0;
v___x_1219_ = lean_box(v___x_1218_);
v___x_1220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1219_);
return v___x_1220_;
}
}
}
}
v___jp_1178_:
{
uint8_t v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1182_; 
v___x_1179_ = 2;
v___x_1180_ = lean_box(v___x_1179_);
if (v_isShared_1177_ == 0)
{
lean_ctor_set(v___x_1176_, 0, v___x_1180_);
v___x_1182_ = v___x_1176_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1180_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
}
}
else
{
lean_object* v_a_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1229_; 
lean_dec_ref(v_args_1172_);
lean_dec(v_x_1032_);
v_a_1222_ = lean_ctor_get(v___x_1173_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1224_ = v___x_1173_;
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_a_1222_);
lean_dec(v___x_1173_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1227_; 
if (v_isShared_1225_ == 0)
{
v___x_1227_ = v___x_1224_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_a_1222_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
}
}
default: 
{
goto v___jp_1039_;
}
}
v___jp_1039_:
{
uint8_t v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1040_ = 1;
v___x_1041_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_x_1032_);
v___x_1042_ = l_Lean_Compiler_LCNF_CodeDecl_dependsOn(v___x_1040_, v_instr_1031_, v___x_1041_);
lean_dec(v___x_1041_);
lean_dec_ref(v_instr_1031_);
if (v___x_1042_ == 0)
{
uint8_t v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1043_ = 2;
v___x_1044_ = lean_box(v___x_1043_);
v___x_1045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1044_);
return v___x_1045_;
}
else
{
uint8_t v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1046_ = 1;
v___x_1047_ = lean_box(v___x_1046_);
v___x_1048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
return v___x_1048_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse___boxed(lean_object* v_instr_1230_, lean_object* v_x_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1230_, v_x_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_);
lean_dec(v_a_1236_);
lean_dec_ref(v_a_1235_);
lean_dec(v_a_1234_);
lean_dec_ref(v_a_1233_);
lean_dec_ref(v_a_1232_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(lean_object* v_x_1239_, lean_object* v_as_1240_, size_t v_sz_1241_, size_t v_i_1242_, lean_object* v_b_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
lean_object* v___x_1250_; 
v___x_1250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___redArg(v_x_1239_, v_as_1240_, v_sz_1241_, v_i_1242_, v_b_1243_);
return v___x_1250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0___boxed(lean_object* v_x_1251_, lean_object* v_as_1252_, lean_object* v_sz_1253_, lean_object* v_i_1254_, lean_object* v_b_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
size_t v_sz_boxed_1262_; size_t v_i_boxed_1263_; lean_object* v_res_1264_; 
v_sz_boxed_1262_ = lean_unbox_usize(v_sz_1253_);
lean_dec(v_sz_1253_);
v_i_boxed_1263_ = lean_unbox_usize(v_i_1254_);
lean_dec(v_i_1254_);
v_res_1264_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse_spec__0(v_x_1251_, v_as_1252_, v_sz_boxed_1262_, v_i_boxed_1263_, v_b_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec_ref(v___y_1256_);
lean_dec_ref(v_as_1252_);
lean_dec(v_x_1251_);
return v_res_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(lean_object* v_alt_1265_, lean_object* v_f_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
lean_object* v___y_1274_; 
switch(lean_ptr_tag(v_alt_1265_))
{
case 0:
{
lean_object* v_code_1293_; 
v_code_1293_ = lean_ctor_get(v_alt_1265_, 2);
lean_inc_ref(v_code_1293_);
v___y_1274_ = v_code_1293_;
goto v___jp_1273_;
}
case 1:
{
lean_object* v_code_1294_; 
v_code_1294_ = lean_ctor_get(v_alt_1265_, 1);
lean_inc_ref(v_code_1294_);
v___y_1274_ = v_code_1294_;
goto v___jp_1273_;
}
case 2:
{
lean_object* v_code_1295_; 
v_code_1295_ = lean_ctor_get(v_alt_1265_, 0);
lean_inc_ref(v_code_1295_);
v___y_1274_ = v_code_1295_;
goto v___jp_1273_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1273_:
{
lean_object* v___x_1275_; 
lean_inc(v___y_1271_);
lean_inc_ref(v___y_1270_);
lean_inc(v___y_1269_);
lean_inc_ref(v___y_1268_);
lean_inc_ref(v___y_1267_);
v___x_1275_ = lean_apply_7(v_f_1266_, v___y_1274_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, lean_box(0));
if (lean_ptr_tag(v___x_1275_) == 0)
{
lean_object* v_a_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1284_; 
v_a_1276_ = lean_ctor_get(v___x_1275_, 0);
v_isSharedCheck_1284_ = !lean_is_exclusive(v___x_1275_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1278_ = v___x_1275_;
v_isShared_1279_ = v_isSharedCheck_1284_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_a_1276_);
lean_dec(v___x_1275_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1284_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___x_1280_; lean_object* v___x_1282_; 
v___x_1280_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_alt_1265_, v_a_1276_);
if (v_isShared_1279_ == 0)
{
lean_ctor_set(v___x_1278_, 0, v___x_1280_);
v___x_1282_ = v___x_1278_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v___x_1280_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
else
{
lean_object* v_a_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1292_; 
lean_dec_ref(v_alt_1265_);
v_a_1285_ = lean_ctor_get(v___x_1275_, 0);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___x_1275_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1287_ = v___x_1275_;
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_a_1285_);
lean_dec(v___x_1275_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v___x_1290_; 
if (v_isShared_1288_ == 0)
{
v___x_1290_ = v___x_1287_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_a_1285_);
v___x_1290_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
return v___x_1290_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg___boxed(lean_object* v_alt_1296_, lean_object* v_f_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_alt_1296_, v_f_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec_ref(v___y_1298_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed(lean_object* v_x_1305_, lean_object* v_info_1306_, lean_object* v_c_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_){
_start:
{
lean_object* v_res_1314_; 
v_res_1314_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(v_x_1305_, v_info_1306_, v_c_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_);
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
lean_dec(v_a_1310_);
lean_dec_ref(v_a_1309_);
lean_dec_ref(v_a_1308_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(lean_object* v_x_1315_, lean_object* v_info_1316_, lean_object* v_i_1317_, lean_object* v_as_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v___x_1325_; uint8_t v___x_1326_; 
v___x_1325_ = lean_array_get_size(v_as_1318_);
v___x_1326_ = lean_nat_dec_lt(v_i_1317_, v___x_1325_);
if (v___x_1326_ == 0)
{
lean_object* v___x_1327_; 
lean_dec(v_i_1317_);
lean_dec_ref(v_info_1316_);
lean_dec(v_x_1315_);
v___x_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1327_, 0, v_as_1318_);
return v___x_1327_;
}
else
{
lean_object* v_a_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v_a_1328_ = lean_array_fget_borrowed(v_as_1318_, v_i_1317_);
lean_inc_ref(v_info_1316_);
lean_inc(v_x_1315_);
v___x_1329_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D___boxed), 9, 2);
lean_closure_set(v___x_1329_, 0, v_x_1315_);
lean_closure_set(v___x_1329_, 1, v_info_1316_);
lean_inc(v_a_1328_);
v___x_1330_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_a_1328_, v___x_1329_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
if (lean_ptr_tag(v___x_1330_) == 0)
{
lean_object* v_a_1331_; size_t v___x_1332_; size_t v___x_1333_; uint8_t v___x_1334_; 
v_a_1331_ = lean_ctor_get(v___x_1330_, 0);
lean_inc(v_a_1331_);
lean_dec_ref_known(v___x_1330_, 1);
v___x_1332_ = lean_ptr_addr(v_a_1328_);
v___x_1333_ = lean_ptr_addr(v_a_1331_);
v___x_1334_ = lean_usize_dec_eq(v___x_1332_, v___x_1333_);
if (v___x_1334_ == 0)
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1335_ = lean_unsigned_to_nat(1u);
v___x_1336_ = lean_nat_add(v_i_1317_, v___x_1335_);
v___x_1337_ = lean_array_fset(v_as_1318_, v_i_1317_, v_a_1331_);
lean_dec(v_i_1317_);
v_i_1317_ = v___x_1336_;
v_as_1318_ = v___x_1337_;
goto _start;
}
else
{
lean_object* v___x_1339_; lean_object* v___x_1340_; 
lean_dec(v_a_1331_);
v___x_1339_ = lean_unsigned_to_nat(1u);
v___x_1340_ = lean_nat_add(v_i_1317_, v___x_1339_);
lean_dec(v_i_1317_);
v_i_1317_ = v___x_1340_;
goto _start;
}
}
else
{
lean_object* v_a_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1349_; 
lean_dec_ref(v_as_1318_);
lean_dec(v_i_1317_);
lean_dec_ref(v_info_1316_);
lean_dec(v_x_1315_);
v_a_1342_ = lean_ctor_get(v___x_1330_, 0);
v_isSharedCheck_1349_ = !lean_is_exclusive(v___x_1330_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1344_ = v___x_1330_;
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_a_1342_);
lean_dec(v___x_1330_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1347_; 
if (v_isShared_1345_ == 0)
{
v___x_1347_ = v___x_1344_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v_a_1342_);
v___x_1347_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
return v___x_1347_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1351_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_1352_ = lean_unsigned_to_nat(61u);
v___x_1353_ = lean_unsigned_to_nat(248u);
v___x_1354_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__0));
v___x_1355_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_1356_ = l_mkPanicMessageWithDecl(v___x_1355_, v___x_1354_, v___x_1353_, v___x_1352_, v___x_1351_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(lean_object* v_x_1357_, lean_object* v_info_1358_, lean_object* v_c_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_){
_start:
{
switch(lean_ptr_tag(v_c_1359_))
{
case 0:
{
lean_object* v_decl_1366_; lean_object* v_k_1367_; uint8_t v___x_1368_; lean_object* v_instr_1369_; uint8_t v___x_1370_; uint8_t v___x_1371_; 
v_decl_1366_ = lean_ctor_get(v_c_1359_, 0);
v_k_1367_ = lean_ctor_get(v_c_1359_, 1);
v___x_1368_ = 1;
v_instr_1369_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1368_, v_c_1359_);
lean_inc(v_x_1357_);
v___x_1370_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1369_, v_x_1357_);
v___x_1371_ = 1;
if (v___x_1370_ == 0)
{
lean_object* v___x_1372_; 
lean_inc_ref(v_k_1367_);
lean_inc_ref(v_info_1358_);
lean_inc(v_x_1357_);
v___x_1372_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1357_, v_info_1358_, v_k_1367_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1372_) == 0)
{
lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1490_; 
v_a_1373_ = lean_ctor_get(v___x_1372_, 0);
v_isSharedCheck_1490_ = !lean_is_exclusive(v___x_1372_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1375_ = v___x_1372_;
v_isShared_1376_ = v_isSharedCheck_1490_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_dec(v___x_1372_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1490_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___y_1378_; lean_object* v_snd_1384_; uint8_t v___x_1385_; 
v_snd_1384_ = lean_ctor_get(v_a_1373_, 1);
v___x_1385_ = lean_unbox(v_snd_1384_);
if (v___x_1385_ == 0)
{
lean_object* v_fst_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1475_; 
lean_inc(v_snd_1384_);
lean_del_object(v___x_1375_);
v_fst_1386_ = lean_ctor_get(v_a_1373_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_a_1373_);
if (v_isSharedCheck_1475_ == 0)
{
lean_object* v_unused_1476_; 
v_unused_1476_ = lean_ctor_get(v_a_1373_, 1);
lean_dec(v_unused_1476_);
v___x_1388_ = v_a_1373_;
v_isShared_1389_ = v_isSharedCheck_1475_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_fst_1386_);
lean_dec(v_a_1373_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1475_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v___x_1390_; 
lean_inc(v_x_1357_);
v___x_1390_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1369_, v_x_1357_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1390_) == 0)
{
lean_object* v_a_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1466_; 
v_a_1391_ = lean_ctor_get(v___x_1390_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1390_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1393_ = v___x_1390_;
v_isShared_1394_ = v_isSharedCheck_1466_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_a_1391_);
lean_dec(v___x_1390_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1466_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___y_1396_; lean_object* v___y_1404_; uint8_t v___x_1408_; 
v___x_1408_ = lean_unbox(v_a_1391_);
lean_dec(v_a_1391_);
switch(v___x_1408_)
{
case 0:
{
size_t v___x_1409_; size_t v___x_1410_; uint8_t v___x_1411_; 
lean_del_object(v___x_1393_);
lean_del_object(v___x_1388_);
lean_dec(v_snd_1384_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1409_ = lean_ptr_addr(v_k_1367_);
v___x_1410_ = lean_ptr_addr(v_fst_1386_);
v___x_1411_ = lean_usize_dec_eq(v___x_1409_, v___x_1410_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1418_; 
lean_inc_ref(v_decl_1366_);
v_isSharedCheck_1418_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1418_ == 0)
{
lean_object* v_unused_1419_; lean_object* v_unused_1420_; 
v_unused_1419_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1419_);
v_unused_1420_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1420_);
v___x_1413_ = v_c_1359_;
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
else
{
lean_dec(v_c_1359_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1418_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v___x_1416_; 
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 1, v_fst_1386_);
v___x_1416_ = v___x_1413_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_decl_1366_);
lean_ctor_set(v_reuseFailAlloc_1417_, 1, v_fst_1386_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
v___y_1404_ = v___x_1416_;
goto v___jp_1403_;
}
}
}
else
{
lean_dec(v_fst_1386_);
v___y_1404_ = v_c_1359_;
goto v___jp_1403_;
}
}
case 1:
{
lean_object* v___x_1421_; 
lean_del_object(v___x_1393_);
lean_del_object(v___x_1388_);
lean_dec(v_snd_1384_);
v___x_1421_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1357_, v_info_1358_, v_fst_1386_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
lean_dec_ref(v_info_1358_);
if (lean_ptr_tag(v___x_1421_) == 0)
{
lean_object* v_a_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1445_; 
v_a_1422_ = lean_ctor_get(v___x_1421_, 0);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1421_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1424_ = v___x_1421_;
v_isShared_1425_ = v_isSharedCheck_1445_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_a_1422_);
lean_dec(v___x_1421_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1445_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v___y_1427_; size_t v___x_1433_; size_t v___x_1434_; uint8_t v___x_1435_; 
v___x_1433_ = lean_ptr_addr(v_k_1367_);
v___x_1434_ = lean_ptr_addr(v_a_1422_);
v___x_1435_ = lean_usize_dec_eq(v___x_1433_, v___x_1434_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1442_; 
lean_inc_ref(v_decl_1366_);
v_isSharedCheck_1442_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1442_ == 0)
{
lean_object* v_unused_1443_; lean_object* v_unused_1444_; 
v_unused_1443_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1443_);
v_unused_1444_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1444_);
v___x_1437_ = v_c_1359_;
v_isShared_1438_ = v_isSharedCheck_1442_;
goto v_resetjp_1436_;
}
else
{
lean_dec(v_c_1359_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1442_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v___x_1440_; 
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 1, v_a_1422_);
v___x_1440_ = v___x_1437_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v_decl_1366_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_a_1422_);
v___x_1440_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
v___y_1427_ = v___x_1440_;
goto v___jp_1426_;
}
}
}
else
{
lean_dec(v_a_1422_);
v___y_1427_ = v_c_1359_;
goto v___jp_1426_;
}
v___jp_1426_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1431_; 
v___x_1428_ = lean_box(v___x_1371_);
v___x_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1429_, 0, v___y_1427_);
lean_ctor_set(v___x_1429_, 1, v___x_1428_);
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 0, v___x_1429_);
v___x_1431_ = v___x_1424_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1429_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
else
{
lean_object* v_a_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1453_; 
lean_dec_ref_known(v_c_1359_, 2);
v_a_1446_ = lean_ctor_get(v___x_1421_, 0);
v_isSharedCheck_1453_ = !lean_is_exclusive(v___x_1421_);
if (v_isSharedCheck_1453_ == 0)
{
v___x_1448_ = v___x_1421_;
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_a_1446_);
lean_dec(v___x_1421_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1451_; 
if (v_isShared_1449_ == 0)
{
v___x_1451_ = v___x_1448_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_a_1446_);
v___x_1451_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
return v___x_1451_;
}
}
}
}
case 2:
{
size_t v___x_1454_; size_t v___x_1455_; uint8_t v___x_1456_; 
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1454_ = lean_ptr_addr(v_k_1367_);
v___x_1455_ = lean_ptr_addr(v_fst_1386_);
v___x_1456_ = lean_usize_dec_eq(v___x_1454_, v___x_1455_);
if (v___x_1456_ == 0)
{
lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1463_; 
lean_inc_ref(v_decl_1366_);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1463_ == 0)
{
lean_object* v_unused_1464_; lean_object* v_unused_1465_; 
v_unused_1464_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1465_);
v___x_1458_ = v_c_1359_;
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
else
{
lean_dec(v_c_1359_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v___x_1461_; 
if (v_isShared_1459_ == 0)
{
lean_ctor_set(v___x_1458_, 1, v_fst_1386_);
v___x_1461_ = v___x_1458_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v_decl_1366_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_fst_1386_);
v___x_1461_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
v___y_1396_ = v___x_1461_;
goto v___jp_1395_;
}
}
}
else
{
lean_dec(v_fst_1386_);
v___y_1396_ = v_c_1359_;
goto v___jp_1395_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1395_:
{
lean_object* v___x_1398_; 
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 0, v___y_1396_);
v___x_1398_ = v___x_1388_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v___y_1396_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_snd_1384_);
v___x_1398_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
lean_object* v___x_1400_; 
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 0, v___x_1398_);
v___x_1400_ = v___x_1393_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1398_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
v___jp_1403_:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1405_ = lean_box(v___x_1371_);
v___x_1406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___y_1404_);
lean_ctor_set(v___x_1406_, 1, v___x_1405_);
v___x_1407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
return v___x_1407_;
}
}
}
else
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1474_; 
lean_del_object(v___x_1388_);
lean_dec(v_fst_1386_);
lean_dec(v_snd_1384_);
lean_dec_ref_known(v_c_1359_, 2);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_a_1467_ = lean_ctor_get(v___x_1390_, 0);
v_isSharedCheck_1474_ = !lean_is_exclusive(v___x_1390_);
if (v_isSharedCheck_1474_ == 0)
{
v___x_1469_ = v___x_1390_;
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v___x_1390_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1472_; 
if (v_isShared_1470_ == 0)
{
v___x_1472_ = v___x_1469_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v_a_1467_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return v___x_1472_;
}
}
}
}
}
else
{
lean_object* v_fst_1477_; size_t v___x_1478_; size_t v___x_1479_; uint8_t v___x_1480_; 
lean_dec_ref(v_instr_1369_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_fst_1477_ = lean_ctor_get(v_a_1373_, 0);
lean_inc(v_fst_1477_);
lean_dec(v_a_1373_);
v___x_1478_ = lean_ptr_addr(v_k_1367_);
v___x_1479_ = lean_ptr_addr(v_fst_1477_);
v___x_1480_ = lean_usize_dec_eq(v___x_1478_, v___x_1479_);
if (v___x_1480_ == 0)
{
lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1487_; 
lean_inc_ref(v_decl_1366_);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; lean_object* v_unused_1489_; 
v_unused_1488_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1488_);
v_unused_1489_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1489_);
v___x_1482_ = v_c_1359_;
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
else
{
lean_dec(v_c_1359_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v___x_1485_; 
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 1, v_fst_1477_);
v___x_1485_ = v___x_1482_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v_decl_1366_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_fst_1477_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
v___y_1378_ = v___x_1485_;
goto v___jp_1377_;
}
}
}
else
{
lean_dec(v_fst_1477_);
v___y_1378_ = v_c_1359_;
goto v___jp_1377_;
}
}
v___jp_1377_:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1382_; 
v___x_1379_ = lean_box(v___x_1371_);
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v___y_1378_);
lean_ctor_set(v___x_1380_, 1, v___x_1379_);
if (v_isShared_1376_ == 0)
{
lean_ctor_set(v___x_1375_, 0, v___x_1380_);
v___x_1382_ = v___x_1375_;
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
}
else
{
lean_dec_ref(v_instr_1369_);
lean_dec_ref_known(v_c_1359_, 2);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
return v___x_1372_;
}
}
else
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
lean_dec_ref(v_instr_1369_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1491_ = lean_box(v___x_1371_);
v___x_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1492_, 0, v_c_1359_);
lean_ctor_set(v___x_1492_, 1, v___x_1491_);
v___x_1493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1493_, 0, v___x_1492_);
return v___x_1493_;
}
}
case 2:
{
lean_object* v_decl_1494_; lean_object* v_k_1495_; lean_object* v___x_1496_; 
v_decl_1494_ = lean_ctor_get(v_c_1359_, 0);
v_k_1495_ = lean_ctor_get(v_c_1359_, 1);
lean_inc_ref(v_k_1495_);
lean_inc_ref(v_info_1358_);
lean_inc(v_x_1357_);
v___x_1496_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1357_, v_info_1358_, v_k_1495_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1496_) == 0)
{
lean_object* v_a_1497_; lean_object* v_fst_1498_; lean_object* v_snd_1499_; lean_object* v_params_1500_; lean_object* v_type_1501_; lean_object* v_value_1502_; uint8_t v___x_1503_; lean_object* v___x_1504_; 
v_a_1497_ = lean_ctor_get(v___x_1496_, 0);
lean_inc(v_a_1497_);
lean_dec_ref_known(v___x_1496_, 1);
v_fst_1498_ = lean_ctor_get(v_a_1497_, 0);
lean_inc(v_fst_1498_);
v_snd_1499_ = lean_ctor_get(v_a_1497_, 1);
lean_inc(v_snd_1499_);
lean_dec(v_a_1497_);
v_params_1500_ = lean_ctor_get(v_decl_1494_, 2);
v_type_1501_ = lean_ctor_get(v_decl_1494_, 3);
v_value_1502_ = lean_ctor_get(v_decl_1494_, 4);
v___x_1503_ = 1;
lean_inc_ref(v_value_1502_);
v___x_1504_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1357_, v_info_1358_, v_value_1502_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1504_) == 0)
{
lean_object* v_a_1505_; lean_object* v_fst_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1556_; 
v_a_1505_ = lean_ctor_get(v___x_1504_, 0);
lean_inc(v_a_1505_);
lean_dec_ref_known(v___x_1504_, 1);
v_fst_1506_ = lean_ctor_get(v_a_1505_, 0);
v_isSharedCheck_1556_ = !lean_is_exclusive(v_a_1505_);
if (v_isSharedCheck_1556_ == 0)
{
lean_object* v_unused_1557_; 
v_unused_1557_ = lean_ctor_get(v_a_1505_, 1);
lean_dec(v_unused_1557_);
v___x_1508_ = v_a_1505_;
v_isShared_1509_ = v_isSharedCheck_1556_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_fst_1506_);
lean_dec(v_a_1505_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1556_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
lean_object* v___x_1510_; 
lean_inc_ref(v_params_1500_);
lean_inc_ref(v_type_1501_);
lean_inc_ref(v_decl_1494_);
v___x_1510_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1503_, v_decl_1494_, v_type_1501_, v_params_1500_, v_fst_1506_, v_a_1362_);
if (lean_ptr_tag(v___x_1510_) == 0)
{
lean_object* v_a_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1547_; 
v_a_1511_ = lean_ctor_get(v___x_1510_, 0);
v_isSharedCheck_1547_ = !lean_is_exclusive(v___x_1510_);
if (v_isSharedCheck_1547_ == 0)
{
v___x_1513_ = v___x_1510_;
v_isShared_1514_ = v_isSharedCheck_1547_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_a_1511_);
lean_dec(v___x_1510_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1547_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___y_1516_; size_t v___x_1523_; size_t v___x_1524_; uint8_t v___x_1525_; 
v___x_1523_ = lean_ptr_addr(v_k_1495_);
v___x_1524_ = lean_ptr_addr(v_fst_1498_);
v___x_1525_ = lean_usize_dec_eq(v___x_1523_, v___x_1524_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1532_; 
v_isSharedCheck_1532_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1532_ == 0)
{
lean_object* v_unused_1533_; lean_object* v_unused_1534_; 
v_unused_1533_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1533_);
v_unused_1534_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1534_);
v___x_1527_ = v_c_1359_;
v_isShared_1528_ = v_isSharedCheck_1532_;
goto v_resetjp_1526_;
}
else
{
lean_dec(v_c_1359_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1532_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1530_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v_fst_1498_);
lean_ctor_set(v___x_1527_, 0, v_a_1511_);
v___x_1530_ = v___x_1527_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v_a_1511_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_fst_1498_);
v___x_1530_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
v___y_1516_ = v___x_1530_;
goto v___jp_1515_;
}
}
}
else
{
size_t v___x_1535_; size_t v___x_1536_; uint8_t v___x_1537_; 
v___x_1535_ = lean_ptr_addr(v_decl_1494_);
v___x_1536_ = lean_ptr_addr(v_a_1511_);
v___x_1537_ = lean_usize_dec_eq(v___x_1535_, v___x_1536_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1544_; 
v_isSharedCheck_1544_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1544_ == 0)
{
lean_object* v_unused_1545_; lean_object* v_unused_1546_; 
v_unused_1545_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1545_);
v_unused_1546_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1546_);
v___x_1539_ = v_c_1359_;
v_isShared_1540_ = v_isSharedCheck_1544_;
goto v_resetjp_1538_;
}
else
{
lean_dec(v_c_1359_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1544_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1542_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 1, v_fst_1498_);
lean_ctor_set(v___x_1539_, 0, v_a_1511_);
v___x_1542_ = v___x_1539_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v_a_1511_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_fst_1498_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
v___y_1516_ = v___x_1542_;
goto v___jp_1515_;
}
}
}
else
{
lean_dec(v_a_1511_);
lean_dec(v_fst_1498_);
v___y_1516_ = v_c_1359_;
goto v___jp_1515_;
}
}
v___jp_1515_:
{
lean_object* v___x_1518_; 
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 1, v_snd_1499_);
lean_ctor_set(v___x_1508_, 0, v___y_1516_);
v___x_1518_ = v___x_1508_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v___y_1516_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v_snd_1499_);
v___x_1518_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
lean_object* v___x_1520_; 
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 0, v___x_1518_);
v___x_1520_ = v___x_1513_;
goto v_reusejp_1519_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___x_1518_);
v___x_1520_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1519_;
}
v_reusejp_1519_:
{
return v___x_1520_;
}
}
}
}
}
else
{
lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1555_; 
lean_del_object(v___x_1508_);
lean_dec(v_snd_1499_);
lean_dec(v_fst_1498_);
lean_dec_ref_known(v_c_1359_, 2);
v_a_1548_ = lean_ctor_get(v___x_1510_, 0);
v_isSharedCheck_1555_ = !lean_is_exclusive(v___x_1510_);
if (v_isSharedCheck_1555_ == 0)
{
v___x_1550_ = v___x_1510_;
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_dec(v___x_1510_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1553_; 
if (v_isShared_1551_ == 0)
{
v___x_1553_ = v___x_1550_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_a_1548_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
return v___x_1553_;
}
}
}
}
}
else
{
lean_dec(v_snd_1499_);
lean_dec(v_fst_1498_);
lean_dec_ref_known(v_c_1359_, 2);
return v___x_1504_;
}
}
else
{
lean_dec_ref_known(v_c_1359_, 2);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
return v___x_1496_;
}
}
case 3:
{
lean_object* v___x_1558_; 
lean_dec_ref(v_info_1358_);
lean_inc_ref(v_c_1359_);
v___x_1558_ = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1359_, v_x_1357_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1558_) == 0)
{
lean_object* v_a_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1567_; 
v_a_1559_ = lean_ctor_get(v___x_1558_, 0);
v_isSharedCheck_1567_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1567_ == 0)
{
v___x_1561_ = v___x_1558_;
v_isShared_1562_ = v_isSharedCheck_1567_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_a_1559_);
lean_dec(v___x_1558_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1567_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1563_; lean_object* v___x_1565_; 
v___x_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1563_, 0, v_c_1359_);
lean_ctor_set(v___x_1563_, 1, v_a_1559_);
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 0, v___x_1563_);
v___x_1565_ = v___x_1561_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v___x_1563_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
return v___x_1565_;
}
}
}
else
{
lean_object* v_a_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1575_; 
lean_dec_ref_known(v_c_1359_, 2);
v_a_1568_ = lean_ctor_get(v___x_1558_, 0);
v_isSharedCheck_1575_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1570_ = v___x_1558_;
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_a_1568_);
lean_dec(v___x_1558_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1573_; 
if (v_isShared_1571_ == 0)
{
v___x_1573_ = v___x_1570_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_a_1568_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
}
}
case 4:
{
lean_object* v_cases_1576_; lean_object* v___x_1577_; 
v_cases_1576_ = lean_ctor_get(v_c_1359_, 0);
lean_inc_ref(v_cases_1576_);
lean_inc(v_x_1357_);
lean_inc_ref(v_c_1359_);
v___x_1577_ = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1359_, v_x_1357_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1577_) == 0)
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1630_; 
v_a_1578_ = lean_ctor_get(v___x_1577_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1580_ = v___x_1577_;
v_isShared_1581_ = v_isSharedCheck_1630_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1577_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1630_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
uint8_t v___x_1582_; 
v___x_1582_ = lean_unbox(v_a_1578_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1585_; 
lean_dec_ref(v_cases_1576_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1583_, 0, v_c_1359_);
lean_ctor_set(v___x_1583_, 1, v_a_1578_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 0, v___x_1583_);
v___x_1585_ = v___x_1580_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1583_);
v___x_1585_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
return v___x_1585_;
}
}
else
{
lean_object* v_typeName_1587_; lean_object* v_resultType_1588_; lean_object* v_discr_1589_; lean_object* v_alts_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1629_; 
lean_del_object(v___x_1580_);
v_typeName_1587_ = lean_ctor_get(v_cases_1576_, 0);
v_resultType_1588_ = lean_ctor_get(v_cases_1576_, 1);
v_discr_1589_ = lean_ctor_get(v_cases_1576_, 2);
v_alts_1590_ = lean_ctor_get(v_cases_1576_, 3);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_cases_1576_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1592_ = v_cases_1576_;
v_isShared_1593_ = v_isSharedCheck_1629_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_alts_1590_);
lean_inc(v_discr_1589_);
lean_inc(v_resultType_1588_);
lean_inc(v_typeName_1587_);
lean_dec(v_cases_1576_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1629_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1594_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1590_);
v___x_1595_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(v_x_1357_, v_info_1358_, v___x_1594_, v_alts_1590_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1595_) == 0)
{
lean_object* v_a_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1620_; 
v_a_1596_ = lean_ctor_get(v___x_1595_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v___x_1595_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1598_ = v___x_1595_;
v_isShared_1599_ = v_isSharedCheck_1620_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_a_1596_);
lean_dec(v___x_1595_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1620_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___y_1601_; size_t v___x_1606_; size_t v___x_1607_; uint8_t v___x_1608_; 
v___x_1606_ = lean_ptr_addr(v_alts_1590_);
lean_dec_ref(v_alts_1590_);
v___x_1607_ = lean_ptr_addr(v_a_1596_);
v___x_1608_ = lean_usize_dec_eq(v___x_1606_, v___x_1607_);
if (v___x_1608_ == 0)
{
lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1618_; 
v_isSharedCheck_1618_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1618_ == 0)
{
lean_object* v_unused_1619_; 
v_unused_1619_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1619_);
v___x_1610_ = v_c_1359_;
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
else
{
lean_dec(v_c_1359_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1618_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 3, v_a_1596_);
v___x_1613_ = v___x_1592_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_typeName_1587_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_resultType_1588_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v_discr_1589_);
lean_ctor_set(v_reuseFailAlloc_1617_, 3, v_a_1596_);
v___x_1613_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1615_; 
if (v_isShared_1611_ == 0)
{
lean_ctor_set(v___x_1610_, 0, v___x_1613_);
v___x_1615_ = v___x_1610_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
v___y_1601_ = v___x_1615_;
goto v___jp_1600_;
}
}
}
}
else
{
lean_dec(v_a_1596_);
lean_del_object(v___x_1592_);
lean_dec(v_discr_1589_);
lean_dec_ref(v_resultType_1588_);
lean_dec(v_typeName_1587_);
v___y_1601_ = v_c_1359_;
goto v___jp_1600_;
}
v___jp_1600_:
{
lean_object* v___x_1602_; lean_object* v___x_1604_; 
v___x_1602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1602_, 0, v___y_1601_);
lean_ctor_set(v___x_1602_, 1, v_a_1578_);
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 0, v___x_1602_);
v___x_1604_ = v___x_1598_;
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
}
}
else
{
lean_object* v_a_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1628_; 
lean_del_object(v___x_1592_);
lean_dec_ref(v_alts_1590_);
lean_dec(v_discr_1589_);
lean_dec_ref(v_resultType_1588_);
lean_dec(v_typeName_1587_);
lean_dec(v_a_1578_);
lean_dec_ref_known(v_c_1359_, 1);
v_a_1621_ = lean_ctor_get(v___x_1595_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1595_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1623_ = v___x_1595_;
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_a_1621_);
lean_dec(v___x_1595_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v___x_1626_; 
if (v_isShared_1624_ == 0)
{
v___x_1626_ = v___x_1623_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_a_1621_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
lean_dec_ref_known(v_c_1359_, 1);
lean_dec_ref(v_cases_1576_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_a_1631_ = lean_ctor_get(v___x_1577_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1577_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1577_);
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
case 5:
{
lean_object* v___x_1639_; 
lean_dec_ref(v_info_1358_);
lean_inc_ref(v_c_1359_);
v___x_1639_ = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1359_, v_x_1357_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1639_) == 0)
{
lean_object* v_a_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1648_; 
v_a_1640_ = lean_ctor_get(v___x_1639_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v___x_1639_);
if (v_isSharedCheck_1648_ == 0)
{
v___x_1642_ = v___x_1639_;
v_isShared_1643_ = v_isSharedCheck_1648_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_a_1640_);
lean_dec(v___x_1639_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1648_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1644_; lean_object* v___x_1646_; 
v___x_1644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1644_, 0, v_c_1359_);
lean_ctor_set(v___x_1644_, 1, v_a_1640_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 0, v___x_1644_);
v___x_1646_ = v___x_1642_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___x_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
}
else
{
lean_object* v_a_1649_; lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1656_; 
lean_dec_ref_known(v_c_1359_, 1);
v_a_1649_ = lean_ctor_get(v___x_1639_, 0);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1639_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1651_ = v___x_1639_;
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
else
{
lean_inc(v_a_1649_);
lean_dec(v___x_1639_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1656_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
lean_object* v___x_1654_; 
if (v_isShared_1652_ == 0)
{
v___x_1654_ = v___x_1651_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v_a_1649_);
v___x_1654_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
return v___x_1654_;
}
}
}
}
case 6:
{
lean_object* v___x_1657_; 
lean_dec_ref(v_info_1358_);
lean_inc_ref(v_c_1359_);
v___x_1657_ = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1359_, v_x_1357_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1657_) == 0)
{
lean_object* v_a_1658_; lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1666_; 
v_a_1658_ = lean_ctor_get(v___x_1657_, 0);
v_isSharedCheck_1666_ = !lean_is_exclusive(v___x_1657_);
if (v_isSharedCheck_1666_ == 0)
{
v___x_1660_ = v___x_1657_;
v_isShared_1661_ = v_isSharedCheck_1666_;
goto v_resetjp_1659_;
}
else
{
lean_inc(v_a_1658_);
lean_dec(v___x_1657_);
v___x_1660_ = lean_box(0);
v_isShared_1661_ = v_isSharedCheck_1666_;
goto v_resetjp_1659_;
}
v_resetjp_1659_:
{
lean_object* v___x_1662_; lean_object* v___x_1664_; 
v___x_1662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1662_, 0, v_c_1359_);
lean_ctor_set(v___x_1662_, 1, v_a_1658_);
if (v_isShared_1661_ == 0)
{
lean_ctor_set(v___x_1660_, 0, v___x_1662_);
v___x_1664_ = v___x_1660_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v___x_1662_);
v___x_1664_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
return v___x_1664_;
}
}
}
else
{
lean_object* v_a_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1674_; 
lean_dec_ref_known(v_c_1359_, 1);
v_a_1667_ = lean_ctor_get(v___x_1657_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1657_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1669_ = v___x_1657_;
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_a_1667_);
lean_dec(v___x_1657_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
if (v_isShared_1670_ == 0)
{
v___x_1672_ = v___x_1669_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_a_1667_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return v___x_1672_;
}
}
}
}
case 8:
{
lean_object* v_fvarId_1675_; lean_object* v_i_1676_; lean_object* v_y_1677_; lean_object* v_k_1678_; uint8_t v___x_1679_; lean_object* v_instr_1680_; uint8_t v___x_1681_; uint8_t v___x_1682_; 
v_fvarId_1675_ = lean_ctor_get(v_c_1359_, 0);
v_i_1676_ = lean_ctor_get(v_c_1359_, 1);
v_y_1677_ = lean_ctor_get(v_c_1359_, 2);
v_k_1678_ = lean_ctor_get(v_c_1359_, 3);
v___x_1679_ = 1;
v_instr_1680_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1679_, v_c_1359_);
lean_inc(v_x_1357_);
v___x_1681_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1680_, v_x_1357_);
v___x_1682_ = 1;
if (v___x_1681_ == 0)
{
lean_object* v___x_1683_; 
lean_inc_ref(v_k_1678_);
lean_inc_ref(v_info_1358_);
lean_inc(v_x_1357_);
v___x_1683_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1357_, v_info_1358_, v_k_1678_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1683_) == 0)
{
lean_object* v_a_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1809_; 
v_a_1684_ = lean_ctor_get(v___x_1683_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1683_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1686_ = v___x_1683_;
v_isShared_1687_ = v_isSharedCheck_1809_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_a_1684_);
lean_dec(v___x_1683_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1809_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v___y_1689_; lean_object* v_snd_1695_; uint8_t v___x_1696_; 
v_snd_1695_ = lean_ctor_get(v_a_1684_, 1);
v___x_1696_ = lean_unbox(v_snd_1695_);
if (v___x_1696_ == 0)
{
lean_object* v_fst_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1792_; 
lean_inc(v_snd_1695_);
lean_del_object(v___x_1686_);
v_fst_1697_ = lean_ctor_get(v_a_1684_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v_a_1684_);
if (v_isSharedCheck_1792_ == 0)
{
lean_object* v_unused_1793_; 
v_unused_1793_ = lean_ctor_get(v_a_1684_, 1);
lean_dec(v_unused_1793_);
v___x_1699_ = v_a_1684_;
v_isShared_1700_ = v_isSharedCheck_1792_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_fst_1697_);
lean_dec(v_a_1684_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1792_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1701_; 
lean_inc(v_x_1357_);
v___x_1701_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1680_, v_x_1357_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1701_) == 0)
{
lean_object* v_a_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1783_; 
v_a_1702_ = lean_ctor_get(v___x_1701_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v___x_1701_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1704_ = v___x_1701_;
v_isShared_1705_ = v_isSharedCheck_1783_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_a_1702_);
lean_dec(v___x_1701_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1783_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v___y_1707_; lean_object* v___y_1715_; uint8_t v___x_1719_; 
v___x_1719_ = lean_unbox(v_a_1702_);
lean_dec(v_a_1702_);
switch(v___x_1719_)
{
case 0:
{
size_t v___x_1720_; size_t v___x_1721_; uint8_t v___x_1722_; 
lean_del_object(v___x_1704_);
lean_del_object(v___x_1699_);
lean_dec(v_snd_1695_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1720_ = lean_ptr_addr(v_k_1678_);
v___x_1721_ = lean_ptr_addr(v_fst_1697_);
v___x_1722_ = lean_usize_dec_eq(v___x_1720_, v___x_1721_);
if (v___x_1722_ == 0)
{
lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1729_; 
lean_inc(v_y_1677_);
lean_inc(v_i_1676_);
lean_inc(v_fvarId_1675_);
v_isSharedCheck_1729_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1729_ == 0)
{
lean_object* v_unused_1730_; lean_object* v_unused_1731_; lean_object* v_unused_1732_; lean_object* v_unused_1733_; 
v_unused_1730_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1730_);
v_unused_1731_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1731_);
v_unused_1732_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1732_);
v_unused_1733_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1733_);
v___x_1724_ = v_c_1359_;
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
else
{
lean_dec(v_c_1359_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1727_; 
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 3, v_fst_1697_);
v___x_1727_ = v___x_1724_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_fvarId_1675_);
lean_ctor_set(v_reuseFailAlloc_1728_, 1, v_i_1676_);
lean_ctor_set(v_reuseFailAlloc_1728_, 2, v_y_1677_);
lean_ctor_set(v_reuseFailAlloc_1728_, 3, v_fst_1697_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
v___y_1715_ = v___x_1727_;
goto v___jp_1714_;
}
}
}
else
{
lean_dec(v_fst_1697_);
v___y_1715_ = v_c_1359_;
goto v___jp_1714_;
}
}
case 1:
{
lean_object* v___x_1734_; 
lean_del_object(v___x_1704_);
lean_del_object(v___x_1699_);
lean_dec(v_snd_1695_);
v___x_1734_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1357_, v_info_1358_, v_fst_1697_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
lean_dec_ref(v_info_1358_);
if (lean_ptr_tag(v___x_1734_) == 0)
{
lean_object* v_a_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1760_; 
v_a_1735_ = lean_ctor_get(v___x_1734_, 0);
v_isSharedCheck_1760_ = !lean_is_exclusive(v___x_1734_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1737_ = v___x_1734_;
v_isShared_1738_ = v_isSharedCheck_1760_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_a_1735_);
lean_dec(v___x_1734_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1760_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___y_1740_; size_t v___x_1746_; size_t v___x_1747_; uint8_t v___x_1748_; 
v___x_1746_ = lean_ptr_addr(v_k_1678_);
v___x_1747_ = lean_ptr_addr(v_a_1735_);
v___x_1748_ = lean_usize_dec_eq(v___x_1746_, v___x_1747_);
if (v___x_1748_ == 0)
{
lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1755_; 
lean_inc(v_y_1677_);
lean_inc(v_i_1676_);
lean_inc(v_fvarId_1675_);
v_isSharedCheck_1755_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1755_ == 0)
{
lean_object* v_unused_1756_; lean_object* v_unused_1757_; lean_object* v_unused_1758_; lean_object* v_unused_1759_; 
v_unused_1756_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1756_);
v_unused_1757_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1757_);
v_unused_1758_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1758_);
v_unused_1759_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1759_);
v___x_1750_ = v_c_1359_;
v_isShared_1751_ = v_isSharedCheck_1755_;
goto v_resetjp_1749_;
}
else
{
lean_dec(v_c_1359_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1755_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
lean_object* v___x_1753_; 
if (v_isShared_1751_ == 0)
{
lean_ctor_set(v___x_1750_, 3, v_a_1735_);
v___x_1753_ = v___x_1750_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1754_; 
v_reuseFailAlloc_1754_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1754_, 0, v_fvarId_1675_);
lean_ctor_set(v_reuseFailAlloc_1754_, 1, v_i_1676_);
lean_ctor_set(v_reuseFailAlloc_1754_, 2, v_y_1677_);
lean_ctor_set(v_reuseFailAlloc_1754_, 3, v_a_1735_);
v___x_1753_ = v_reuseFailAlloc_1754_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
v___y_1740_ = v___x_1753_;
goto v___jp_1739_;
}
}
}
else
{
lean_dec(v_a_1735_);
v___y_1740_ = v_c_1359_;
goto v___jp_1739_;
}
v___jp_1739_:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1744_; 
v___x_1741_ = lean_box(v___x_1682_);
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___y_1740_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 0, v___x_1742_);
v___x_1744_ = v___x_1737_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1742_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
return v___x_1744_;
}
}
}
}
else
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1768_; 
lean_dec_ref_known(v_c_1359_, 4);
v_a_1761_ = lean_ctor_get(v___x_1734_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1734_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1763_ = v___x_1734_;
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1734_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1766_; 
if (v_isShared_1764_ == 0)
{
v___x_1766_ = v___x_1763_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_a_1761_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
}
case 2:
{
size_t v___x_1769_; size_t v___x_1770_; uint8_t v___x_1771_; 
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1769_ = lean_ptr_addr(v_k_1678_);
v___x_1770_ = lean_ptr_addr(v_fst_1697_);
v___x_1771_ = lean_usize_dec_eq(v___x_1769_, v___x_1770_);
if (v___x_1771_ == 0)
{
lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1778_; 
lean_inc(v_y_1677_);
lean_inc(v_i_1676_);
lean_inc(v_fvarId_1675_);
v_isSharedCheck_1778_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1778_ == 0)
{
lean_object* v_unused_1779_; lean_object* v_unused_1780_; lean_object* v_unused_1781_; lean_object* v_unused_1782_; 
v_unused_1779_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1779_);
v_unused_1780_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1780_);
v_unused_1781_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1781_);
v_unused_1782_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1782_);
v___x_1773_ = v_c_1359_;
v_isShared_1774_ = v_isSharedCheck_1778_;
goto v_resetjp_1772_;
}
else
{
lean_dec(v_c_1359_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1778_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1776_; 
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 3, v_fst_1697_);
v___x_1776_ = v___x_1773_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_fvarId_1675_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v_i_1676_);
lean_ctor_set(v_reuseFailAlloc_1777_, 2, v_y_1677_);
lean_ctor_set(v_reuseFailAlloc_1777_, 3, v_fst_1697_);
v___x_1776_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
v___y_1707_ = v___x_1776_;
goto v___jp_1706_;
}
}
}
else
{
lean_dec(v_fst_1697_);
v___y_1707_ = v_c_1359_;
goto v___jp_1706_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1706_:
{
lean_object* v___x_1709_; 
if (v_isShared_1700_ == 0)
{
lean_ctor_set(v___x_1699_, 0, v___y_1707_);
v___x_1709_ = v___x_1699_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v___y_1707_);
lean_ctor_set(v_reuseFailAlloc_1713_, 1, v_snd_1695_);
v___x_1709_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
lean_object* v___x_1711_; 
if (v_isShared_1705_ == 0)
{
lean_ctor_set(v___x_1704_, 0, v___x_1709_);
v___x_1711_ = v___x_1704_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v___x_1709_);
v___x_1711_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
return v___x_1711_;
}
}
}
v___jp_1714_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1716_ = lean_box(v___x_1682_);
v___x_1717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1717_, 0, v___y_1715_);
lean_ctor_set(v___x_1717_, 1, v___x_1716_);
v___x_1718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1718_, 0, v___x_1717_);
return v___x_1718_;
}
}
}
else
{
lean_object* v_a_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1791_; 
lean_del_object(v___x_1699_);
lean_dec(v_fst_1697_);
lean_dec(v_snd_1695_);
lean_dec_ref_known(v_c_1359_, 4);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_a_1784_ = lean_ctor_get(v___x_1701_, 0);
v_isSharedCheck_1791_ = !lean_is_exclusive(v___x_1701_);
if (v_isSharedCheck_1791_ == 0)
{
v___x_1786_ = v___x_1701_;
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_a_1784_);
lean_dec(v___x_1701_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v___x_1789_; 
if (v_isShared_1787_ == 0)
{
v___x_1789_ = v___x_1786_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v_a_1784_);
v___x_1789_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
return v___x_1789_;
}
}
}
}
}
else
{
lean_object* v_fst_1794_; size_t v___x_1795_; size_t v___x_1796_; uint8_t v___x_1797_; 
lean_dec_ref(v_instr_1680_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_fst_1794_ = lean_ctor_get(v_a_1684_, 0);
lean_inc(v_fst_1794_);
lean_dec(v_a_1684_);
v___x_1795_ = lean_ptr_addr(v_k_1678_);
v___x_1796_ = lean_ptr_addr(v_fst_1794_);
v___x_1797_ = lean_usize_dec_eq(v___x_1795_, v___x_1796_);
if (v___x_1797_ == 0)
{
lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1804_; 
lean_inc(v_y_1677_);
lean_inc(v_i_1676_);
lean_inc(v_fvarId_1675_);
v_isSharedCheck_1804_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1804_ == 0)
{
lean_object* v_unused_1805_; lean_object* v_unused_1806_; lean_object* v_unused_1807_; lean_object* v_unused_1808_; 
v_unused_1805_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1805_);
v_unused_1806_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1806_);
v_unused_1807_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1807_);
v_unused_1808_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1808_);
v___x_1799_ = v_c_1359_;
v_isShared_1800_ = v_isSharedCheck_1804_;
goto v_resetjp_1798_;
}
else
{
lean_dec(v_c_1359_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1804_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v___x_1802_; 
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 3, v_fst_1794_);
v___x_1802_ = v___x_1799_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v_fvarId_1675_);
lean_ctor_set(v_reuseFailAlloc_1803_, 1, v_i_1676_);
lean_ctor_set(v_reuseFailAlloc_1803_, 2, v_y_1677_);
lean_ctor_set(v_reuseFailAlloc_1803_, 3, v_fst_1794_);
v___x_1802_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
v___y_1689_ = v___x_1802_;
goto v___jp_1688_;
}
}
}
else
{
lean_dec(v_fst_1794_);
v___y_1689_ = v_c_1359_;
goto v___jp_1688_;
}
}
v___jp_1688_:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1693_; 
v___x_1690_ = lean_box(v___x_1682_);
v___x_1691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___y_1689_);
lean_ctor_set(v___x_1691_, 1, v___x_1690_);
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 0, v___x_1691_);
v___x_1693_ = v___x_1686_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v___x_1691_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
return v___x_1693_;
}
}
}
}
else
{
lean_dec_ref(v_instr_1680_);
lean_dec_ref_known(v_c_1359_, 4);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
return v___x_1683_;
}
}
else
{
lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; 
lean_dec_ref(v_instr_1680_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1810_ = lean_box(v___x_1682_);
v___x_1811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1811_, 0, v_c_1359_);
lean_ctor_set(v___x_1811_, 1, v___x_1810_);
v___x_1812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1812_, 0, v___x_1811_);
return v___x_1812_;
}
}
case 9:
{
lean_object* v_fvarId_1813_; lean_object* v_i_1814_; lean_object* v_offset_1815_; lean_object* v_y_1816_; lean_object* v_ty_1817_; lean_object* v_k_1818_; uint8_t v___x_1819_; lean_object* v_instr_1820_; uint8_t v___x_1821_; uint8_t v___x_1822_; 
v_fvarId_1813_ = lean_ctor_get(v_c_1359_, 0);
v_i_1814_ = lean_ctor_get(v_c_1359_, 1);
v_offset_1815_ = lean_ctor_get(v_c_1359_, 2);
v_y_1816_ = lean_ctor_get(v_c_1359_, 3);
v_ty_1817_ = lean_ctor_get(v_c_1359_, 4);
v_k_1818_ = lean_ctor_get(v_c_1359_, 5);
v___x_1819_ = 1;
v_instr_1820_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1819_, v_c_1359_);
lean_inc(v_x_1357_);
v___x_1821_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1820_, v_x_1357_);
v___x_1822_ = 1;
if (v___x_1821_ == 0)
{
lean_object* v___x_1823_; 
lean_inc_ref(v_k_1818_);
lean_inc_ref(v_info_1358_);
lean_inc(v_x_1357_);
v___x_1823_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1357_, v_info_1358_, v_k_1818_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1823_) == 0)
{
lean_object* v_a_1824_; lean_object* v___x_1826_; uint8_t v_isShared_1827_; uint8_t v_isSharedCheck_1957_; 
v_a_1824_ = lean_ctor_get(v___x_1823_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1823_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1826_ = v___x_1823_;
v_isShared_1827_ = v_isSharedCheck_1957_;
goto v_resetjp_1825_;
}
else
{
lean_inc(v_a_1824_);
lean_dec(v___x_1823_);
v___x_1826_ = lean_box(0);
v_isShared_1827_ = v_isSharedCheck_1957_;
goto v_resetjp_1825_;
}
v_resetjp_1825_:
{
lean_object* v___y_1829_; lean_object* v_snd_1835_; uint8_t v___x_1836_; 
v_snd_1835_ = lean_ctor_get(v_a_1824_, 1);
v___x_1836_ = lean_unbox(v_snd_1835_);
if (v___x_1836_ == 0)
{
lean_object* v_fst_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1938_; 
lean_inc(v_snd_1835_);
lean_del_object(v___x_1826_);
v_fst_1837_ = lean_ctor_get(v_a_1824_, 0);
v_isSharedCheck_1938_ = !lean_is_exclusive(v_a_1824_);
if (v_isSharedCheck_1938_ == 0)
{
lean_object* v_unused_1939_; 
v_unused_1939_ = lean_ctor_get(v_a_1824_, 1);
lean_dec(v_unused_1939_);
v___x_1839_ = v_a_1824_;
v_isShared_1840_ = v_isSharedCheck_1938_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_fst_1837_);
lean_dec(v_a_1824_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1938_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___x_1841_; 
lean_inc(v_x_1357_);
v___x_1841_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1820_, v_x_1357_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1841_) == 0)
{
lean_object* v_a_1842_; lean_object* v___x_1844_; uint8_t v_isShared_1845_; uint8_t v_isSharedCheck_1929_; 
v_a_1842_ = lean_ctor_get(v___x_1841_, 0);
v_isSharedCheck_1929_ = !lean_is_exclusive(v___x_1841_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1844_ = v___x_1841_;
v_isShared_1845_ = v_isSharedCheck_1929_;
goto v_resetjp_1843_;
}
else
{
lean_inc(v_a_1842_);
lean_dec(v___x_1841_);
v___x_1844_ = lean_box(0);
v_isShared_1845_ = v_isSharedCheck_1929_;
goto v_resetjp_1843_;
}
v_resetjp_1843_:
{
lean_object* v___y_1847_; lean_object* v___y_1855_; uint8_t v___x_1859_; 
v___x_1859_ = lean_unbox(v_a_1842_);
lean_dec(v_a_1842_);
switch(v___x_1859_)
{
case 0:
{
size_t v___x_1860_; size_t v___x_1861_; uint8_t v___x_1862_; 
lean_del_object(v___x_1844_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1835_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1860_ = lean_ptr_addr(v_k_1818_);
v___x_1861_ = lean_ptr_addr(v_fst_1837_);
v___x_1862_ = lean_usize_dec_eq(v___x_1860_, v___x_1861_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1869_; 
lean_inc_ref(v_ty_1817_);
lean_inc(v_y_1816_);
lean_inc(v_offset_1815_);
lean_inc(v_i_1814_);
lean_inc(v_fvarId_1813_);
v_isSharedCheck_1869_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1869_ == 0)
{
lean_object* v_unused_1870_; lean_object* v_unused_1871_; lean_object* v_unused_1872_; lean_object* v_unused_1873_; lean_object* v_unused_1874_; lean_object* v_unused_1875_; 
v_unused_1870_ = lean_ctor_get(v_c_1359_, 5);
lean_dec(v_unused_1870_);
v_unused_1871_ = lean_ctor_get(v_c_1359_, 4);
lean_dec(v_unused_1871_);
v_unused_1872_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1872_);
v_unused_1873_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1873_);
v_unused_1874_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1874_);
v_unused_1875_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1875_);
v___x_1864_ = v_c_1359_;
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
else
{
lean_dec(v_c_1359_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1869_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v___x_1867_; 
if (v_isShared_1865_ == 0)
{
lean_ctor_set(v___x_1864_, 5, v_fst_1837_);
v___x_1867_ = v___x_1864_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_fvarId_1813_);
lean_ctor_set(v_reuseFailAlloc_1868_, 1, v_i_1814_);
lean_ctor_set(v_reuseFailAlloc_1868_, 2, v_offset_1815_);
lean_ctor_set(v_reuseFailAlloc_1868_, 3, v_y_1816_);
lean_ctor_set(v_reuseFailAlloc_1868_, 4, v_ty_1817_);
lean_ctor_set(v_reuseFailAlloc_1868_, 5, v_fst_1837_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
v___y_1855_ = v___x_1867_;
goto v___jp_1854_;
}
}
}
else
{
lean_dec(v_fst_1837_);
v___y_1855_ = v_c_1359_;
goto v___jp_1854_;
}
}
case 1:
{
lean_object* v___x_1876_; 
lean_del_object(v___x_1844_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1835_);
v___x_1876_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1357_, v_info_1358_, v_fst_1837_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
lean_dec_ref(v_info_1358_);
if (lean_ptr_tag(v___x_1876_) == 0)
{
lean_object* v_a_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1904_; 
v_a_1877_ = lean_ctor_get(v___x_1876_, 0);
v_isSharedCheck_1904_ = !lean_is_exclusive(v___x_1876_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1879_ = v___x_1876_;
v_isShared_1880_ = v_isSharedCheck_1904_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_a_1877_);
lean_dec(v___x_1876_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1904_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
lean_object* v___y_1882_; size_t v___x_1888_; size_t v___x_1889_; uint8_t v___x_1890_; 
v___x_1888_ = lean_ptr_addr(v_k_1818_);
v___x_1889_ = lean_ptr_addr(v_a_1877_);
v___x_1890_ = lean_usize_dec_eq(v___x_1888_, v___x_1889_);
if (v___x_1890_ == 0)
{
lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1897_; 
lean_inc_ref(v_ty_1817_);
lean_inc(v_y_1816_);
lean_inc(v_offset_1815_);
lean_inc(v_i_1814_);
lean_inc(v_fvarId_1813_);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1897_ == 0)
{
lean_object* v_unused_1898_; lean_object* v_unused_1899_; lean_object* v_unused_1900_; lean_object* v_unused_1901_; lean_object* v_unused_1902_; lean_object* v_unused_1903_; 
v_unused_1898_ = lean_ctor_get(v_c_1359_, 5);
lean_dec(v_unused_1898_);
v_unused_1899_ = lean_ctor_get(v_c_1359_, 4);
lean_dec(v_unused_1899_);
v_unused_1900_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1900_);
v_unused_1901_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1901_);
v_unused_1902_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1902_);
v_unused_1903_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1903_);
v___x_1892_ = v_c_1359_;
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
else
{
lean_dec(v_c_1359_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1895_; 
if (v_isShared_1893_ == 0)
{
lean_ctor_set(v___x_1892_, 5, v_a_1877_);
v___x_1895_ = v___x_1892_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_fvarId_1813_);
lean_ctor_set(v_reuseFailAlloc_1896_, 1, v_i_1814_);
lean_ctor_set(v_reuseFailAlloc_1896_, 2, v_offset_1815_);
lean_ctor_set(v_reuseFailAlloc_1896_, 3, v_y_1816_);
lean_ctor_set(v_reuseFailAlloc_1896_, 4, v_ty_1817_);
lean_ctor_set(v_reuseFailAlloc_1896_, 5, v_a_1877_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
v___y_1882_ = v___x_1895_;
goto v___jp_1881_;
}
}
}
else
{
lean_dec(v_a_1877_);
v___y_1882_ = v_c_1359_;
goto v___jp_1881_;
}
v___jp_1881_:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1886_; 
v___x_1883_ = lean_box(v___x_1822_);
v___x_1884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1884_, 0, v___y_1882_);
lean_ctor_set(v___x_1884_, 1, v___x_1883_);
if (v_isShared_1880_ == 0)
{
lean_ctor_set(v___x_1879_, 0, v___x_1884_);
v___x_1886_ = v___x_1879_;
goto v_reusejp_1885_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v___x_1884_);
v___x_1886_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1885_;
}
v_reusejp_1885_:
{
return v___x_1886_;
}
}
}
}
else
{
lean_object* v_a_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1912_; 
lean_dec_ref_known(v_c_1359_, 6);
v_a_1905_ = lean_ctor_get(v___x_1876_, 0);
v_isSharedCheck_1912_ = !lean_is_exclusive(v___x_1876_);
if (v_isSharedCheck_1912_ == 0)
{
v___x_1907_ = v___x_1876_;
v_isShared_1908_ = v_isSharedCheck_1912_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_a_1905_);
lean_dec(v___x_1876_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1912_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v___x_1910_; 
if (v_isShared_1908_ == 0)
{
v___x_1910_ = v___x_1907_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v_a_1905_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
}
case 2:
{
size_t v___x_1913_; size_t v___x_1914_; uint8_t v___x_1915_; 
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1913_ = lean_ptr_addr(v_k_1818_);
v___x_1914_ = lean_ptr_addr(v_fst_1837_);
v___x_1915_ = lean_usize_dec_eq(v___x_1913_, v___x_1914_);
if (v___x_1915_ == 0)
{
lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1922_; 
lean_inc_ref(v_ty_1817_);
lean_inc(v_y_1816_);
lean_inc(v_offset_1815_);
lean_inc(v_i_1814_);
lean_inc(v_fvarId_1813_);
v_isSharedCheck_1922_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1922_ == 0)
{
lean_object* v_unused_1923_; lean_object* v_unused_1924_; lean_object* v_unused_1925_; lean_object* v_unused_1926_; lean_object* v_unused_1927_; lean_object* v_unused_1928_; 
v_unused_1923_ = lean_ctor_get(v_c_1359_, 5);
lean_dec(v_unused_1923_);
v_unused_1924_ = lean_ctor_get(v_c_1359_, 4);
lean_dec(v_unused_1924_);
v_unused_1925_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1925_);
v_unused_1926_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1926_);
v_unused_1927_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1927_);
v_unused_1928_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1928_);
v___x_1917_ = v_c_1359_;
v_isShared_1918_ = v_isSharedCheck_1922_;
goto v_resetjp_1916_;
}
else
{
lean_dec(v_c_1359_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1922_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1920_; 
if (v_isShared_1918_ == 0)
{
lean_ctor_set(v___x_1917_, 5, v_fst_1837_);
v___x_1920_ = v___x_1917_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_fvarId_1813_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v_i_1814_);
lean_ctor_set(v_reuseFailAlloc_1921_, 2, v_offset_1815_);
lean_ctor_set(v_reuseFailAlloc_1921_, 3, v_y_1816_);
lean_ctor_set(v_reuseFailAlloc_1921_, 4, v_ty_1817_);
lean_ctor_set(v_reuseFailAlloc_1921_, 5, v_fst_1837_);
v___x_1920_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
v___y_1847_ = v___x_1920_;
goto v___jp_1846_;
}
}
}
else
{
lean_dec(v_fst_1837_);
v___y_1847_ = v_c_1359_;
goto v___jp_1846_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1846_:
{
lean_object* v___x_1849_; 
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 0, v___y_1847_);
v___x_1849_ = v___x_1839_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v___y_1847_);
lean_ctor_set(v_reuseFailAlloc_1853_, 1, v_snd_1835_);
v___x_1849_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
lean_object* v___x_1851_; 
if (v_isShared_1845_ == 0)
{
lean_ctor_set(v___x_1844_, 0, v___x_1849_);
v___x_1851_ = v___x_1844_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v___x_1849_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
return v___x_1851_;
}
}
}
v___jp_1854_:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
v___x_1856_ = lean_box(v___x_1822_);
v___x_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___y_1855_);
lean_ctor_set(v___x_1857_, 1, v___x_1856_);
v___x_1858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1857_);
return v___x_1858_;
}
}
}
else
{
lean_object* v_a_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1937_; 
lean_del_object(v___x_1839_);
lean_dec(v_fst_1837_);
lean_dec(v_snd_1835_);
lean_dec_ref_known(v_c_1359_, 6);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_a_1930_ = lean_ctor_get(v___x_1841_, 0);
v_isSharedCheck_1937_ = !lean_is_exclusive(v___x_1841_);
if (v_isSharedCheck_1937_ == 0)
{
v___x_1932_ = v___x_1841_;
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_a_1930_);
lean_dec(v___x_1841_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v___x_1935_; 
if (v_isShared_1933_ == 0)
{
v___x_1935_ = v___x_1932_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_a_1930_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
return v___x_1935_;
}
}
}
}
}
else
{
lean_object* v_fst_1940_; size_t v___x_1941_; size_t v___x_1942_; uint8_t v___x_1943_; 
lean_dec_ref(v_instr_1820_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_fst_1940_ = lean_ctor_get(v_a_1824_, 0);
lean_inc(v_fst_1940_);
lean_dec(v_a_1824_);
v___x_1941_ = lean_ptr_addr(v_k_1818_);
v___x_1942_ = lean_ptr_addr(v_fst_1940_);
v___x_1943_ = lean_usize_dec_eq(v___x_1941_, v___x_1942_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1950_; 
lean_inc_ref(v_ty_1817_);
lean_inc(v_y_1816_);
lean_inc(v_offset_1815_);
lean_inc(v_i_1814_);
lean_inc(v_fvarId_1813_);
v_isSharedCheck_1950_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_1950_ == 0)
{
lean_object* v_unused_1951_; lean_object* v_unused_1952_; lean_object* v_unused_1953_; lean_object* v_unused_1954_; lean_object* v_unused_1955_; lean_object* v_unused_1956_; 
v_unused_1951_ = lean_ctor_get(v_c_1359_, 5);
lean_dec(v_unused_1951_);
v_unused_1952_ = lean_ctor_get(v_c_1359_, 4);
lean_dec(v_unused_1952_);
v_unused_1953_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_1953_);
v_unused_1954_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_1954_);
v_unused_1955_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_1955_);
v_unused_1956_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_1956_);
v___x_1945_ = v_c_1359_;
v_isShared_1946_ = v_isSharedCheck_1950_;
goto v_resetjp_1944_;
}
else
{
lean_dec(v_c_1359_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1950_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v___x_1948_; 
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 5, v_fst_1940_);
v___x_1948_ = v___x_1945_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v_fvarId_1813_);
lean_ctor_set(v_reuseFailAlloc_1949_, 1, v_i_1814_);
lean_ctor_set(v_reuseFailAlloc_1949_, 2, v_offset_1815_);
lean_ctor_set(v_reuseFailAlloc_1949_, 3, v_y_1816_);
lean_ctor_set(v_reuseFailAlloc_1949_, 4, v_ty_1817_);
lean_ctor_set(v_reuseFailAlloc_1949_, 5, v_fst_1940_);
v___x_1948_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
v___y_1829_ = v___x_1948_;
goto v___jp_1828_;
}
}
}
else
{
lean_dec(v_fst_1940_);
v___y_1829_ = v_c_1359_;
goto v___jp_1828_;
}
}
v___jp_1828_:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1833_; 
v___x_1830_ = lean_box(v___x_1822_);
v___x_1831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1831_, 0, v___y_1829_);
lean_ctor_set(v___x_1831_, 1, v___x_1830_);
if (v_isShared_1827_ == 0)
{
lean_ctor_set(v___x_1826_, 0, v___x_1831_);
v___x_1833_ = v___x_1826_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v___x_1831_);
v___x_1833_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
return v___x_1833_;
}
}
}
}
else
{
lean_dec_ref(v_instr_1820_);
lean_dec_ref_known(v_c_1359_, 6);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
return v___x_1823_;
}
}
else
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; 
lean_dec_ref(v_instr_1820_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_1958_ = lean_box(v___x_1822_);
v___x_1959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1959_, 0, v_c_1359_);
lean_ctor_set(v___x_1959_, 1, v___x_1958_);
v___x_1960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
return v___x_1960_;
}
}
case 14:
{
lean_object* v_results_1961_; lean_object* v_fn_1962_; lean_object* v_args_1963_; lean_object* v_k_1964_; uint8_t v___x_1965_; lean_object* v_instr_1966_; uint8_t v___x_1967_; uint8_t v___x_1968_; 
v_results_1961_ = lean_ctor_get(v_c_1359_, 0);
v_fn_1962_ = lean_ctor_get(v_c_1359_, 1);
v_args_1963_ = lean_ctor_get(v_c_1359_, 2);
v_k_1964_ = lean_ctor_get(v_c_1359_, 3);
v___x_1965_ = 1;
v_instr_1966_ = l_Lean_Compiler_LCNF_Code_toCodeDecl_x21(v___x_1965_, v_c_1359_);
lean_inc(v_x_1357_);
v___x_1967_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_isCtorUsing(v_instr_1966_, v_x_1357_);
v___x_1968_ = 1;
if (v___x_1967_ == 0)
{
lean_object* v___x_1969_; 
lean_inc_ref(v_k_1964_);
lean_inc_ref(v_info_1358_);
lean_inc(v_x_1357_);
v___x_1969_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_1357_, v_info_1358_, v_k_1964_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1969_) == 0)
{
lean_object* v_a_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_2095_; 
v_a_1970_ = lean_ctor_get(v___x_1969_, 0);
v_isSharedCheck_2095_ = !lean_is_exclusive(v___x_1969_);
if (v_isSharedCheck_2095_ == 0)
{
v___x_1972_ = v___x_1969_;
v_isShared_1973_ = v_isSharedCheck_2095_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_a_1970_);
lean_dec(v___x_1969_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_2095_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___y_1975_; lean_object* v_snd_1981_; uint8_t v___x_1982_; 
v_snd_1981_ = lean_ctor_get(v_a_1970_, 1);
v___x_1982_ = lean_unbox(v_snd_1981_);
if (v___x_1982_ == 0)
{
lean_object* v_fst_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_2078_; 
lean_inc(v_snd_1981_);
lean_del_object(v___x_1972_);
v_fst_1983_ = lean_ctor_get(v_a_1970_, 0);
v_isSharedCheck_2078_ = !lean_is_exclusive(v_a_1970_);
if (v_isSharedCheck_2078_ == 0)
{
lean_object* v_unused_2079_; 
v_unused_2079_ = lean_ctor_get(v_a_1970_, 1);
lean_dec(v_unused_2079_);
v___x_1985_ = v_a_1970_;
v_isShared_1986_ = v_isSharedCheck_2078_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_fst_1983_);
lean_dec(v_a_1970_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_2078_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1987_; 
lean_inc(v_x_1357_);
v___x_1987_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_classifyUse(v_instr_1966_, v_x_1357_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_1987_) == 0)
{
lean_object* v_a_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2069_; 
v_a_1988_ = lean_ctor_get(v___x_1987_, 0);
v_isSharedCheck_2069_ = !lean_is_exclusive(v___x_1987_);
if (v_isSharedCheck_2069_ == 0)
{
v___x_1990_ = v___x_1987_;
v_isShared_1991_ = v_isSharedCheck_2069_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_a_1988_);
lean_dec(v___x_1987_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2069_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___y_1993_; lean_object* v___y_2001_; uint8_t v___x_2005_; 
v___x_2005_ = lean_unbox(v_a_1988_);
lean_dec(v_a_1988_);
switch(v___x_2005_)
{
case 0:
{
size_t v___x_2006_; size_t v___x_2007_; uint8_t v___x_2008_; 
lean_del_object(v___x_1990_);
lean_del_object(v___x_1985_);
lean_dec(v_snd_1981_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_2006_ = lean_ptr_addr(v_k_1964_);
v___x_2007_ = lean_ptr_addr(v_fst_1983_);
v___x_2008_ = lean_usize_dec_eq(v___x_2006_, v___x_2007_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2015_; 
lean_inc_ref(v_args_1963_);
lean_inc(v_fn_1962_);
lean_inc_ref(v_results_1961_);
v_isSharedCheck_2015_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_2015_ == 0)
{
lean_object* v_unused_2016_; lean_object* v_unused_2017_; lean_object* v_unused_2018_; lean_object* v_unused_2019_; 
v_unused_2016_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_2016_);
v_unused_2017_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_2017_);
v_unused_2018_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_2018_);
v_unused_2019_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_2019_);
v___x_2010_ = v_c_1359_;
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
else
{
lean_dec(v_c_1359_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2013_; 
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 3, v_fst_1983_);
v___x_2013_ = v___x_2010_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v_results_1961_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_fn_1962_);
lean_ctor_set(v_reuseFailAlloc_2014_, 2, v_args_1963_);
lean_ctor_set(v_reuseFailAlloc_2014_, 3, v_fst_1983_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
v___y_2001_ = v___x_2013_;
goto v___jp_2000_;
}
}
}
else
{
lean_dec(v_fst_1983_);
v___y_2001_ = v_c_1359_;
goto v___jp_2000_;
}
}
case 1:
{
lean_object* v___x_2020_; 
lean_del_object(v___x_1990_);
lean_del_object(v___x_1985_);
lean_dec(v_snd_1981_);
v___x_2020_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_1357_, v_info_1358_, v_fst_1983_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
lean_dec_ref(v_info_1358_);
if (lean_ptr_tag(v___x_2020_) == 0)
{
lean_object* v_a_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2046_; 
v_a_2021_ = lean_ctor_get(v___x_2020_, 0);
v_isSharedCheck_2046_ = !lean_is_exclusive(v___x_2020_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_2023_ = v___x_2020_;
v_isShared_2024_ = v_isSharedCheck_2046_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_a_2021_);
lean_dec(v___x_2020_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2046_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v___y_2026_; size_t v___x_2032_; size_t v___x_2033_; uint8_t v___x_2034_; 
v___x_2032_ = lean_ptr_addr(v_k_1964_);
v___x_2033_ = lean_ptr_addr(v_a_2021_);
v___x_2034_ = lean_usize_dec_eq(v___x_2032_, v___x_2033_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2041_; 
lean_inc_ref(v_args_1963_);
lean_inc(v_fn_1962_);
lean_inc_ref(v_results_1961_);
v_isSharedCheck_2041_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_2041_ == 0)
{
lean_object* v_unused_2042_; lean_object* v_unused_2043_; lean_object* v_unused_2044_; lean_object* v_unused_2045_; 
v_unused_2042_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_2042_);
v_unused_2043_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_2043_);
v_unused_2044_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_2044_);
v_unused_2045_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_2045_);
v___x_2036_ = v_c_1359_;
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
else
{
lean_dec(v_c_1359_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2039_; 
if (v_isShared_2037_ == 0)
{
lean_ctor_set(v___x_2036_, 3, v_a_2021_);
v___x_2039_ = v___x_2036_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_results_1961_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_fn_1962_);
lean_ctor_set(v_reuseFailAlloc_2040_, 2, v_args_1963_);
lean_ctor_set(v_reuseFailAlloc_2040_, 3, v_a_2021_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
v___y_2026_ = v___x_2039_;
goto v___jp_2025_;
}
}
}
else
{
lean_dec(v_a_2021_);
v___y_2026_ = v_c_1359_;
goto v___jp_2025_;
}
v___jp_2025_:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2030_; 
v___x_2027_ = lean_box(v___x_1968_);
v___x_2028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2028_, 0, v___y_2026_);
lean_ctor_set(v___x_2028_, 1, v___x_2027_);
if (v_isShared_2024_ == 0)
{
lean_ctor_set(v___x_2023_, 0, v___x_2028_);
v___x_2030_ = v___x_2023_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v___x_2028_);
v___x_2030_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
return v___x_2030_;
}
}
}
}
else
{
lean_object* v_a_2047_; lean_object* v___x_2049_; uint8_t v_isShared_2050_; uint8_t v_isSharedCheck_2054_; 
lean_dec_ref_known(v_c_1359_, 4);
v_a_2047_ = lean_ctor_get(v___x_2020_, 0);
v_isSharedCheck_2054_ = !lean_is_exclusive(v___x_2020_);
if (v_isSharedCheck_2054_ == 0)
{
v___x_2049_ = v___x_2020_;
v_isShared_2050_ = v_isSharedCheck_2054_;
goto v_resetjp_2048_;
}
else
{
lean_inc(v_a_2047_);
lean_dec(v___x_2020_);
v___x_2049_ = lean_box(0);
v_isShared_2050_ = v_isSharedCheck_2054_;
goto v_resetjp_2048_;
}
v_resetjp_2048_:
{
lean_object* v___x_2052_; 
if (v_isShared_2050_ == 0)
{
v___x_2052_ = v___x_2049_;
goto v_reusejp_2051_;
}
else
{
lean_object* v_reuseFailAlloc_2053_; 
v_reuseFailAlloc_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2053_, 0, v_a_2047_);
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
case 2:
{
size_t v___x_2055_; size_t v___x_2056_; uint8_t v___x_2057_; 
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_2055_ = lean_ptr_addr(v_k_1964_);
v___x_2056_ = lean_ptr_addr(v_fst_1983_);
v___x_2057_ = lean_usize_dec_eq(v___x_2055_, v___x_2056_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2064_; 
lean_inc_ref(v_args_1963_);
lean_inc(v_fn_1962_);
lean_inc_ref(v_results_1961_);
v_isSharedCheck_2064_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_2064_ == 0)
{
lean_object* v_unused_2065_; lean_object* v_unused_2066_; lean_object* v_unused_2067_; lean_object* v_unused_2068_; 
v_unused_2065_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_2065_);
v_unused_2066_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_2066_);
v_unused_2067_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_2067_);
v_unused_2068_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_2068_);
v___x_2059_ = v_c_1359_;
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
else
{
lean_dec(v_c_1359_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2062_; 
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 3, v_fst_1983_);
v___x_2062_ = v___x_2059_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_results_1961_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v_fn_1962_);
lean_ctor_set(v_reuseFailAlloc_2063_, 2, v_args_1963_);
lean_ctor_set(v_reuseFailAlloc_2063_, 3, v_fst_1983_);
v___x_2062_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
v___y_1993_ = v___x_2062_;
goto v___jp_1992_;
}
}
}
else
{
lean_dec(v_fst_1983_);
v___y_1993_ = v_c_1359_;
goto v___jp_1992_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1992_:
{
lean_object* v___x_1995_; 
if (v_isShared_1986_ == 0)
{
lean_ctor_set(v___x_1985_, 0, v___y_1993_);
v___x_1995_ = v___x_1985_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v___y_1993_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v_snd_1981_);
v___x_1995_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1997_; 
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v___x_1995_);
v___x_1997_ = v___x_1990_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v___x_1995_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
v___jp_2000_:
{
lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2002_ = lean_box(v___x_1968_);
v___x_2003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2003_, 0, v___y_2001_);
lean_ctor_set(v___x_2003_, 1, v___x_2002_);
v___x_2004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2004_, 0, v___x_2003_);
return v___x_2004_;
}
}
}
else
{
lean_object* v_a_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2077_; 
lean_del_object(v___x_1985_);
lean_dec(v_fst_1983_);
lean_dec(v_snd_1981_);
lean_dec_ref_known(v_c_1359_, 4);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_a_2070_ = lean_ctor_get(v___x_1987_, 0);
v_isSharedCheck_2077_ = !lean_is_exclusive(v___x_1987_);
if (v_isSharedCheck_2077_ == 0)
{
v___x_2072_ = v___x_1987_;
v_isShared_2073_ = v_isSharedCheck_2077_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_a_2070_);
lean_dec(v___x_1987_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2077_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
lean_object* v___x_2075_; 
if (v_isShared_2073_ == 0)
{
v___x_2075_ = v___x_2072_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v_a_2070_);
v___x_2075_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
return v___x_2075_;
}
}
}
}
}
else
{
lean_object* v_fst_2080_; size_t v___x_2081_; size_t v___x_2082_; uint8_t v___x_2083_; 
lean_dec_ref(v_instr_1966_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v_fst_2080_ = lean_ctor_get(v_a_1970_, 0);
lean_inc(v_fst_2080_);
lean_dec(v_a_1970_);
v___x_2081_ = lean_ptr_addr(v_k_1964_);
v___x_2082_ = lean_ptr_addr(v_fst_2080_);
v___x_2083_ = lean_usize_dec_eq(v___x_2081_, v___x_2082_);
if (v___x_2083_ == 0)
{
lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2090_; 
lean_inc_ref(v_args_1963_);
lean_inc(v_fn_1962_);
lean_inc_ref(v_results_1961_);
v_isSharedCheck_2090_ = !lean_is_exclusive(v_c_1359_);
if (v_isSharedCheck_2090_ == 0)
{
lean_object* v_unused_2091_; lean_object* v_unused_2092_; lean_object* v_unused_2093_; lean_object* v_unused_2094_; 
v_unused_2091_ = lean_ctor_get(v_c_1359_, 3);
lean_dec(v_unused_2091_);
v_unused_2092_ = lean_ctor_get(v_c_1359_, 2);
lean_dec(v_unused_2092_);
v_unused_2093_ = lean_ctor_get(v_c_1359_, 1);
lean_dec(v_unused_2093_);
v_unused_2094_ = lean_ctor_get(v_c_1359_, 0);
lean_dec(v_unused_2094_);
v___x_2085_ = v_c_1359_;
v_isShared_2086_ = v_isSharedCheck_2090_;
goto v_resetjp_2084_;
}
else
{
lean_dec(v_c_1359_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2090_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2088_; 
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 3, v_fst_2080_);
v___x_2088_ = v___x_2085_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v_results_1961_);
lean_ctor_set(v_reuseFailAlloc_2089_, 1, v_fn_1962_);
lean_ctor_set(v_reuseFailAlloc_2089_, 2, v_args_1963_);
lean_ctor_set(v_reuseFailAlloc_2089_, 3, v_fst_2080_);
v___x_2088_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
v___y_1975_ = v___x_2088_;
goto v___jp_1974_;
}
}
}
else
{
lean_dec(v_fst_2080_);
v___y_1975_ = v_c_1359_;
goto v___jp_1974_;
}
}
v___jp_1974_:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1979_; 
v___x_1976_ = lean_box(v___x_1968_);
v___x_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___y_1975_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 0, v___x_1977_);
v___x_1979_ = v___x_1972_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v___x_1977_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
}
}
else
{
lean_dec_ref(v_instr_1966_);
lean_dec_ref_known(v_c_1359_, 4);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
return v___x_1969_;
}
}
else
{
lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; 
lean_dec_ref(v_instr_1966_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_2096_ = lean_box(v___x_1968_);
v___x_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2097_, 0, v_c_1359_);
lean_ctor_set(v___x_2097_, 1, v___x_2096_);
v___x_2098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2097_);
return v___x_2098_;
}
}
case 15:
{
lean_object* v___x_2099_; 
lean_dec_ref(v_info_1358_);
lean_inc_ref(v_c_1359_);
v___x_2099_ = l_Lean_Compiler_LCNF_Code_isFVarLiveIn(v_c_1359_, v_x_1357_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
if (lean_ptr_tag(v___x_2099_) == 0)
{
lean_object* v_a_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2108_; 
v_a_2100_ = lean_ctor_get(v___x_2099_, 0);
v_isSharedCheck_2108_ = !lean_is_exclusive(v___x_2099_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2102_ = v___x_2099_;
v_isShared_2103_ = v_isSharedCheck_2108_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_a_2100_);
lean_dec(v___x_2099_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2108_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2104_; lean_object* v___x_2106_; 
v___x_2104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2104_, 0, v_c_1359_);
lean_ctor_set(v___x_2104_, 1, v_a_2100_);
if (v_isShared_2103_ == 0)
{
lean_ctor_set(v___x_2102_, 0, v___x_2104_);
v___x_2106_ = v___x_2102_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v___x_2104_);
v___x_2106_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
return v___x_2106_;
}
}
}
else
{
lean_object* v_a_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2116_; 
lean_dec_ref_known(v_c_1359_, 1);
v_a_2109_ = lean_ctor_get(v___x_2099_, 0);
v_isSharedCheck_2116_ = !lean_is_exclusive(v___x_2099_);
if (v_isSharedCheck_2116_ == 0)
{
v___x_2111_ = v___x_2099_;
v_isShared_2112_ = v_isSharedCheck_2116_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_a_2109_);
lean_dec(v___x_2099_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2116_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v___x_2114_; 
if (v_isShared_2112_ == 0)
{
v___x_2114_ = v___x_2111_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v_a_2109_);
v___x_2114_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
return v___x_2114_;
}
}
}
}
default: 
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
lean_dec_ref(v_c_1359_);
lean_dec_ref(v_info_1358_);
lean_dec(v_x_1357_);
v___x_2117_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___closed__1);
v___x_2118_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3(v___x_2117_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
return v___x_2118_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(lean_object* v_x_2119_, lean_object* v_info_2120_, lean_object* v_c_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_){
_start:
{
lean_object* v___x_2128_; 
lean_inc_ref(v_info_2120_);
lean_inc(v_x_2119_);
v___x_2128_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_2119_, v_info_2120_, v_c_2121_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
if (lean_ptr_tag(v___x_2128_) == 0)
{
lean_object* v_a_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2141_; 
v_a_2129_ = lean_ctor_get(v___x_2128_, 0);
v_isSharedCheck_2141_ = !lean_is_exclusive(v___x_2128_);
if (v_isSharedCheck_2141_ == 0)
{
v___x_2131_ = v___x_2128_;
v_isShared_2132_ = v_isSharedCheck_2141_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_a_2129_);
lean_dec(v___x_2128_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2141_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v_snd_2133_; uint8_t v___x_2134_; 
v_snd_2133_ = lean_ctor_get(v_a_2129_, 1);
v___x_2134_ = lean_unbox(v_snd_2133_);
if (v___x_2134_ == 0)
{
lean_object* v_fst_2135_; lean_object* v___x_2136_; 
lean_del_object(v___x_2131_);
v_fst_2135_ = lean_ctor_get(v_a_2129_, 0);
lean_inc(v_fst_2135_);
lean_dec(v_a_2129_);
v___x_2136_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S(v_x_2119_, v_info_2120_, v_fst_2135_, v_a_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
lean_dec_ref(v_info_2120_);
return v___x_2136_;
}
else
{
lean_object* v_fst_2137_; lean_object* v___x_2139_; 
lean_dec_ref(v_info_2120_);
lean_dec(v_x_2119_);
v_fst_2137_ = lean_ctor_get(v_a_2129_, 0);
lean_inc(v_fst_2137_);
lean_dec(v_a_2129_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 0, v_fst_2137_);
v___x_2139_ = v___x_2131_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v_fst_2137_);
v___x_2139_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
return v___x_2139_;
}
}
}
}
else
{
lean_object* v_a_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2149_; 
lean_dec_ref(v_info_2120_);
lean_dec(v_x_2119_);
v_a_2142_ = lean_ctor_get(v___x_2128_, 0);
v_isSharedCheck_2149_ = !lean_is_exclusive(v___x_2128_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2144_ = v___x_2128_;
v_isShared_2145_ = v_isSharedCheck_2149_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_a_2142_);
lean_dec(v___x_2128_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2149_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2147_; 
if (v_isShared_2145_ == 0)
{
v___x_2147_ = v___x_2144_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v_a_2142_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
return v___x_2147_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1___boxed(lean_object* v_x_2150_, lean_object* v_info_2151_, lean_object* v_i_2152_, lean_object* v_as_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_){
_start:
{
lean_object* v_res_2160_; 
v_res_2160_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__1(v_x_2150_, v_info_2151_, v_i_2152_, v_as_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec_ref(v___y_2154_);
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go___boxed(lean_object* v_x_2161_, lean_object* v_info_2162_, lean_object* v_c_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_){
_start:
{
lean_object* v_res_2170_; 
v_res_2170_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go(v_x_2161_, v_info_2162_, v_c_2163_, v_a_2164_, v_a_2165_, v_a_2166_, v_a_2167_, v_a_2168_);
lean_dec(v_a_2168_);
lean_dec_ref(v_a_2167_);
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
lean_dec_ref(v_a_2164_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(uint8_t v_pu_2171_, lean_object* v_alt_2172_, lean_object* v_f_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
lean_object* v___x_2180_; 
v___x_2180_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_alt_2172_, v_f_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_);
return v___x_2180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___boxed(lean_object* v_pu_2181_, lean_object* v_alt_2182_, lean_object* v_f_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_){
_start:
{
uint8_t v_pu_boxed_2190_; lean_object* v_res_2191_; 
v_pu_boxed_2190_ = lean_unbox(v_pu_2181_);
v_res_2191_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0(v_pu_boxed_2190_, v_alt_2182_, v_f_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_);
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
lean_dec(v___y_2186_);
lean_dec_ref(v___y_2185_);
lean_dec_ref(v___y_2184_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(lean_object* v_msg_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v_toApplicative_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2235_; 
v___x_2199_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_2200_ = l_StateRefT_x27_instMonad___redArg(v___x_2199_);
v_toApplicative_2201_ = lean_ctor_get(v___x_2200_, 0);
v_isSharedCheck_2235_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2235_ == 0)
{
lean_object* v_unused_2236_; 
v_unused_2236_ = lean_ctor_get(v___x_2200_, 1);
lean_dec(v_unused_2236_);
v___x_2203_ = v___x_2200_;
v_isShared_2204_ = v_isSharedCheck_2235_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_toApplicative_2201_);
lean_dec(v___x_2200_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2235_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v_toFunctor_2205_; lean_object* v_toSeq_2206_; lean_object* v_toSeqLeft_2207_; lean_object* v_toSeqRight_2208_; lean_object* v___x_2210_; uint8_t v_isShared_2211_; uint8_t v_isSharedCheck_2233_; 
v_toFunctor_2205_ = lean_ctor_get(v_toApplicative_2201_, 0);
v_toSeq_2206_ = lean_ctor_get(v_toApplicative_2201_, 2);
v_toSeqLeft_2207_ = lean_ctor_get(v_toApplicative_2201_, 3);
v_toSeqRight_2208_ = lean_ctor_get(v_toApplicative_2201_, 4);
v_isSharedCheck_2233_ = !lean_is_exclusive(v_toApplicative_2201_);
if (v_isSharedCheck_2233_ == 0)
{
lean_object* v_unused_2234_; 
v_unused_2234_ = lean_ctor_get(v_toApplicative_2201_, 1);
lean_dec(v_unused_2234_);
v___x_2210_ = v_toApplicative_2201_;
v_isShared_2211_ = v_isSharedCheck_2233_;
goto v_resetjp_2209_;
}
else
{
lean_inc(v_toSeqRight_2208_);
lean_inc(v_toSeqLeft_2207_);
lean_inc(v_toSeq_2206_);
lean_inc(v_toFunctor_2205_);
lean_dec(v_toApplicative_2201_);
v___x_2210_ = lean_box(0);
v_isShared_2211_ = v_isSharedCheck_2233_;
goto v_resetjp_2209_;
}
v_resetjp_2209_:
{
lean_object* v___f_2212_; lean_object* v___f_2213_; lean_object* v___f_2214_; lean_object* v___f_2215_; lean_object* v___x_2216_; lean_object* v___f_2217_; lean_object* v___f_2218_; lean_object* v___f_2219_; lean_object* v___x_2221_; 
v___f_2212_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_2213_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_2205_);
v___f_2214_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2214_, 0, v_toFunctor_2205_);
v___f_2215_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2215_, 0, v_toFunctor_2205_);
v___x_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___f_2214_);
lean_ctor_set(v___x_2216_, 1, v___f_2215_);
v___f_2217_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2217_, 0, v_toSeqRight_2208_);
v___f_2218_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2218_, 0, v_toSeqLeft_2207_);
v___f_2219_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2219_, 0, v_toSeq_2206_);
if (v_isShared_2211_ == 0)
{
lean_ctor_set(v___x_2210_, 4, v___f_2217_);
lean_ctor_set(v___x_2210_, 3, v___f_2218_);
lean_ctor_set(v___x_2210_, 2, v___f_2219_);
lean_ctor_set(v___x_2210_, 1, v___f_2212_);
lean_ctor_set(v___x_2210_, 0, v___x_2216_);
v___x_2221_ = v___x_2210_;
goto v_reusejp_2220_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v___x_2216_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v___f_2212_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v___f_2219_);
lean_ctor_set(v_reuseFailAlloc_2232_, 3, v___f_2218_);
lean_ctor_set(v_reuseFailAlloc_2232_, 4, v___f_2217_);
v___x_2221_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2220_;
}
v_reusejp_2220_:
{
lean_object* v___x_2223_; 
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 1, v___f_2213_);
lean_ctor_set(v___x_2203_, 0, v___x_2221_);
v___x_2223_ = v___x_2203_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v___x_2221_);
lean_ctor_set(v_reuseFailAlloc_2231_, 1, v___f_2213_);
v___x_2223_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___f_2227_; lean_object* v___f_2228_; lean_object* v___x_4375__overap_2229_; lean_object* v___x_2230_; 
v___x_2224_ = l_StateRefT_x27_instMonad___redArg(v___x_2223_);
v___x_2225_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__0___closed__0);
v___x_2226_ = l_instInhabitedOfMonad___redArg(v___x_2224_, v___x_2225_);
v___f_2227_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2227_, 0, v___x_2226_);
v___f_2228_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2228_, 0, v___f_2227_);
v___x_4375__overap_2229_ = lean_panic_fn_borrowed(v___f_2228_, v_msg_2192_);
lean_dec_ref(v___f_2228_);
lean_inc(v___y_2197_);
lean_inc_ref(v___y_2196_);
lean_inc(v___y_2195_);
lean_inc_ref(v___y_2194_);
lean_inc_ref(v___y_2193_);
v___x_2230_ = lean_apply_6(v___x_4375__overap_2229_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, lean_box(0));
return v___x_2230_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4___boxed(lean_object* v_msg_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v_res_2244_; 
v_res_2244_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(v_msg_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_);
lean_dec(v___y_2242_);
lean_dec_ref(v___y_2241_);
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec_ref(v___y_2238_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(lean_object* v_a_2245_, lean_object* v_fallback_2246_, lean_object* v_x_2247_){
_start:
{
if (!lean_is_scalar(v_x_2247_))
{
lean_object* v_key_2248_; lean_object* v_value_2249_; lean_object* v_tail_2250_; uint8_t v___x_2251_; 
v_key_2248_ = lean_ctor_get(v_x_2247_, 0);
v_value_2249_ = lean_ctor_get(v_x_2247_, 1);
v_tail_2250_ = lean_ctor_get(v_x_2247_, 2);
v___x_2251_ = l_Lean_instBEqFVarId_beq(v_key_2248_, v_a_2245_);
if (v___x_2251_ == 0)
{
v_x_2247_ = v_tail_2250_;
goto _start;
}
else
{
lean_inc(v_value_2249_);
return v_value_2249_;
}
}
else
{
lean_inc(v_fallback_2246_);
return v_fallback_2246_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg___boxed(lean_object* v_a_2253_, lean_object* v_fallback_2254_, lean_object* v_x_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_2253_, v_fallback_2254_, v_x_2255_);
lean_dec(v_x_2255_);
lean_dec(v_fallback_2254_);
lean_dec(v_a_2253_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(lean_object* v_m_2257_, lean_object* v_a_2258_, lean_object* v_fallback_2259_){
_start:
{
lean_object* v_buckets_2260_; lean_object* v___x_2261_; uint64_t v___x_2262_; uint64_t v___x_2263_; uint64_t v___x_2264_; uint64_t v_fold_2265_; uint64_t v___x_2266_; uint64_t v___x_2267_; uint64_t v___x_2268_; size_t v___x_2269_; size_t v___x_2270_; size_t v___x_2271_; size_t v___x_2272_; size_t v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v_buckets_2260_ = lean_ctor_get(v_m_2257_, 1);
v___x_2261_ = lean_array_get_size(v_buckets_2260_);
v___x_2262_ = l_Lean_instHashableFVarId_hash(v_a_2258_);
v___x_2263_ = 32ULL;
v___x_2264_ = lean_uint64_shift_right(v___x_2262_, v___x_2263_);
v_fold_2265_ = lean_uint64_xor(v___x_2262_, v___x_2264_);
v___x_2266_ = 16ULL;
v___x_2267_ = lean_uint64_shift_right(v_fold_2265_, v___x_2266_);
v___x_2268_ = lean_uint64_xor(v_fold_2265_, v___x_2267_);
v___x_2269_ = lean_uint64_to_usize(v___x_2268_);
v___x_2270_ = lean_usize_of_nat(v___x_2261_);
v___x_2271_ = ((size_t)1ULL);
v___x_2272_ = lean_usize_sub(v___x_2270_, v___x_2271_);
v___x_2273_ = lean_usize_land(v___x_2269_, v___x_2272_);
v___x_2274_ = lean_array_uget_borrowed(v_buckets_2260_, v___x_2273_);
v___x_2275_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_2258_, v_fallback_2259_, v___x_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg___boxed(lean_object* v_m_2276_, lean_object* v_a_2277_, lean_object* v_fallback_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_m_2276_, v_a_2277_, v_fallback_2278_);
lean_dec(v_fallback_2278_);
lean_dec(v_a_2277_);
lean_dec_ref(v_m_2276_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_x_2280_, lean_object* v_x_2281_, lean_object* v_x_2282_, lean_object* v_x_2283_){
_start:
{
lean_object* v_ks_2284_; lean_object* v_vs_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2309_; 
v_ks_2284_ = lean_ctor_get(v_x_2280_, 0);
v_vs_2285_ = lean_ctor_get(v_x_2280_, 1);
v_isSharedCheck_2309_ = !lean_is_exclusive(v_x_2280_);
if (v_isSharedCheck_2309_ == 0)
{
v___x_2287_ = v_x_2280_;
v_isShared_2288_ = v_isSharedCheck_2309_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_vs_2285_);
lean_inc(v_ks_2284_);
lean_dec(v_x_2280_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2309_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2289_ = lean_array_get_size(v_ks_2284_);
v___x_2290_ = lean_nat_dec_lt(v_x_2281_, v___x_2289_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2294_; 
lean_dec(v_x_2281_);
v___x_2291_ = lean_array_push(v_ks_2284_, v_x_2282_);
v___x_2292_ = lean_array_push(v_vs_2285_, v_x_2283_);
if (v_isShared_2288_ == 0)
{
lean_ctor_set(v___x_2287_, 1, v___x_2292_);
lean_ctor_set(v___x_2287_, 0, v___x_2291_);
v___x_2294_ = v___x_2287_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v___x_2291_);
lean_ctor_set(v_reuseFailAlloc_2295_, 1, v___x_2292_);
v___x_2294_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
return v___x_2294_;
}
}
else
{
lean_object* v_k_x27_2296_; uint8_t v___x_2297_; 
v_k_x27_2296_ = lean_array_fget_borrowed(v_ks_2284_, v_x_2281_);
v___x_2297_ = l_Lean_instBEqFVarId_beq(v_x_2282_, v_k_x27_2296_);
if (v___x_2297_ == 0)
{
lean_object* v___x_2299_; 
if (v_isShared_2288_ == 0)
{
v___x_2299_ = v___x_2287_;
goto v_reusejp_2298_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v_ks_2284_);
lean_ctor_set(v_reuseFailAlloc_2303_, 1, v_vs_2285_);
v___x_2299_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2298_;
}
v_reusejp_2298_:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = lean_unsigned_to_nat(1u);
v___x_2301_ = lean_nat_add(v_x_2281_, v___x_2300_);
lean_dec(v_x_2281_);
v_x_2280_ = v___x_2299_;
v_x_2281_ = v___x_2301_;
goto _start;
}
}
else
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2307_; 
v___x_2304_ = lean_array_fset(v_ks_2284_, v_x_2281_, v_x_2282_);
v___x_2305_ = lean_array_fset(v_vs_2285_, v_x_2281_, v_x_2283_);
lean_dec(v_x_2281_);
if (v_isShared_2288_ == 0)
{
lean_ctor_set(v___x_2287_, 1, v___x_2305_);
lean_ctor_set(v___x_2287_, 0, v___x_2304_);
v___x_2307_ = v___x_2287_;
goto v_reusejp_2306_;
}
else
{
lean_object* v_reuseFailAlloc_2308_; 
v_reuseFailAlloc_2308_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2308_, 0, v___x_2304_);
lean_ctor_set(v_reuseFailAlloc_2308_, 1, v___x_2305_);
v___x_2307_ = v_reuseFailAlloc_2308_;
goto v_reusejp_2306_;
}
v_reusejp_2306_:
{
return v___x_2307_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(lean_object* v_n_2310_, lean_object* v_k_2311_, lean_object* v_v_2312_){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = lean_unsigned_to_nat(0u);
v___x_2314_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(v_n_2310_, v___x_2313_, v_k_2311_, v_v_2312_);
return v___x_2314_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2315_; 
v___x_2315_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(lean_object* v_x_2316_, size_t v_x_2317_, size_t v_x_2318_, lean_object* v_x_2319_, lean_object* v_x_2320_){
_start:
{
if (lean_ptr_tag(v_x_2316_) == 0)
{
lean_object* v_es_2321_; size_t v___x_2322_; size_t v___x_2323_; lean_object* v_j_2324_; lean_object* v___x_2325_; uint8_t v___x_2326_; 
v_es_2321_ = lean_ctor_get(v_x_2316_, 0);
v___x_2322_ = ((size_t)31ULL);
v___x_2323_ = lean_usize_land(v_x_2317_, v___x_2322_);
v_j_2324_ = lean_usize_to_nat(v___x_2323_);
v___x_2325_ = lean_array_get_size(v_es_2321_);
v___x_2326_ = lean_nat_dec_lt(v_j_2324_, v___x_2325_);
if (v___x_2326_ == 0)
{
lean_dec(v_j_2324_);
lean_dec(v_x_2320_);
lean_dec(v_x_2319_);
return v_x_2316_;
}
else
{
lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2366_; 
lean_inc_ref(v_es_2321_);
v_isSharedCheck_2366_ = !lean_is_exclusive(v_x_2316_);
if (v_isSharedCheck_2366_ == 0)
{
lean_object* v_unused_2367_; 
v_unused_2367_ = lean_ctor_get(v_x_2316_, 0);
lean_dec(v_unused_2367_);
v___x_2328_ = v_x_2316_;
v_isShared_2329_ = v_isSharedCheck_2366_;
goto v_resetjp_2327_;
}
else
{
lean_dec(v_x_2316_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2366_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v_xs_2330_; lean_object* v_v_2331_; lean_object* v___x_2332_; lean_object* v_xs_x27_2333_; lean_object* v___y_2335_; 
v_xs_2330_ = lean_ensure_exclusive_array(v_es_2321_);
v_v_2331_ = lean_array_fget_borrowed(v_xs_2330_, v_j_2324_);
v___x_2332_ = lean_box(0);
v_xs_x27_2333_ = lean_array_fset_exclusive_no_dec(v_xs_2330_, v_j_2324_, v___x_2332_);
switch(lean_obj_tag(v_v_2331_))
{
case 0:
{
lean_object* v_key_2340_; lean_object* v_val_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2351_; 
v_key_2340_ = lean_ctor_get(v_v_2331_, 0);
v_val_2341_ = lean_ctor_get(v_v_2331_, 1);
v_isSharedCheck_2351_ = !lean_is_exclusive(v_v_2331_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2343_ = v_v_2331_;
v_isShared_2344_ = v_isSharedCheck_2351_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_val_2341_);
lean_inc(v_key_2340_);
lean_dec(v_v_2331_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2351_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
uint8_t v___x_2345_; 
v___x_2345_ = l_Lean_instBEqFVarId_beq(v_x_2319_, v_key_2340_);
if (v___x_2345_ == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_del_object(v___x_2343_);
v___x_2346_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2340_, v_val_2341_, v_x_2319_, v_x_2320_);
v___x_2347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2347_, 0, v___x_2346_);
v___y_2335_ = v___x_2347_;
goto v___jp_2334_;
}
else
{
lean_object* v___x_2349_; 
lean_dec(v_val_2341_);
lean_dec(v_key_2340_);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 1, v_x_2320_);
lean_ctor_set(v___x_2343_, 0, v_x_2319_);
v___x_2349_ = v___x_2343_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_x_2319_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v_x_2320_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
v___y_2335_ = v___x_2349_;
goto v___jp_2334_;
}
}
}
}
case 1:
{
lean_object* v_node_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2364_; 
v_node_2352_ = lean_ctor_get(v_v_2331_, 0);
v_isSharedCheck_2364_ = !lean_is_exclusive(v_v_2331_);
if (v_isSharedCheck_2364_ == 0)
{
v___x_2354_ = v_v_2331_;
v_isShared_2355_ = v_isSharedCheck_2364_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_node_2352_);
lean_dec(v_v_2331_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2364_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
size_t v___x_2356_; size_t v___x_2357_; size_t v___x_2358_; size_t v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2362_; 
v___x_2356_ = ((size_t)5ULL);
v___x_2357_ = lean_usize_shift_right(v_x_2317_, v___x_2356_);
v___x_2358_ = ((size_t)1ULL);
v___x_2359_ = lean_usize_add(v_x_2318_, v___x_2358_);
v___x_2360_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_node_2352_, v___x_2357_, v___x_2359_, v_x_2319_, v_x_2320_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2360_);
v___x_2362_ = v___x_2354_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v___x_2360_);
v___x_2362_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
v___y_2335_ = v___x_2362_;
goto v___jp_2334_;
}
}
}
case 2:
{
lean_object* v___x_2365_; 
v___x_2365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2365_, 0, v_x_2319_);
lean_ctor_set(v___x_2365_, 1, v_x_2320_);
v___y_2335_ = v___x_2365_;
goto v___jp_2334_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2334_:
{
lean_object* v___x_2336_; lean_object* v___x_2338_; 
v___x_2336_ = lean_array_fset(v_xs_x27_2333_, v_j_2324_, v___y_2335_);
lean_dec(v_j_2324_);
if (v_isShared_2329_ == 0)
{
lean_ctor_set(v___x_2328_, 0, v___x_2336_);
v___x_2338_ = v___x_2328_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v___x_2336_);
v___x_2338_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
return v___x_2338_;
}
}
}
}
}
else
{
lean_object* v_ks_2368_; lean_object* v_vs_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2387_; 
v_ks_2368_ = lean_ctor_get(v_x_2316_, 0);
v_vs_2369_ = lean_ctor_get(v_x_2316_, 1);
v_isSharedCheck_2387_ = !lean_is_exclusive(v_x_2316_);
if (v_isSharedCheck_2387_ == 0)
{
v___x_2371_ = v_x_2316_;
v_isShared_2372_ = v_isSharedCheck_2387_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_vs_2369_);
lean_inc(v_ks_2368_);
lean_dec(v_x_2316_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2387_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2374_; 
if (v_isShared_2372_ == 0)
{
v___x_2374_ = v___x_2371_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v_ks_2368_);
lean_ctor_set(v_reuseFailAlloc_2386_, 1, v_vs_2369_);
v___x_2374_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
lean_object* v_newNode_2375_; size_t v___x_2376_; uint8_t v___x_2377_; 
v_newNode_2375_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(v___x_2374_, v_x_2319_, v_x_2320_);
v___x_2376_ = ((size_t)7ULL);
v___x_2377_ = lean_usize_dec_le(v___x_2376_, v_x_2318_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; lean_object* v___x_2379_; uint8_t v___x_2380_; 
v___x_2378_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2375_);
v___x_2379_ = lean_unsigned_to_nat(4u);
v___x_2380_ = lean_nat_dec_lt(v___x_2378_, v___x_2379_);
lean_dec(v___x_2378_);
if (v___x_2380_ == 0)
{
lean_object* v_ks_2381_; lean_object* v_vs_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v_ks_2381_ = lean_ctor_get(v_newNode_2375_, 0);
lean_inc_ref(v_ks_2381_);
v_vs_2382_ = lean_ctor_get(v_newNode_2375_, 1);
lean_inc_ref(v_vs_2382_);
lean_dec_ref(v_newNode_2375_);
v___x_2383_ = lean_unsigned_to_nat(0u);
v___x_2384_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___closed__0);
v___x_2385_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_x_2318_, v_ks_2381_, v_vs_2382_, v___x_2383_, v___x_2384_);
lean_dec_ref(v_vs_2382_);
lean_dec_ref(v_ks_2381_);
return v___x_2385_;
}
else
{
return v_newNode_2375_;
}
}
else
{
return v_newNode_2375_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(size_t v_depth_2388_, lean_object* v_keys_2389_, lean_object* v_vals_2390_, lean_object* v_i_2391_, lean_object* v_entries_2392_){
_start:
{
lean_object* v___x_2393_; uint8_t v___x_2394_; 
v___x_2393_ = lean_array_get_size(v_keys_2389_);
v___x_2394_ = lean_nat_dec_lt(v_i_2391_, v___x_2393_);
if (v___x_2394_ == 0)
{
lean_dec(v_i_2391_);
return v_entries_2392_;
}
else
{
lean_object* v_k_2395_; lean_object* v_v_2396_; uint64_t v___x_2397_; size_t v_h_2398_; size_t v___x_2399_; lean_object* v___x_2400_; size_t v___x_2401_; size_t v___x_2402_; size_t v___x_2403_; size_t v_h_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
v_k_2395_ = lean_array_fget_borrowed(v_keys_2389_, v_i_2391_);
v_v_2396_ = lean_array_fget_borrowed(v_vals_2390_, v_i_2391_);
v___x_2397_ = l_Lean_instHashableFVarId_hash(v_k_2395_);
v_h_2398_ = lean_uint64_to_usize(v___x_2397_);
v___x_2399_ = ((size_t)5ULL);
v___x_2400_ = lean_unsigned_to_nat(1u);
v___x_2401_ = ((size_t)1ULL);
v___x_2402_ = lean_usize_sub(v_depth_2388_, v___x_2401_);
v___x_2403_ = lean_usize_mul(v___x_2399_, v___x_2402_);
v_h_2404_ = lean_usize_shift_right(v_h_2398_, v___x_2403_);
v___x_2405_ = lean_nat_add(v_i_2391_, v___x_2400_);
lean_dec(v_i_2391_);
lean_inc(v_v_2396_);
lean_inc(v_k_2395_);
v___x_2406_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_entries_2392_, v_h_2404_, v_depth_2388_, v_k_2395_, v_v_2396_);
v_i_2391_ = v___x_2405_;
v_entries_2392_ = v___x_2406_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg___boxed(lean_object* v_depth_2408_, lean_object* v_keys_2409_, lean_object* v_vals_2410_, lean_object* v_i_2411_, lean_object* v_entries_2412_){
_start:
{
size_t v_depth_boxed_2413_; lean_object* v_res_2414_; 
v_depth_boxed_2413_ = lean_unbox_usize(v_depth_2408_);
lean_dec(v_depth_2408_);
v_res_2414_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_depth_boxed_2413_, v_keys_2409_, v_vals_2410_, v_i_2411_, v_entries_2412_);
lean_dec_ref(v_vals_2410_);
lean_dec_ref(v_keys_2409_);
return v_res_2414_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg___boxed(lean_object* v_x_2415_, lean_object* v_x_2416_, lean_object* v_x_2417_, lean_object* v_x_2418_, lean_object* v_x_2419_){
_start:
{
size_t v_x_5053__boxed_2420_; size_t v_x_5054__boxed_2421_; lean_object* v_res_2422_; 
v_x_5053__boxed_2420_ = lean_unbox_usize(v_x_2416_);
lean_dec(v_x_2416_);
v_x_5054__boxed_2421_ = lean_unbox_usize(v_x_2417_);
lean_dec(v_x_2417_);
v_res_2422_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2415_, v_x_5053__boxed_2420_, v_x_5054__boxed_2421_, v_x_2418_, v_x_2419_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(lean_object* v_x_2423_, lean_object* v_x_2424_, lean_object* v_x_2425_){
_start:
{
uint64_t v___x_2426_; size_t v___x_2427_; size_t v___x_2428_; lean_object* v___x_2429_; 
v___x_2426_ = l_Lean_instHashableFVarId_hash(v_x_2424_);
v___x_2427_ = lean_uint64_to_usize(v___x_2426_);
v___x_2428_ = ((size_t)1ULL);
v___x_2429_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2423_, v___x_2427_, v___x_2428_, v_x_2424_, v_x_2425_);
return v___x_2429_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_2430_, lean_object* v_k_2431_, uint8_t v_miss_2432_, size_t v_i_2433_){
_start:
{
size_t v___x_2434_; uint8_t v___x_2435_; 
v___x_2434_ = lean_array_size(v_keys_2430_);
v___x_2435_ = lean_usize_dec_lt(v_i_2433_, v___x_2434_);
if (v___x_2435_ == 0)
{
return v_miss_2432_;
}
else
{
lean_object* v_key_2436_; uint8_t v___x_2437_; 
v_key_2436_ = lean_array_uget_borrowed(v_keys_2430_, v_i_2433_);
v___x_2437_ = l_Lean_instBEqFVarId_beq(v_k_2431_, v_key_2436_);
if (v___x_2437_ == 0)
{
size_t v___x_2438_; size_t v___x_2439_; 
v___x_2438_ = ((size_t)1ULL);
v___x_2439_ = lean_usize_add(v_i_2433_, v___x_2438_);
v_i_2433_ = v___x_2439_;
goto _start;
}
else
{
return v___x_2437_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_2441_, lean_object* v_k_2442_, lean_object* v_miss_2443_, lean_object* v_i_2444_){
_start:
{
uint8_t v_miss_boxed_2445_; size_t v_i_boxed_2446_; uint8_t v_res_2447_; lean_object* v_r_2448_; 
v_miss_boxed_2445_ = lean_unbox(v_miss_2443_);
v_i_boxed_2446_ = lean_unbox_usize(v_i_2444_);
lean_dec(v_i_2444_);
v_res_2447_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_keys_2441_, v_k_2442_, v_miss_boxed_2445_, v_i_boxed_2446_);
lean_dec(v_k_2442_);
lean_dec_ref(v_keys_2441_);
v_r_2448_ = lean_box(v_res_2447_);
return v_r_2448_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(lean_object* v_x_2449_, size_t v_x_2450_, lean_object* v_x_2451_){
_start:
{
if (lean_ptr_tag(v_x_2449_) == 0)
{
lean_object* v_es_2452_; lean_object* v___x_2453_; size_t v___x_2454_; size_t v___x_2455_; lean_object* v_j_2456_; lean_object* v___x_2457_; 
v_es_2452_ = lean_ctor_get(v_x_2449_, 0);
v___x_2453_ = lean_box(2);
v___x_2454_ = ((size_t)31ULL);
v___x_2455_ = lean_usize_land(v_x_2450_, v___x_2454_);
v_j_2456_ = lean_usize_to_nat(v___x_2455_);
v___x_2457_ = lean_array_get_borrowed(v___x_2453_, v_es_2452_, v_j_2456_);
lean_dec(v_j_2456_);
switch(lean_obj_tag(v___x_2457_))
{
case 0:
{
lean_object* v_key_2458_; uint8_t v___x_2459_; 
v_key_2458_ = lean_ctor_get(v___x_2457_, 0);
v___x_2459_ = l_Lean_instBEqFVarId_beq(v_x_2451_, v_key_2458_);
return v___x_2459_;
}
case 1:
{
lean_object* v_node_2460_; size_t v___x_2461_; size_t v___x_2462_; 
v_node_2460_ = lean_ctor_get(v___x_2457_, 0);
v___x_2461_ = ((size_t)5ULL);
v___x_2462_ = lean_usize_shift_right(v_x_2450_, v___x_2461_);
v_x_2449_ = v_node_2460_;
v_x_2450_ = v___x_2462_;
goto _start;
}
case 2:
{
uint8_t v___x_2464_; 
v___x_2464_ = 0;
return v___x_2464_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2465_; uint8_t v___x_2466_; size_t v_i_2467_; uint8_t v___x_2468_; 
v_ks_2465_ = lean_ctor_get(v_x_2449_, 0);
v___x_2466_ = 0;
v_i_2467_ = ((size_t)0ULL);
v___x_2468_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_ks_2465_, v_x_2451_, v___x_2466_, v_i_2467_);
return v___x_2468_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg___boxed(lean_object* v_x_2469_, lean_object* v_x_2470_, lean_object* v_x_2471_){
_start:
{
size_t v_x_5233__boxed_2472_; uint8_t v_res_2473_; lean_object* v_r_2474_; 
v_x_5233__boxed_2472_ = lean_unbox_usize(v_x_2470_);
lean_dec(v_x_2470_);
v_res_2473_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2469_, v_x_5233__boxed_2472_, v_x_2471_);
lean_dec(v_x_2471_);
lean_dec_ref(v_x_2469_);
v_r_2474_ = lean_box(v_res_2473_);
return v_r_2474_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(lean_object* v_x_2475_, lean_object* v_x_2476_){
_start:
{
uint64_t v___x_2477_; size_t v___x_2478_; uint8_t v___x_2479_; 
v___x_2477_ = l_Lean_instHashableFVarId_hash(v_x_2476_);
v___x_2478_ = lean_uint64_to_usize(v___x_2477_);
v___x_2479_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2475_, v___x_2478_, v_x_2476_);
return v___x_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg___boxed(lean_object* v_x_2480_, lean_object* v_x_2481_){
_start:
{
uint8_t v_res_2482_; lean_object* v_r_2483_; 
v_res_2482_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_x_2480_, v_x_2481_);
lean_dec(v_x_2481_);
lean_dec_ref(v_x_2480_);
v_r_2483_ = lean_box(v_res_2482_);
return v_r_2483_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1(void){
_start:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2485_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_2486_ = lean_unsigned_to_nat(59u);
v___x_2487_ = lean_unsigned_to_nat(282u);
v___x_2488_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__0));
v___x_2489_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_2490_ = l_mkPanicMessageWithDecl(v___x_2489_, v___x_2488_, v___x_2487_, v___x_2486_, v___x_2485_);
return v___x_2490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(lean_object* v_c_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_){
_start:
{
switch(lean_ptr_tag(v_c_2491_))
{
case 0:
{
lean_object* v_decl_2498_; lean_object* v_k_2499_; lean_object* v___x_2500_; 
v_decl_2498_ = lean_ctor_get(v_c_2491_, 0);
v_k_2499_ = lean_ctor_get(v_c_2491_, 1);
lean_inc_ref(v_k_2499_);
v___x_2500_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2499_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
if (lean_ptr_tag(v___x_2500_) == 0)
{
lean_object* v_a_2501_; lean_object* v___x_2503_; uint8_t v_isShared_2504_; uint8_t v_isSharedCheck_2523_; 
v_a_2501_ = lean_ctor_get(v___x_2500_, 0);
v_isSharedCheck_2523_ = !lean_is_exclusive(v___x_2500_);
if (v_isSharedCheck_2523_ == 0)
{
v___x_2503_ = v___x_2500_;
v_isShared_2504_ = v_isSharedCheck_2523_;
goto v_resetjp_2502_;
}
else
{
lean_inc(v_a_2501_);
lean_dec(v___x_2500_);
v___x_2503_ = lean_box(0);
v_isShared_2504_ = v_isSharedCheck_2523_;
goto v_resetjp_2502_;
}
v_resetjp_2502_:
{
size_t v___x_2505_; size_t v___x_2506_; uint8_t v___x_2507_; 
v___x_2505_ = lean_ptr_addr(v_k_2499_);
v___x_2506_ = lean_ptr_addr(v_a_2501_);
v___x_2507_ = lean_usize_dec_eq(v___x_2505_, v___x_2506_);
if (v___x_2507_ == 0)
{
lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2517_; 
lean_inc_ref(v_decl_2498_);
v_isSharedCheck_2517_ = !lean_is_exclusive(v_c_2491_);
if (v_isSharedCheck_2517_ == 0)
{
lean_object* v_unused_2518_; lean_object* v_unused_2519_; 
v_unused_2518_ = lean_ctor_get(v_c_2491_, 1);
lean_dec(v_unused_2518_);
v_unused_2519_ = lean_ctor_get(v_c_2491_, 0);
lean_dec(v_unused_2519_);
v___x_2509_ = v_c_2491_;
v_isShared_2510_ = v_isSharedCheck_2517_;
goto v_resetjp_2508_;
}
else
{
lean_dec(v_c_2491_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2517_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2512_; 
if (v_isShared_2510_ == 0)
{
lean_ctor_set(v___x_2509_, 1, v_a_2501_);
v___x_2512_ = v___x_2509_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v_decl_2498_);
lean_ctor_set(v_reuseFailAlloc_2516_, 1, v_a_2501_);
v___x_2512_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
lean_object* v___x_2514_; 
if (v_isShared_2504_ == 0)
{
lean_ctor_set(v___x_2503_, 0, v___x_2512_);
v___x_2514_ = v___x_2503_;
goto v_reusejp_2513_;
}
else
{
lean_object* v_reuseFailAlloc_2515_; 
v_reuseFailAlloc_2515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2515_, 0, v___x_2512_);
v___x_2514_ = v_reuseFailAlloc_2515_;
goto v_reusejp_2513_;
}
v_reusejp_2513_:
{
return v___x_2514_;
}
}
}
}
else
{
lean_object* v___x_2521_; 
lean_dec(v_a_2501_);
if (v_isShared_2504_ == 0)
{
lean_ctor_set(v___x_2503_, 0, v_c_2491_);
v___x_2521_ = v___x_2503_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_c_2491_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
return v___x_2521_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_2491_, 2);
return v___x_2500_;
}
}
case 2:
{
lean_object* v_decl_2524_; lean_object* v_k_2525_; lean_object* v_params_2526_; lean_object* v_type_2527_; lean_object* v_value_2528_; uint8_t v___x_2529_; lean_object* v___x_2530_; 
v_decl_2524_ = lean_ctor_get(v_c_2491_, 0);
v_k_2525_ = lean_ctor_get(v_c_2491_, 1);
v_params_2526_ = lean_ctor_get(v_decl_2524_, 2);
v_type_2527_ = lean_ctor_get(v_decl_2524_, 3);
v_value_2528_ = lean_ctor_get(v_decl_2524_, 4);
v___x_2529_ = 1;
lean_inc_ref(v_value_2528_);
v___x_2530_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_value_2528_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
if (lean_ptr_tag(v___x_2530_) == 0)
{
lean_object* v_a_2531_; lean_object* v___x_2532_; 
v_a_2531_ = lean_ctor_get(v___x_2530_, 0);
lean_inc(v_a_2531_);
lean_dec_ref_known(v___x_2530_, 1);
lean_inc_ref(v_params_2526_);
lean_inc_ref(v_type_2527_);
lean_inc_ref(v_decl_2524_);
v___x_2532_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_2529_, v_decl_2524_, v_type_2527_, v_params_2526_, v_a_2531_, v_a_2494_);
if (lean_ptr_tag(v___x_2532_) == 0)
{
lean_object* v_a_2533_; lean_object* v___x_2534_; 
v_a_2533_ = lean_ctor_get(v___x_2532_, 0);
lean_inc(v_a_2533_);
lean_dec_ref_known(v___x_2532_, 1);
lean_inc_ref(v_k_2525_);
v___x_2534_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2525_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
if (lean_ptr_tag(v___x_2534_) == 0)
{
lean_object* v_a_2535_; lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2572_; 
v_a_2535_ = lean_ctor_get(v___x_2534_, 0);
v_isSharedCheck_2572_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2572_ == 0)
{
v___x_2537_ = v___x_2534_;
v_isShared_2538_ = v_isSharedCheck_2572_;
goto v_resetjp_2536_;
}
else
{
lean_inc(v_a_2535_);
lean_dec(v___x_2534_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2572_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
size_t v___x_2539_; size_t v___x_2540_; uint8_t v___x_2541_; 
v___x_2539_ = lean_ptr_addr(v_k_2525_);
v___x_2540_ = lean_ptr_addr(v_a_2535_);
v___x_2541_ = lean_usize_dec_eq(v___x_2539_, v___x_2540_);
if (v___x_2541_ == 0)
{
lean_object* v___x_2543_; uint8_t v_isShared_2544_; uint8_t v_isSharedCheck_2551_; 
v_isSharedCheck_2551_ = !lean_is_exclusive(v_c_2491_);
if (v_isSharedCheck_2551_ == 0)
{
lean_object* v_unused_2552_; lean_object* v_unused_2553_; 
v_unused_2552_ = lean_ctor_get(v_c_2491_, 1);
lean_dec(v_unused_2552_);
v_unused_2553_ = lean_ctor_get(v_c_2491_, 0);
lean_dec(v_unused_2553_);
v___x_2543_ = v_c_2491_;
v_isShared_2544_ = v_isSharedCheck_2551_;
goto v_resetjp_2542_;
}
else
{
lean_dec(v_c_2491_);
v___x_2543_ = lean_box(0);
v_isShared_2544_ = v_isSharedCheck_2551_;
goto v_resetjp_2542_;
}
v_resetjp_2542_:
{
lean_object* v___x_2546_; 
if (v_isShared_2544_ == 0)
{
lean_ctor_set(v___x_2543_, 1, v_a_2535_);
lean_ctor_set(v___x_2543_, 0, v_a_2533_);
v___x_2546_ = v___x_2543_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v_a_2533_);
lean_ctor_set(v_reuseFailAlloc_2550_, 1, v_a_2535_);
v___x_2546_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
lean_object* v___x_2548_; 
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 0, v___x_2546_);
v___x_2548_ = v___x_2537_;
goto v_reusejp_2547_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v___x_2546_);
v___x_2548_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2547_;
}
v_reusejp_2547_:
{
return v___x_2548_;
}
}
}
}
else
{
size_t v___x_2554_; size_t v___x_2555_; uint8_t v___x_2556_; 
v___x_2554_ = lean_ptr_addr(v_decl_2524_);
v___x_2555_ = lean_ptr_addr(v_a_2533_);
v___x_2556_ = lean_usize_dec_eq(v___x_2554_, v___x_2555_);
if (v___x_2556_ == 0)
{
lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2566_; 
v_isSharedCheck_2566_ = !lean_is_exclusive(v_c_2491_);
if (v_isSharedCheck_2566_ == 0)
{
lean_object* v_unused_2567_; lean_object* v_unused_2568_; 
v_unused_2567_ = lean_ctor_get(v_c_2491_, 1);
lean_dec(v_unused_2567_);
v_unused_2568_ = lean_ctor_get(v_c_2491_, 0);
lean_dec(v_unused_2568_);
v___x_2558_ = v_c_2491_;
v_isShared_2559_ = v_isSharedCheck_2566_;
goto v_resetjp_2557_;
}
else
{
lean_dec(v_c_2491_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2566_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
lean_object* v___x_2561_; 
if (v_isShared_2559_ == 0)
{
lean_ctor_set(v___x_2558_, 1, v_a_2535_);
lean_ctor_set(v___x_2558_, 0, v_a_2533_);
v___x_2561_ = v___x_2558_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2565_; 
v_reuseFailAlloc_2565_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2565_, 0, v_a_2533_);
lean_ctor_set(v_reuseFailAlloc_2565_, 1, v_a_2535_);
v___x_2561_ = v_reuseFailAlloc_2565_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
lean_object* v___x_2563_; 
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 0, v___x_2561_);
v___x_2563_ = v___x_2537_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2564_; 
v_reuseFailAlloc_2564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2564_, 0, v___x_2561_);
v___x_2563_ = v_reuseFailAlloc_2564_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
return v___x_2563_;
}
}
}
}
else
{
lean_object* v___x_2570_; 
lean_dec(v_a_2535_);
lean_dec(v_a_2533_);
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 0, v_c_2491_);
v___x_2570_ = v___x_2537_;
goto v_reusejp_2569_;
}
else
{
lean_object* v_reuseFailAlloc_2571_; 
v_reuseFailAlloc_2571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2571_, 0, v_c_2491_);
v___x_2570_ = v_reuseFailAlloc_2571_;
goto v_reusejp_2569_;
}
v_reusejp_2569_:
{
return v___x_2570_;
}
}
}
}
}
else
{
lean_dec(v_a_2533_);
lean_dec_ref_known(v_c_2491_, 2);
return v___x_2534_;
}
}
else
{
lean_object* v_a_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2580_; 
lean_dec_ref_known(v_c_2491_, 2);
v_a_2573_ = lean_ctor_get(v___x_2532_, 0);
v_isSharedCheck_2580_ = !lean_is_exclusive(v___x_2532_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2575_ = v___x_2532_;
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_a_2573_);
lean_dec(v___x_2532_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___x_2578_; 
if (v_isShared_2576_ == 0)
{
v___x_2578_ = v___x_2575_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_a_2573_);
v___x_2578_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
return v___x_2578_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_2491_, 2);
return v___x_2530_;
}
}
case 3:
{
lean_object* v___x_2581_; 
v___x_2581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2581_, 0, v_c_2491_);
return v___x_2581_;
}
case 4:
{
lean_object* v_cases_2582_; lean_object* v_typeName_2583_; lean_object* v_resultType_2584_; lean_object* v_discr_2585_; lean_object* v_alts_2586_; lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2639_; 
v_cases_2582_ = lean_ctor_get(v_c_2491_, 0);
lean_inc_ref(v_cases_2582_);
v_typeName_2583_ = lean_ctor_get(v_cases_2582_, 0);
v_resultType_2584_ = lean_ctor_get(v_cases_2582_, 1);
v_discr_2585_ = lean_ctor_get(v_cases_2582_, 2);
v_alts_2586_ = lean_ctor_get(v_cases_2582_, 3);
v_isSharedCheck_2639_ = !lean_is_exclusive(v_cases_2582_);
if (v_isSharedCheck_2639_ == 0)
{
v___x_2588_ = v_cases_2582_;
v_isShared_2589_ = v_isSharedCheck_2639_;
goto v_resetjp_2587_;
}
else
{
lean_inc(v_alts_2586_);
lean_inc(v_discr_2585_);
lean_inc(v_resultType_2584_);
lean_inc(v_typeName_2583_);
lean_dec(v_cases_2582_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2639_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
lean_object* v_alreadyFound_2590_; uint8_t v_relaxedReuse_2591_; lean_object* v_ownedness_2592_; uint8_t v___x_2593_; uint8_t v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; uint8_t v___x_2597_; uint8_t v___x_2598_; uint8_t v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; size_t v_sz_2603_; size_t v___x_2604_; lean_object* v___x_2605_; 
v_alreadyFound_2590_ = lean_ctor_get(v_a_2492_, 0);
v_relaxedReuse_2591_ = lean_ctor_get_uint8(v_a_2492_, sizeof(void*)*2);
v_ownedness_2592_ = lean_ctor_get(v_a_2492_, 1);
v___x_2593_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_alreadyFound_2590_, v_discr_2585_);
v___x_2594_ = 0;
v___x_2595_ = lean_box(v___x_2594_);
v___x_2596_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_ownedness_2592_, v_discr_2585_, v___x_2595_);
lean_dec(v___x_2595_);
v___x_2597_ = 1;
v___x_2598_ = lean_unbox(v___x_2596_);
lean_dec(v___x_2596_);
v___x_2599_ = l_Lean_Compiler_LCNF_instBEqOwnedness_beq(v___x_2598_, v___x_2597_);
v___x_2600_ = lean_box(0);
lean_inc_n(v_discr_2585_, 2);
lean_inc_ref(v_alreadyFound_2590_);
v___x_2601_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v_alreadyFound_2590_, v_discr_2585_, v___x_2600_);
lean_inc_ref(v_ownedness_2592_);
v___x_2602_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2602_, 0, v___x_2601_);
lean_ctor_set(v___x_2602_, 1, v_ownedness_2592_);
lean_ctor_set_uint8(v___x_2602_, sizeof(void*)*2, v_relaxedReuse_2591_);
v_sz_2603_ = lean_array_size(v_alts_2586_);
v___x_2604_ = ((size_t)0ULL);
lean_inc_ref(v_alts_2586_);
v___x_2605_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(v___x_2593_, v___x_2599_, v_discr_2585_, v_sz_2603_, v___x_2604_, v_alts_2586_, v___x_2602_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
lean_dec_ref_known(v___x_2602_, 2);
if (lean_ptr_tag(v___x_2605_) == 0)
{
lean_object* v_a_2606_; lean_object* v___x_2608_; uint8_t v_isShared_2609_; uint8_t v_isSharedCheck_2630_; 
v_a_2606_ = lean_ctor_get(v___x_2605_, 0);
v_isSharedCheck_2630_ = !lean_is_exclusive(v___x_2605_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2608_ = v___x_2605_;
v_isShared_2609_ = v_isSharedCheck_2630_;
goto v_resetjp_2607_;
}
else
{
lean_inc(v_a_2606_);
lean_dec(v___x_2605_);
v___x_2608_ = lean_box(0);
v_isShared_2609_ = v_isSharedCheck_2630_;
goto v_resetjp_2607_;
}
v_resetjp_2607_:
{
size_t v___x_2610_; size_t v___x_2611_; uint8_t v___x_2612_; 
v___x_2610_ = lean_ptr_addr(v_alts_2586_);
lean_dec_ref(v_alts_2586_);
v___x_2611_ = lean_ptr_addr(v_a_2606_);
v___x_2612_ = lean_usize_dec_eq(v___x_2610_, v___x_2611_);
if (v___x_2612_ == 0)
{
lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2625_; 
v_isSharedCheck_2625_ = !lean_is_exclusive(v_c_2491_);
if (v_isSharedCheck_2625_ == 0)
{
lean_object* v_unused_2626_; 
v_unused_2626_ = lean_ctor_get(v_c_2491_, 0);
lean_dec(v_unused_2626_);
v___x_2614_ = v_c_2491_;
v_isShared_2615_ = v_isSharedCheck_2625_;
goto v_resetjp_2613_;
}
else
{
lean_dec(v_c_2491_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2625_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
lean_object* v___x_2617_; 
if (v_isShared_2589_ == 0)
{
lean_ctor_set(v___x_2588_, 3, v_a_2606_);
v___x_2617_ = v___x_2588_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v_typeName_2583_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v_resultType_2584_);
lean_ctor_set(v_reuseFailAlloc_2624_, 2, v_discr_2585_);
lean_ctor_set(v_reuseFailAlloc_2624_, 3, v_a_2606_);
v___x_2617_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
lean_object* v___x_2619_; 
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 0, v___x_2617_);
v___x_2619_ = v___x_2614_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v___x_2617_);
v___x_2619_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
lean_object* v___x_2621_; 
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 0, v___x_2619_);
v___x_2621_ = v___x_2608_;
goto v_reusejp_2620_;
}
else
{
lean_object* v_reuseFailAlloc_2622_; 
v_reuseFailAlloc_2622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2622_, 0, v___x_2619_);
v___x_2621_ = v_reuseFailAlloc_2622_;
goto v_reusejp_2620_;
}
v_reusejp_2620_:
{
return v___x_2621_;
}
}
}
}
}
else
{
lean_object* v___x_2628_; 
lean_dec(v_a_2606_);
lean_del_object(v___x_2588_);
lean_dec(v_discr_2585_);
lean_dec_ref(v_resultType_2584_);
lean_dec(v_typeName_2583_);
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 0, v_c_2491_);
v___x_2628_ = v___x_2608_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v_c_2491_);
v___x_2628_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
return v___x_2628_;
}
}
}
}
else
{
lean_object* v_a_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2638_; 
lean_del_object(v___x_2588_);
lean_dec_ref(v_alts_2586_);
lean_dec(v_discr_2585_);
lean_dec_ref(v_resultType_2584_);
lean_dec(v_typeName_2583_);
lean_dec_ref_known(v_c_2491_, 1);
v_a_2631_ = lean_ctor_get(v___x_2605_, 0);
v_isSharedCheck_2638_ = !lean_is_exclusive(v___x_2605_);
if (v_isSharedCheck_2638_ == 0)
{
v___x_2633_ = v___x_2605_;
v_isShared_2634_ = v_isSharedCheck_2638_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_a_2631_);
lean_dec(v___x_2605_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2638_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v___x_2636_; 
if (v_isShared_2634_ == 0)
{
v___x_2636_ = v___x_2633_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v_a_2631_);
v___x_2636_ = v_reuseFailAlloc_2637_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
return v___x_2636_;
}
}
}
}
}
case 5:
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2640_, 0, v_c_2491_);
return v___x_2640_;
}
case 6:
{
lean_object* v___x_2641_; 
v___x_2641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2641_, 0, v_c_2491_);
return v___x_2641_;
}
case 8:
{
lean_object* v_fvarId_2642_; lean_object* v_i_2643_; lean_object* v_y_2644_; lean_object* v_k_2645_; lean_object* v___x_2646_; 
v_fvarId_2642_ = lean_ctor_get(v_c_2491_, 0);
v_i_2643_ = lean_ctor_get(v_c_2491_, 1);
v_y_2644_ = lean_ctor_get(v_c_2491_, 2);
v_k_2645_ = lean_ctor_get(v_c_2491_, 3);
lean_inc_ref(v_k_2645_);
v___x_2646_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2645_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
if (lean_ptr_tag(v___x_2646_) == 0)
{
lean_object* v_a_2647_; lean_object* v___x_2649_; uint8_t v_isShared_2650_; uint8_t v_isSharedCheck_2671_; 
v_a_2647_ = lean_ctor_get(v___x_2646_, 0);
v_isSharedCheck_2671_ = !lean_is_exclusive(v___x_2646_);
if (v_isSharedCheck_2671_ == 0)
{
v___x_2649_ = v___x_2646_;
v_isShared_2650_ = v_isSharedCheck_2671_;
goto v_resetjp_2648_;
}
else
{
lean_inc(v_a_2647_);
lean_dec(v___x_2646_);
v___x_2649_ = lean_box(0);
v_isShared_2650_ = v_isSharedCheck_2671_;
goto v_resetjp_2648_;
}
v_resetjp_2648_:
{
size_t v___x_2651_; size_t v___x_2652_; uint8_t v___x_2653_; 
v___x_2651_ = lean_ptr_addr(v_k_2645_);
v___x_2652_ = lean_ptr_addr(v_a_2647_);
v___x_2653_ = lean_usize_dec_eq(v___x_2651_, v___x_2652_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2655_; uint8_t v_isShared_2656_; uint8_t v_isSharedCheck_2663_; 
lean_inc(v_y_2644_);
lean_inc(v_i_2643_);
lean_inc(v_fvarId_2642_);
v_isSharedCheck_2663_ = !lean_is_exclusive(v_c_2491_);
if (v_isSharedCheck_2663_ == 0)
{
lean_object* v_unused_2664_; lean_object* v_unused_2665_; lean_object* v_unused_2666_; lean_object* v_unused_2667_; 
v_unused_2664_ = lean_ctor_get(v_c_2491_, 3);
lean_dec(v_unused_2664_);
v_unused_2665_ = lean_ctor_get(v_c_2491_, 2);
lean_dec(v_unused_2665_);
v_unused_2666_ = lean_ctor_get(v_c_2491_, 1);
lean_dec(v_unused_2666_);
v_unused_2667_ = lean_ctor_get(v_c_2491_, 0);
lean_dec(v_unused_2667_);
v___x_2655_ = v_c_2491_;
v_isShared_2656_ = v_isSharedCheck_2663_;
goto v_resetjp_2654_;
}
else
{
lean_dec(v_c_2491_);
v___x_2655_ = lean_box(0);
v_isShared_2656_ = v_isSharedCheck_2663_;
goto v_resetjp_2654_;
}
v_resetjp_2654_:
{
lean_object* v___x_2658_; 
if (v_isShared_2656_ == 0)
{
lean_ctor_set(v___x_2655_, 3, v_a_2647_);
v___x_2658_ = v___x_2655_;
goto v_reusejp_2657_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v_fvarId_2642_);
lean_ctor_set(v_reuseFailAlloc_2662_, 1, v_i_2643_);
lean_ctor_set(v_reuseFailAlloc_2662_, 2, v_y_2644_);
lean_ctor_set(v_reuseFailAlloc_2662_, 3, v_a_2647_);
v___x_2658_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2657_;
}
v_reusejp_2657_:
{
lean_object* v___x_2660_; 
if (v_isShared_2650_ == 0)
{
lean_ctor_set(v___x_2649_, 0, v___x_2658_);
v___x_2660_ = v___x_2649_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v___x_2658_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
return v___x_2660_;
}
}
}
}
else
{
lean_object* v___x_2669_; 
lean_dec(v_a_2647_);
if (v_isShared_2650_ == 0)
{
lean_ctor_set(v___x_2649_, 0, v_c_2491_);
v___x_2669_ = v___x_2649_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v_c_2491_);
v___x_2669_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
return v___x_2669_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_2491_, 4);
return v___x_2646_;
}
}
case 9:
{
lean_object* v_fvarId_2672_; lean_object* v_i_2673_; lean_object* v_offset_2674_; lean_object* v_y_2675_; lean_object* v_ty_2676_; lean_object* v_k_2677_; lean_object* v___x_2678_; 
v_fvarId_2672_ = lean_ctor_get(v_c_2491_, 0);
v_i_2673_ = lean_ctor_get(v_c_2491_, 1);
v_offset_2674_ = lean_ctor_get(v_c_2491_, 2);
v_y_2675_ = lean_ctor_get(v_c_2491_, 3);
v_ty_2676_ = lean_ctor_get(v_c_2491_, 4);
v_k_2677_ = lean_ctor_get(v_c_2491_, 5);
lean_inc_ref(v_k_2677_);
v___x_2678_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2677_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
if (lean_ptr_tag(v___x_2678_) == 0)
{
lean_object* v_a_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2705_; 
v_a_2679_ = lean_ctor_get(v___x_2678_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v___x_2678_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2681_ = v___x_2678_;
v_isShared_2682_ = v_isSharedCheck_2705_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_a_2679_);
lean_dec(v___x_2678_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2705_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
size_t v___x_2683_; size_t v___x_2684_; uint8_t v___x_2685_; 
v___x_2683_ = lean_ptr_addr(v_k_2677_);
v___x_2684_ = lean_ptr_addr(v_a_2679_);
v___x_2685_ = lean_usize_dec_eq(v___x_2683_, v___x_2684_);
if (v___x_2685_ == 0)
{
lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2695_; 
lean_inc_ref(v_ty_2676_);
lean_inc(v_y_2675_);
lean_inc(v_offset_2674_);
lean_inc(v_i_2673_);
lean_inc(v_fvarId_2672_);
v_isSharedCheck_2695_ = !lean_is_exclusive(v_c_2491_);
if (v_isSharedCheck_2695_ == 0)
{
lean_object* v_unused_2696_; lean_object* v_unused_2697_; lean_object* v_unused_2698_; lean_object* v_unused_2699_; lean_object* v_unused_2700_; lean_object* v_unused_2701_; 
v_unused_2696_ = lean_ctor_get(v_c_2491_, 5);
lean_dec(v_unused_2696_);
v_unused_2697_ = lean_ctor_get(v_c_2491_, 4);
lean_dec(v_unused_2697_);
v_unused_2698_ = lean_ctor_get(v_c_2491_, 3);
lean_dec(v_unused_2698_);
v_unused_2699_ = lean_ctor_get(v_c_2491_, 2);
lean_dec(v_unused_2699_);
v_unused_2700_ = lean_ctor_get(v_c_2491_, 1);
lean_dec(v_unused_2700_);
v_unused_2701_ = lean_ctor_get(v_c_2491_, 0);
lean_dec(v_unused_2701_);
v___x_2687_ = v_c_2491_;
v_isShared_2688_ = v_isSharedCheck_2695_;
goto v_resetjp_2686_;
}
else
{
lean_dec(v_c_2491_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2695_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
lean_object* v___x_2690_; 
if (v_isShared_2688_ == 0)
{
lean_ctor_set(v___x_2687_, 5, v_a_2679_);
v___x_2690_ = v___x_2687_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v_fvarId_2672_);
lean_ctor_set(v_reuseFailAlloc_2694_, 1, v_i_2673_);
lean_ctor_set(v_reuseFailAlloc_2694_, 2, v_offset_2674_);
lean_ctor_set(v_reuseFailAlloc_2694_, 3, v_y_2675_);
lean_ctor_set(v_reuseFailAlloc_2694_, 4, v_ty_2676_);
lean_ctor_set(v_reuseFailAlloc_2694_, 5, v_a_2679_);
v___x_2690_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
lean_object* v___x_2692_; 
if (v_isShared_2682_ == 0)
{
lean_ctor_set(v___x_2681_, 0, v___x_2690_);
v___x_2692_ = v___x_2681_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
}
}
else
{
lean_object* v___x_2703_; 
lean_dec(v_a_2679_);
if (v_isShared_2682_ == 0)
{
lean_ctor_set(v___x_2681_, 0, v_c_2491_);
v___x_2703_ = v___x_2681_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_c_2491_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
return v___x_2703_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_2491_, 6);
return v___x_2678_;
}
}
case 14:
{
lean_object* v_results_2706_; lean_object* v_fn_2707_; lean_object* v_args_2708_; lean_object* v_k_2709_; lean_object* v___x_2710_; 
v_results_2706_ = lean_ctor_get(v_c_2491_, 0);
v_fn_2707_ = lean_ctor_get(v_c_2491_, 1);
v_args_2708_ = lean_ctor_get(v_c_2491_, 2);
v_k_2709_ = lean_ctor_get(v_c_2491_, 3);
lean_inc_ref(v_k_2709_);
v___x_2710_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_k_2709_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
if (lean_ptr_tag(v___x_2710_) == 0)
{
lean_object* v_a_2711_; lean_object* v___x_2713_; uint8_t v_isShared_2714_; uint8_t v_isSharedCheck_2735_; 
v_a_2711_ = lean_ctor_get(v___x_2710_, 0);
v_isSharedCheck_2735_ = !lean_is_exclusive(v___x_2710_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2713_ = v___x_2710_;
v_isShared_2714_ = v_isSharedCheck_2735_;
goto v_resetjp_2712_;
}
else
{
lean_inc(v_a_2711_);
lean_dec(v___x_2710_);
v___x_2713_ = lean_box(0);
v_isShared_2714_ = v_isSharedCheck_2735_;
goto v_resetjp_2712_;
}
v_resetjp_2712_:
{
size_t v___x_2715_; size_t v___x_2716_; uint8_t v___x_2717_; 
v___x_2715_ = lean_ptr_addr(v_k_2709_);
v___x_2716_ = lean_ptr_addr(v_a_2711_);
v___x_2717_ = lean_usize_dec_eq(v___x_2715_, v___x_2716_);
if (v___x_2717_ == 0)
{
lean_object* v___x_2719_; uint8_t v_isShared_2720_; uint8_t v_isSharedCheck_2727_; 
lean_inc_ref(v_args_2708_);
lean_inc(v_fn_2707_);
lean_inc_ref(v_results_2706_);
v_isSharedCheck_2727_ = !lean_is_exclusive(v_c_2491_);
if (v_isSharedCheck_2727_ == 0)
{
lean_object* v_unused_2728_; lean_object* v_unused_2729_; lean_object* v_unused_2730_; lean_object* v_unused_2731_; 
v_unused_2728_ = lean_ctor_get(v_c_2491_, 3);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v_c_2491_, 2);
lean_dec(v_unused_2729_);
v_unused_2730_ = lean_ctor_get(v_c_2491_, 1);
lean_dec(v_unused_2730_);
v_unused_2731_ = lean_ctor_get(v_c_2491_, 0);
lean_dec(v_unused_2731_);
v___x_2719_ = v_c_2491_;
v_isShared_2720_ = v_isSharedCheck_2727_;
goto v_resetjp_2718_;
}
else
{
lean_dec(v_c_2491_);
v___x_2719_ = lean_box(0);
v_isShared_2720_ = v_isSharedCheck_2727_;
goto v_resetjp_2718_;
}
v_resetjp_2718_:
{
lean_object* v___x_2722_; 
if (v_isShared_2720_ == 0)
{
lean_ctor_set(v___x_2719_, 3, v_a_2711_);
v___x_2722_ = v___x_2719_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v_results_2706_);
lean_ctor_set(v_reuseFailAlloc_2726_, 1, v_fn_2707_);
lean_ctor_set(v_reuseFailAlloc_2726_, 2, v_args_2708_);
lean_ctor_set(v_reuseFailAlloc_2726_, 3, v_a_2711_);
v___x_2722_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
lean_object* v___x_2724_; 
if (v_isShared_2714_ == 0)
{
lean_ctor_set(v___x_2713_, 0, v___x_2722_);
v___x_2724_ = v___x_2713_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v___x_2722_);
v___x_2724_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
return v___x_2724_;
}
}
}
}
else
{
lean_object* v___x_2733_; 
lean_dec(v_a_2711_);
if (v_isShared_2714_ == 0)
{
lean_ctor_set(v___x_2713_, 0, v_c_2491_);
v___x_2733_ = v___x_2713_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_c_2491_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
return v___x_2733_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_2491_, 4);
return v___x_2710_;
}
}
case 15:
{
lean_object* v___x_2736_; 
v___x_2736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2736_, 0, v_c_2491_);
return v___x_2736_;
}
default: 
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
lean_dec_ref(v_c_2491_);
v___x_2737_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___closed__1);
v___x_2738_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__4(v___x_2737_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
return v___x_2738_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed(lean_object* v_c_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v_res_2746_; 
v_res_2746_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_c_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_);
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
lean_dec(v_a_2742_);
lean_dec_ref(v_a_2741_);
lean_dec_ref(v_a_2740_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(uint8_t v___x_2747_, uint8_t v___x_2748_, lean_object* v_discr_2749_, size_t v_sz_2750_, size_t v_i_2751_, lean_object* v_bs_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_){
_start:
{
uint8_t v___x_2759_; 
v___x_2759_ = lean_usize_dec_lt(v_i_2751_, v_sz_2750_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; 
lean_dec(v_discr_2749_);
v___x_2760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2760_, 0, v_bs_2752_);
return v___x_2760_;
}
else
{
lean_object* v___f_2761_; lean_object* v_v_2762_; lean_object* v___x_2763_; lean_object* v_bs_x27_2764_; lean_object* v_a_2766_; lean_object* v___x_2771_; 
v___f_2761_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse___boxed), 7, 0);
v_v_2762_ = lean_array_uget(v_bs_2752_, v_i_2751_);
v___x_2763_ = lean_unsigned_to_nat(0u);
v_bs_x27_2764_ = lean_array_uset(v_bs_2752_, v_i_2751_, v___x_2763_);
v___x_2771_ = l_Lean_Compiler_LCNF_Alt_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D_go_spec__0___redArg(v_v_2762_, v___f_2761_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_);
if (lean_ptr_tag(v___x_2771_) == 0)
{
lean_object* v_a_2772_; 
v_a_2772_ = lean_ctor_get(v___x_2771_, 0);
lean_inc(v_a_2772_);
lean_dec_ref_known(v___x_2771_, 1);
if (lean_obj_tag(v_a_2772_) == 1)
{
lean_object* v_info_2773_; lean_object* v_code_2774_; uint8_t v___x_2775_; 
v_info_2773_ = lean_ctor_get(v_a_2772_, 0);
v_code_2774_ = lean_ctor_get(v_a_2772_, 1);
v___x_2775_ = l_Lean_Compiler_LCNF_CtorInfo_isScalar(v_info_2773_);
if (v___x_2775_ == 0)
{
if (v___x_2747_ == 0)
{
if (v___x_2748_ == 0)
{
lean_object* v___x_2776_; 
lean_inc_ref(v_code_2774_);
lean_inc_ref(v_info_2773_);
lean_inc(v_discr_2749_);
v___x_2776_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_D(v_discr_2749_, v_info_2773_, v_code_2774_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_);
if (lean_ptr_tag(v___x_2776_) == 0)
{
lean_object* v_a_2777_; lean_object* v___x_2778_; 
v_a_2777_ = lean_ctor_get(v___x_2776_, 0);
lean_inc(v_a_2777_);
lean_dec_ref_known(v___x_2776_, 1);
v___x_2778_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_2772_, v_a_2777_);
v_a_2766_ = v___x_2778_;
goto v___jp_2765_;
}
else
{
lean_object* v_a_2779_; lean_object* v___x_2781_; uint8_t v_isShared_2782_; uint8_t v_isSharedCheck_2786_; 
lean_dec_ref_known(v_a_2772_, 2);
lean_dec_ref(v_bs_x27_2764_);
lean_dec(v_discr_2749_);
v_a_2779_ = lean_ctor_get(v___x_2776_, 0);
v_isSharedCheck_2786_ = !lean_is_exclusive(v___x_2776_);
if (v_isSharedCheck_2786_ == 0)
{
v___x_2781_ = v___x_2776_;
v_isShared_2782_ = v_isSharedCheck_2786_;
goto v_resetjp_2780_;
}
else
{
lean_inc(v_a_2779_);
lean_dec(v___x_2776_);
v___x_2781_ = lean_box(0);
v_isShared_2782_ = v_isSharedCheck_2786_;
goto v_resetjp_2780_;
}
v_resetjp_2780_:
{
lean_object* v___x_2784_; 
if (v_isShared_2782_ == 0)
{
v___x_2784_ = v___x_2781_;
goto v_reusejp_2783_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v_a_2779_);
v___x_2784_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2783_;
}
v_reusejp_2783_:
{
return v___x_2784_;
}
}
}
}
else
{
v_a_2766_ = v_a_2772_;
goto v___jp_2765_;
}
}
else
{
v_a_2766_ = v_a_2772_;
goto v___jp_2765_;
}
}
else
{
v_a_2766_ = v_a_2772_;
goto v___jp_2765_;
}
}
else
{
v_a_2766_ = v_a_2772_;
goto v___jp_2765_;
}
}
else
{
lean_object* v_a_2787_; lean_object* v___x_2789_; uint8_t v_isShared_2790_; uint8_t v_isSharedCheck_2794_; 
lean_dec_ref(v_bs_x27_2764_);
lean_dec(v_discr_2749_);
v_a_2787_ = lean_ctor_get(v___x_2771_, 0);
v_isSharedCheck_2794_ = !lean_is_exclusive(v___x_2771_);
if (v_isSharedCheck_2794_ == 0)
{
v___x_2789_ = v___x_2771_;
v_isShared_2790_ = v_isSharedCheck_2794_;
goto v_resetjp_2788_;
}
else
{
lean_inc(v_a_2787_);
lean_dec(v___x_2771_);
v___x_2789_ = lean_box(0);
v_isShared_2790_ = v_isSharedCheck_2794_;
goto v_resetjp_2788_;
}
v_resetjp_2788_:
{
lean_object* v___x_2792_; 
if (v_isShared_2790_ == 0)
{
v___x_2792_ = v___x_2789_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v_a_2787_);
v___x_2792_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
return v___x_2792_;
}
}
}
v___jp_2765_:
{
size_t v___x_2767_; size_t v___x_2768_; lean_object* v___x_2769_; 
v___x_2767_ = ((size_t)1ULL);
v___x_2768_ = lean_usize_add(v_i_2751_, v___x_2767_);
v___x_2769_ = lean_array_uset(v_bs_x27_2764_, v_i_2751_, v_a_2766_);
v_i_2751_ = v___x_2768_;
v_bs_2752_ = v___x_2769_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3___boxed(lean_object* v___x_2795_, lean_object* v___x_2796_, lean_object* v_discr_2797_, lean_object* v_sz_2798_, lean_object* v_i_2799_, lean_object* v_bs_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_){
_start:
{
uint8_t v___x_5330__boxed_2807_; uint8_t v___x_5331__boxed_2808_; size_t v_sz_boxed_2809_; size_t v_i_boxed_2810_; lean_object* v_res_2811_; 
v___x_5330__boxed_2807_ = lean_unbox(v___x_2795_);
v___x_5331__boxed_2808_ = lean_unbox(v___x_2796_);
v_sz_boxed_2809_ = lean_unbox_usize(v_sz_2798_);
lean_dec(v_sz_2798_);
v_i_boxed_2810_ = lean_unbox_usize(v_i_2799_);
lean_dec(v_i_2799_);
v_res_2811_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__3(v___x_5330__boxed_2807_, v___x_5331__boxed_2808_, v_discr_2797_, v_sz_boxed_2809_, v_i_boxed_2810_, v_bs_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
lean_dec(v___y_2803_);
lean_dec_ref(v___y_2802_);
lean_dec_ref(v___y_2801_);
return v_res_2811_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0(lean_object* v_00_u03b2_2812_, lean_object* v_x_2813_, lean_object* v_x_2814_){
_start:
{
uint8_t v___x_2815_; 
v___x_2815_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___redArg(v_x_2813_, v_x_2814_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0___boxed(lean_object* v_00_u03b2_2816_, lean_object* v_x_2817_, lean_object* v_x_2818_){
_start:
{
uint8_t v_res_2819_; lean_object* v_r_2820_; 
v_res_2819_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0(v_00_u03b2_2816_, v_x_2817_, v_x_2818_);
lean_dec(v_x_2818_);
lean_dec_ref(v_x_2817_);
v_r_2820_ = lean_box(v_res_2819_);
return v_r_2820_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1(lean_object* v_00_u03b2_2821_, lean_object* v_m_2822_, lean_object* v_a_2823_, lean_object* v_fallback_2824_){
_start:
{
lean_object* v___x_2825_; 
v___x_2825_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___redArg(v_m_2822_, v_a_2823_, v_fallback_2824_);
return v___x_2825_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1___boxed(lean_object* v_00_u03b2_2826_, lean_object* v_m_2827_, lean_object* v_a_2828_, lean_object* v_fallback_2829_){
_start:
{
lean_object* v_res_2830_; 
v_res_2830_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1(v_00_u03b2_2826_, v_m_2827_, v_a_2828_, v_fallback_2829_);
lean_dec(v_fallback_2829_);
lean_dec(v_a_2828_);
lean_dec_ref(v_m_2827_);
return v_res_2830_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2(lean_object* v_00_u03b2_2831_, lean_object* v_x_2832_, lean_object* v_x_2833_, lean_object* v_x_2834_){
_start:
{
lean_object* v___x_2835_; 
v___x_2835_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v_x_2832_, v_x_2833_, v_x_2834_);
return v___x_2835_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0(lean_object* v_00_u03b2_2836_, lean_object* v_x_2837_, size_t v_x_2838_, lean_object* v_x_2839_){
_start:
{
uint8_t v___x_2840_; 
v___x_2840_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___redArg(v_x_2837_, v_x_2838_, v_x_2839_);
return v___x_2840_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2841_, lean_object* v_x_2842_, lean_object* v_x_2843_, lean_object* v_x_2844_){
_start:
{
size_t v_x_5982__boxed_2845_; uint8_t v_res_2846_; lean_object* v_r_2847_; 
v_x_5982__boxed_2845_ = lean_unbox_usize(v_x_2843_);
lean_dec(v_x_2843_);
v_res_2846_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0(v_00_u03b2_2841_, v_x_2842_, v_x_5982__boxed_2845_, v_x_2844_);
lean_dec(v_x_2844_);
lean_dec_ref(v_x_2842_);
v_r_2847_ = lean_box(v_res_2846_);
return v_r_2847_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2(lean_object* v_00_u03b2_2848_, lean_object* v_a_2849_, lean_object* v_fallback_2850_, lean_object* v_x_2851_){
_start:
{
lean_object* v___x_2852_; 
v___x_2852_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___redArg(v_a_2849_, v_fallback_2850_, v_x_2851_);
return v___x_2852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2853_, lean_object* v_a_2854_, lean_object* v_fallback_2855_, lean_object* v_x_2856_){
_start:
{
lean_object* v_res_2857_; 
v_res_2857_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__1_spec__2(v_00_u03b2_2853_, v_a_2854_, v_fallback_2855_, v_x_2856_);
lean_dec(v_x_2856_);
lean_dec(v_fallback_2855_);
lean_dec(v_a_2854_);
return v_res_2857_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4(lean_object* v_00_u03b2_2858_, lean_object* v_x_2859_, size_t v_x_2860_, size_t v_x_2861_, lean_object* v_x_2862_, lean_object* v_x_2863_){
_start:
{
lean_object* v___x_2864_; 
v___x_2864_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___redArg(v_x_2859_, v_x_2860_, v_x_2861_, v_x_2862_, v_x_2863_);
return v___x_2864_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4___boxed(lean_object* v_00_u03b2_2865_, lean_object* v_x_2866_, lean_object* v_x_2867_, lean_object* v_x_2868_, lean_object* v_x_2869_, lean_object* v_x_2870_){
_start:
{
size_t v_x_5998__boxed_2871_; size_t v_x_5999__boxed_2872_; lean_object* v_res_2873_; 
v_x_5998__boxed_2871_ = lean_unbox_usize(v_x_2867_);
lean_dec(v_x_2867_);
v_x_5999__boxed_2872_ = lean_unbox_usize(v_x_2868_);
lean_dec(v_x_2868_);
v_res_2873_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4(v_00_u03b2_2865_, v_x_2866_, v_x_5998__boxed_2871_, v_x_5999__boxed_2872_, v_x_2869_, v_x_2870_);
return v_res_2873_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2874_, lean_object* v_keys_2875_, lean_object* v_vals_2876_, lean_object* v_heq_2877_, lean_object* v_k_2878_, uint8_t v_miss_2879_, size_t v_i_2880_){
_start:
{
uint8_t v___x_2881_; 
v___x_2881_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___redArg(v_keys_2875_, v_k_2878_, v_miss_2879_, v_i_2880_);
return v___x_2881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2882_, lean_object* v_keys_2883_, lean_object* v_vals_2884_, lean_object* v_heq_2885_, lean_object* v_k_2886_, lean_object* v_miss_2887_, lean_object* v_i_2888_){
_start:
{
uint8_t v_miss_boxed_2889_; size_t v_i_boxed_2890_; uint8_t v_res_2891_; lean_object* v_r_2892_; 
v_miss_boxed_2889_ = lean_unbox(v_miss_2887_);
v_i_boxed_2890_ = lean_unbox_usize(v_i_2888_);
lean_dec(v_i_2888_);
v_res_2891_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__0_spec__0_spec__2(v_00_u03b2_2882_, v_keys_2883_, v_vals_2884_, v_heq_2885_, v_k_2886_, v_miss_boxed_2889_, v_i_boxed_2890_);
lean_dec(v_k_2886_);
lean_dec_ref(v_vals_2884_);
lean_dec_ref(v_keys_2883_);
v_r_2892_ = lean_box(v_res_2891_);
return v_r_2892_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_2893_, lean_object* v_n_2894_, lean_object* v_k_2895_, lean_object* v_v_2896_){
_start:
{
lean_object* v___x_2897_; 
v___x_2897_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7___redArg(v_n_2894_, v_k_2895_, v_v_2896_);
return v___x_2897_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_2898_, size_t v_depth_2899_, lean_object* v_keys_2900_, lean_object* v_vals_2901_, lean_object* v_heq_2902_, lean_object* v_i_2903_, lean_object* v_entries_2904_){
_start:
{
lean_object* v___x_2905_; 
v___x_2905_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___redArg(v_depth_2899_, v_keys_2900_, v_vals_2901_, v_i_2903_, v_entries_2904_);
return v___x_2905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8___boxed(lean_object* v_00_u03b2_2906_, lean_object* v_depth_2907_, lean_object* v_keys_2908_, lean_object* v_vals_2909_, lean_object* v_heq_2910_, lean_object* v_i_2911_, lean_object* v_entries_2912_){
_start:
{
size_t v_depth_boxed_2913_; lean_object* v_res_2914_; 
v_depth_boxed_2913_ = lean_unbox_usize(v_depth_2907_);
lean_dec(v_depth_2907_);
v_res_2914_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__8(v_00_u03b2_2906_, v_depth_boxed_2913_, v_keys_2908_, v_vals_2909_, v_heq_2910_, v_i_2911_, v_entries_2912_);
lean_dec_ref(v_vals_2909_);
lean_dec_ref(v_keys_2908_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b2_2915_, lean_object* v_x_2916_, lean_object* v_x_2917_, lean_object* v_x_2918_, lean_object* v_x_2919_){
_start:
{
lean_object* v___x_2920_; 
v___x_2920_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2_spec__4_spec__7_spec__9___redArg(v_x_2916_, v_x_2917_, v_x_2918_, v_x_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(lean_object* v_msg_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_){
_start:
{
lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v_toApplicative_2932_; lean_object* v___x_2934_; uint8_t v_isShared_2935_; uint8_t v_isSharedCheck_2994_; 
v___x_2930_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__0);
v___x_2931_ = l_StateRefT_x27_instMonad___redArg(v___x_2930_);
v_toApplicative_2932_ = lean_ctor_get(v___x_2931_, 0);
v_isSharedCheck_2994_ = !lean_is_exclusive(v___x_2931_);
if (v_isSharedCheck_2994_ == 0)
{
lean_object* v_unused_2995_; 
v_unused_2995_ = lean_ctor_get(v___x_2931_, 1);
lean_dec(v_unused_2995_);
v___x_2934_ = v___x_2931_;
v_isShared_2935_ = v_isSharedCheck_2994_;
goto v_resetjp_2933_;
}
else
{
lean_inc(v_toApplicative_2932_);
lean_dec(v___x_2931_);
v___x_2934_ = lean_box(0);
v_isShared_2935_ = v_isSharedCheck_2994_;
goto v_resetjp_2933_;
}
v_resetjp_2933_:
{
lean_object* v_toFunctor_2936_; lean_object* v_toSeq_2937_; lean_object* v_toSeqLeft_2938_; lean_object* v_toSeqRight_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2992_; 
v_toFunctor_2936_ = lean_ctor_get(v_toApplicative_2932_, 0);
v_toSeq_2937_ = lean_ctor_get(v_toApplicative_2932_, 2);
v_toSeqLeft_2938_ = lean_ctor_get(v_toApplicative_2932_, 3);
v_toSeqRight_2939_ = lean_ctor_get(v_toApplicative_2932_, 4);
v_isSharedCheck_2992_ = !lean_is_exclusive(v_toApplicative_2932_);
if (v_isSharedCheck_2992_ == 0)
{
lean_object* v_unused_2993_; 
v_unused_2993_ = lean_ctor_get(v_toApplicative_2932_, 1);
lean_dec(v_unused_2993_);
v___x_2941_ = v_toApplicative_2932_;
v_isShared_2942_ = v_isSharedCheck_2992_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_toSeqRight_2939_);
lean_inc(v_toSeqLeft_2938_);
lean_inc(v_toSeq_2937_);
lean_inc(v_toFunctor_2936_);
lean_dec(v_toApplicative_2932_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2992_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___f_2943_; lean_object* v___f_2944_; lean_object* v___f_2945_; lean_object* v___f_2946_; lean_object* v___x_2947_; lean_object* v___f_2948_; lean_object* v___f_2949_; lean_object* v___f_2950_; lean_object* v___x_2952_; 
v___f_2943_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__1));
v___f_2944_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go_spec__3___closed__2));
lean_inc_ref(v_toFunctor_2936_);
v___f_2945_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2945_, 0, v_toFunctor_2936_);
v___f_2946_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2946_, 0, v_toFunctor_2936_);
v___x_2947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___f_2945_);
lean_ctor_set(v___x_2947_, 1, v___f_2946_);
v___f_2948_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2948_, 0, v_toSeqRight_2939_);
v___f_2949_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2949_, 0, v_toSeqLeft_2938_);
v___f_2950_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2950_, 0, v_toSeq_2937_);
if (v_isShared_2942_ == 0)
{
lean_ctor_set(v___x_2941_, 4, v___f_2948_);
lean_ctor_set(v___x_2941_, 3, v___f_2949_);
lean_ctor_set(v___x_2941_, 2, v___f_2950_);
lean_ctor_set(v___x_2941_, 1, v___f_2943_);
lean_ctor_set(v___x_2941_, 0, v___x_2947_);
v___x_2952_ = v___x_2941_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v___x_2947_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v___f_2943_);
lean_ctor_set(v_reuseFailAlloc_2991_, 2, v___f_2950_);
lean_ctor_set(v_reuseFailAlloc_2991_, 3, v___f_2949_);
lean_ctor_set(v_reuseFailAlloc_2991_, 4, v___f_2948_);
v___x_2952_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
lean_object* v___x_2954_; 
if (v_isShared_2935_ == 0)
{
lean_ctor_set(v___x_2934_, 1, v___f_2944_);
lean_ctor_set(v___x_2934_, 0, v___x_2952_);
v___x_2954_ = v___x_2934_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v___x_2952_);
lean_ctor_set(v_reuseFailAlloc_2990_, 1, v___f_2944_);
v___x_2954_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
lean_object* v___x_2955_; lean_object* v_toApplicative_2956_; lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_2988_; 
v___x_2955_ = l_StateRefT_x27_instMonad___redArg(v___x_2954_);
v_toApplicative_2956_ = lean_ctor_get(v___x_2955_, 0);
v_isSharedCheck_2988_ = !lean_is_exclusive(v___x_2955_);
if (v_isSharedCheck_2988_ == 0)
{
lean_object* v_unused_2989_; 
v_unused_2989_ = lean_ctor_get(v___x_2955_, 1);
lean_dec(v_unused_2989_);
v___x_2958_ = v___x_2955_;
v_isShared_2959_ = v_isSharedCheck_2988_;
goto v_resetjp_2957_;
}
else
{
lean_inc(v_toApplicative_2956_);
lean_dec(v___x_2955_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_2988_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
lean_object* v_toFunctor_2960_; lean_object* v_toSeq_2961_; lean_object* v_toSeqLeft_2962_; lean_object* v_toSeqRight_2963_; lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2986_; 
v_toFunctor_2960_ = lean_ctor_get(v_toApplicative_2956_, 0);
v_toSeq_2961_ = lean_ctor_get(v_toApplicative_2956_, 2);
v_toSeqLeft_2962_ = lean_ctor_get(v_toApplicative_2956_, 3);
v_toSeqRight_2963_ = lean_ctor_get(v_toApplicative_2956_, 4);
v_isSharedCheck_2986_ = !lean_is_exclusive(v_toApplicative_2956_);
if (v_isSharedCheck_2986_ == 0)
{
lean_object* v_unused_2987_; 
v_unused_2987_ = lean_ctor_get(v_toApplicative_2956_, 1);
lean_dec(v_unused_2987_);
v___x_2965_ = v_toApplicative_2956_;
v_isShared_2966_ = v_isSharedCheck_2986_;
goto v_resetjp_2964_;
}
else
{
lean_inc(v_toSeqRight_2963_);
lean_inc(v_toSeqLeft_2962_);
lean_inc(v_toSeq_2961_);
lean_inc(v_toFunctor_2960_);
lean_dec(v_toApplicative_2956_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2986_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
lean_object* v___f_2967_; lean_object* v___f_2968_; lean_object* v___f_2969_; lean_object* v___f_2970_; lean_object* v___x_2971_; lean_object* v___f_2972_; lean_object* v___f_2973_; lean_object* v___f_2974_; lean_object* v___x_2976_; 
v___f_2967_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__0));
v___f_2968_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___closed__1));
lean_inc_ref(v_toFunctor_2960_);
v___f_2969_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2969_, 0, v_toFunctor_2960_);
v___f_2970_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2970_, 0, v_toFunctor_2960_);
v___x_2971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2971_, 0, v___f_2969_);
lean_ctor_set(v___x_2971_, 1, v___f_2970_);
v___f_2972_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2972_, 0, v_toSeqRight_2963_);
v___f_2973_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2973_, 0, v_toSeqLeft_2962_);
v___f_2974_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2974_, 0, v_toSeq_2961_);
if (v_isShared_2966_ == 0)
{
lean_ctor_set(v___x_2965_, 4, v___f_2972_);
lean_ctor_set(v___x_2965_, 3, v___f_2973_);
lean_ctor_set(v___x_2965_, 2, v___f_2974_);
lean_ctor_set(v___x_2965_, 1, v___f_2967_);
lean_ctor_set(v___x_2965_, 0, v___x_2971_);
v___x_2976_ = v___x_2965_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2971_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v___f_2967_);
lean_ctor_set(v_reuseFailAlloc_2985_, 2, v___f_2974_);
lean_ctor_set(v_reuseFailAlloc_2985_, 3, v___f_2973_);
lean_ctor_set(v_reuseFailAlloc_2985_, 4, v___f_2972_);
v___x_2976_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
lean_object* v___x_2978_; 
if (v_isShared_2959_ == 0)
{
lean_ctor_set(v___x_2958_, 1, v___f_2968_);
lean_ctor_set(v___x_2958_, 0, v___x_2976_);
v___x_2978_ = v___x_2958_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___x_2976_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v___f_2968_);
v___x_2978_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_1829__overap_2982_; lean_object* v___x_2983_; 
v___x_2979_ = l_StateRefT_x27_instMonad___redArg(v___x_2978_);
v___x_2980_ = lean_box(0);
v___x_2981_ = l_instInhabitedOfMonad___redArg(v___x_2979_, v___x_2980_);
v___x_1829__overap_2982_ = lean_panic_fn_borrowed(v___x_2981_, v_msg_2923_);
lean_dec(v___x_2981_);
lean_inc(v___y_2928_);
lean_inc_ref(v___y_2927_);
lean_inc(v___y_2926_);
lean_inc_ref(v___y_2925_);
lean_inc(v___y_2924_);
v___x_2983_ = lean_apply_6(v___x_1829__overap_2982_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_, lean_box(0));
return v___x_2983_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1___boxed(lean_object* v_msg_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_){
_start:
{
lean_object* v_res_3003_; 
v_res_3003_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(v_msg_2996_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_);
lean_dec(v___y_3001_);
lean_dec_ref(v___y_3000_);
lean_dec(v___y_2999_);
lean_dec_ref(v___y_2998_);
lean_dec(v___y_2997_);
return v_res_3003_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1(void){
_start:
{
lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
v___x_3005_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__2));
v___x_3006_ = lean_unsigned_to_nat(61u);
v___x_3007_ = lean_unsigned_to_nat(305u);
v___x_3008_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__0));
v___x_3009_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_S_go___closed__4));
v___x_3010_ = l_mkPanicMessageWithDecl(v___x_3009_, v___x_3008_, v___x_3007_, v___x_3006_, v___x_3005_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(lean_object* v_c_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_, lean_object* v_a_3016_){
_start:
{
switch(lean_ptr_tag(v_c_3011_))
{
case 0:
{
lean_object* v_decl_3018_; lean_object* v_value_3019_; 
v_decl_3018_ = lean_ctor_get(v_c_3011_, 0);
v_value_3019_ = lean_ctor_get(v_decl_3018_, 3);
if (lean_obj_tag(v_value_3019_) == 11)
{
lean_object* v_k_3020_; lean_object* v_var_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; 
lean_inc_ref(v_value_3019_);
v_k_3020_ = lean_ctor_get(v_c_3011_, 1);
lean_inc_ref(v_k_3020_);
lean_dec_ref_known(v_c_3011_, 2);
v_var_3021_ = lean_ctor_get(v_value_3019_, 1);
lean_inc(v_var_3021_);
lean_dec_ref_known(v_value_3019_, 2);
v___x_3022_ = lean_st_ref_take(v_a_3012_);
v___x_3023_ = lean_box(0);
v___x_3024_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse_spec__2___redArg(v___x_3022_, v_var_3021_, v___x_3023_);
v___x_3025_ = lean_st_ref_put(v_a_3012_, v___x_3024_);
v_c_3011_ = v_k_3020_;
goto _start;
}
else
{
lean_object* v_k_3027_; 
v_k_3027_ = lean_ctor_get(v_c_3011_, 1);
lean_inc_ref(v_k_3027_);
lean_dec_ref_known(v_c_3011_, 2);
v_c_3011_ = v_k_3027_;
goto _start;
}
}
case 2:
{
lean_object* v_decl_3029_; lean_object* v_k_3030_; lean_object* v_value_3031_; lean_object* v___x_3032_; 
v_decl_3029_ = lean_ctor_get(v_c_3011_, 0);
lean_inc_ref(v_decl_3029_);
v_k_3030_ = lean_ctor_get(v_c_3011_, 1);
lean_inc_ref(v_k_3030_);
lean_dec_ref_known(v_c_3011_, 2);
v_value_3031_ = lean_ctor_get(v_decl_3029_, 4);
lean_inc_ref(v_value_3031_);
lean_dec_ref(v_decl_3029_);
v___x_3032_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_value_3031_, v_a_3012_, v_a_3013_, v_a_3014_, v_a_3015_, v_a_3016_);
if (lean_ptr_tag(v___x_3032_) == 0)
{
lean_dec_ref_known(v___x_3032_, 1);
v_c_3011_ = v_k_3030_;
goto _start;
}
else
{
lean_dec_ref(v_k_3030_);
return v___x_3032_;
}
}
case 3:
{
lean_object* v___x_3034_; lean_object* v___x_3035_; 
lean_dec_ref_known(v_c_3011_, 2);
v___x_3034_ = lean_box(0);
v___x_3035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3035_, 0, v___x_3034_);
return v___x_3035_;
}
case 4:
{
lean_object* v_cases_3036_; lean_object* v___x_3038_; uint8_t v_isShared_3039_; uint8_t v_isSharedCheck_3051_; 
v_cases_3036_ = lean_ctor_get(v_c_3011_, 0);
v_isSharedCheck_3051_ = !lean_is_exclusive(v_c_3011_);
if (v_isSharedCheck_3051_ == 0)
{
v___x_3038_ = v_c_3011_;
v_isShared_3039_ = v_isSharedCheck_3051_;
goto v_resetjp_3037_;
}
else
{
lean_inc(v_cases_3036_);
lean_dec(v_c_3011_);
v___x_3038_ = lean_box(0);
v_isShared_3039_ = v_isSharedCheck_3051_;
goto v_resetjp_3037_;
}
v_resetjp_3037_:
{
lean_object* v_alts_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; uint8_t v___x_3044_; 
v_alts_3040_ = lean_ctor_get(v_cases_3036_, 3);
lean_inc_ref(v_alts_3040_);
lean_dec_ref(v_cases_3036_);
v___x_3041_ = lean_unsigned_to_nat(0u);
v___x_3042_ = lean_array_get_size(v_alts_3040_);
v___x_3043_ = lean_box(0);
v___x_3044_ = lean_nat_dec_lt(v___x_3041_, v___x_3042_);
if (v___x_3044_ == 0)
{
lean_object* v___x_3046_; 
lean_dec_ref(v_alts_3040_);
if (v_isShared_3039_ == 0)
{
lean_ctor_set_tag(v___x_3038_, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3043_);
v___x_3046_ = v___x_3038_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3047_; 
v_reuseFailAlloc_3047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3047_, 0, v___x_3043_);
v___x_3046_ = v_reuseFailAlloc_3047_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
return v___x_3046_;
}
}
else
{
size_t v___x_3048_; size_t v___x_3049_; lean_object* v___x_3050_; 
lean_del_object(v___x_3038_);
v___x_3048_ = ((size_t)0ULL);
v___x_3049_ = lean_usize_of_nat(v___x_3042_);
v___x_3050_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(v_alts_3040_, v___x_3048_, v___x_3049_, v___x_3043_, v_a_3012_, v_a_3013_, v_a_3014_, v_a_3015_, v_a_3016_);
lean_dec_ref(v_alts_3040_);
return v___x_3050_;
}
}
}
case 5:
{
lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3059_; 
v_isSharedCheck_3059_ = !lean_is_exclusive(v_c_3011_);
if (v_isSharedCheck_3059_ == 0)
{
lean_object* v_unused_3060_; 
v_unused_3060_ = lean_ctor_get(v_c_3011_, 0);
lean_dec(v_unused_3060_);
v___x_3053_ = v_c_3011_;
v_isShared_3054_ = v_isSharedCheck_3059_;
goto v_resetjp_3052_;
}
else
{
lean_dec(v_c_3011_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3059_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v___x_3055_; lean_object* v___x_3057_; 
v___x_3055_ = lean_box(0);
if (v_isShared_3054_ == 0)
{
lean_ctor_set_tag(v___x_3053_, 0);
lean_ctor_set(v___x_3053_, 0, v___x_3055_);
v___x_3057_ = v___x_3053_;
goto v_reusejp_3056_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v___x_3055_);
v___x_3057_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3056_;
}
v_reusejp_3056_:
{
return v___x_3057_;
}
}
}
case 6:
{
lean_object* v___x_3062_; uint8_t v_isShared_3063_; uint8_t v_isSharedCheck_3068_; 
v_isSharedCheck_3068_ = !lean_is_exclusive(v_c_3011_);
if (v_isSharedCheck_3068_ == 0)
{
lean_object* v_unused_3069_; 
v_unused_3069_ = lean_ctor_get(v_c_3011_, 0);
lean_dec(v_unused_3069_);
v___x_3062_ = v_c_3011_;
v_isShared_3063_ = v_isSharedCheck_3068_;
goto v_resetjp_3061_;
}
else
{
lean_dec(v_c_3011_);
v___x_3062_ = lean_box(0);
v_isShared_3063_ = v_isSharedCheck_3068_;
goto v_resetjp_3061_;
}
v_resetjp_3061_:
{
lean_object* v___x_3064_; lean_object* v___x_3066_; 
v___x_3064_ = lean_box(0);
if (v_isShared_3063_ == 0)
{
lean_ctor_set_tag(v___x_3062_, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3064_);
v___x_3066_ = v___x_3062_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v___x_3064_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
case 8:
{
lean_object* v_k_3070_; 
v_k_3070_ = lean_ctor_get(v_c_3011_, 3);
lean_inc_ref(v_k_3070_);
lean_dec_ref_known(v_c_3011_, 4);
v_c_3011_ = v_k_3070_;
goto _start;
}
case 9:
{
lean_object* v_k_3072_; 
v_k_3072_ = lean_ctor_get(v_c_3011_, 5);
lean_inc_ref(v_k_3072_);
lean_dec_ref_known(v_c_3011_, 6);
v_c_3011_ = v_k_3072_;
goto _start;
}
case 14:
{
lean_object* v_k_3074_; 
v_k_3074_ = lean_ctor_get(v_c_3011_, 3);
lean_inc_ref(v_k_3074_);
lean_dec_ref_known(v_c_3011_, 4);
v_c_3011_ = v_k_3074_;
goto _start;
}
case 15:
{
lean_object* v___x_3077_; uint8_t v_isShared_3078_; uint8_t v_isSharedCheck_3083_; 
v_isSharedCheck_3083_ = !lean_is_exclusive(v_c_3011_);
if (v_isSharedCheck_3083_ == 0)
{
lean_object* v_unused_3084_; 
v_unused_3084_ = lean_ctor_get(v_c_3011_, 0);
lean_dec(v_unused_3084_);
v___x_3077_ = v_c_3011_;
v_isShared_3078_ = v_isSharedCheck_3083_;
goto v_resetjp_3076_;
}
else
{
lean_dec(v_c_3011_);
v___x_3077_ = lean_box(0);
v_isShared_3078_ = v_isSharedCheck_3083_;
goto v_resetjp_3076_;
}
v_resetjp_3076_:
{
lean_object* v___x_3079_; lean_object* v___x_3081_; 
v___x_3079_ = lean_box(0);
if (v_isShared_3078_ == 0)
{
lean_ctor_set_tag(v___x_3077_, 0);
lean_ctor_set(v___x_3077_, 0, v___x_3079_);
v___x_3081_ = v___x_3077_;
goto v_reusejp_3080_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v___x_3079_);
v___x_3081_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3080_;
}
v_reusejp_3080_:
{
return v___x_3081_;
}
}
}
default: 
{
lean_object* v___x_3085_; lean_object* v___x_3086_; 
lean_dec_ref(v_c_3011_);
v___x_3085_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___closed__1);
v___x_3086_ = l_panic___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__1(v___x_3085_, v_a_3012_, v_a_3013_, v_a_3014_, v_a_3015_, v_a_3016_);
return v___x_3086_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(lean_object* v_as_3087_, size_t v_i_3088_, size_t v_stop_3089_, lean_object* v_b_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_){
_start:
{
lean_object* v___y_3098_; uint8_t v___x_3104_; 
v___x_3104_ = lean_usize_dec_eq(v_i_3088_, v_stop_3089_);
if (v___x_3104_ == 0)
{
lean_object* v___x_3105_; 
v___x_3105_ = lean_array_uget_borrowed(v_as_3087_, v_i_3088_);
switch(lean_obj_tag(v___x_3105_))
{
case 0:
{
lean_object* v_code_3106_; 
v_code_3106_ = lean_ctor_get(v___x_3105_, 2);
lean_inc_ref(v_code_3106_);
v___y_3098_ = v_code_3106_;
goto v___jp_3097_;
}
case 1:
{
lean_object* v_code_3107_; 
v_code_3107_ = lean_ctor_get(v___x_3105_, 1);
lean_inc_ref(v_code_3107_);
v___y_3098_ = v_code_3107_;
goto v___jp_3097_;
}
case 2:
{
lean_object* v_code_3108_; 
v_code_3108_ = lean_ctor_get(v___x_3105_, 0);
lean_inc_ref(v_code_3108_);
v___y_3098_ = v_code_3108_;
goto v___jp_3097_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_3109_; 
v___x_3109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3109_, 0, v_b_3090_);
return v___x_3109_;
}
v___jp_3097_:
{
lean_object* v___x_3099_; 
v___x_3099_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v___y_3098_, v___y_3091_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_);
if (lean_ptr_tag(v___x_3099_) == 0)
{
lean_object* v_a_3100_; size_t v___x_3101_; size_t v___x_3102_; 
v_a_3100_ = lean_ctor_get(v___x_3099_, 0);
lean_inc(v_a_3100_);
lean_dec_ref_known(v___x_3099_, 1);
v___x_3101_ = ((size_t)1ULL);
v___x_3102_ = lean_usize_add(v_i_3088_, v___x_3101_);
v_i_3088_ = v___x_3102_;
v_b_3090_ = v_a_3100_;
goto _start;
}
else
{
return v___x_3099_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0___boxed(lean_object* v_as_3110_, lean_object* v_i_3111_, lean_object* v_stop_3112_, lean_object* v_b_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
size_t v_i_boxed_3120_; size_t v_stop_boxed_3121_; lean_object* v_res_3122_; 
v_i_boxed_3120_ = lean_unbox_usize(v_i_3111_);
lean_dec(v_i_3111_);
v_stop_boxed_3121_ = lean_unbox_usize(v_stop_3112_);
lean_dec(v_stop_3112_);
v_res_3122_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets_spec__0(v_as_3110_, v_i_boxed_3120_, v_stop_boxed_3121_, v_b_3113_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_);
lean_dec(v___y_3118_);
lean_dec_ref(v___y_3117_);
lean_dec(v___y_3116_);
lean_dec_ref(v___y_3115_);
lean_dec(v___y_3114_);
lean_dec_ref(v_as_3110_);
return v_res_3122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets___boxed(lean_object* v_c_3123_, lean_object* v_a_3124_, lean_object* v_a_3125_, lean_object* v_a_3126_, lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_){
_start:
{
lean_object* v_res_3130_; 
v_res_3130_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_c_3123_, v_a_3124_, v_a_3125_, v_a_3126_, v_a_3127_, v_a_3128_);
lean_dec(v_a_3128_);
lean_dec_ref(v_a_3127_);
lean_dec(v_a_3126_);
lean_dec_ref(v_a_3125_);
lean_dec(v_a_3124_);
return v_res_3130_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3131_; 
v___x_3131_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3131_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; 
v___x_3132_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__0);
v___x_3133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3132_);
return v___x_3133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg(){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___closed__1);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg___boxed(lean_object* v___dummy_3136_){
_start:
{
lean_object* v_res_3137_; 
v_res_3137_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg();
return v_res_3137_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3138_; 
v___x_3138_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___redArg();
return v___x_3138_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0(lean_object* v_00_u03b2_3139_){
_start:
{
lean_object* v___x_3140_; 
v___x_3140_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
return v___x_3140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(lean_object* v_f_3141_, lean_object* v_v_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_){
_start:
{
if (lean_ptr_tag(v_v_3142_) == 0)
{
lean_object* v_code_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3173_; 
v_code_3149_ = lean_ctor_get(v_v_3142_, 0);
v_isSharedCheck_3173_ = !lean_is_exclusive(v_v_3142_);
if (v_isSharedCheck_3173_ == 0)
{
v___x_3151_ = v_v_3142_;
v_isShared_3152_ = v_isSharedCheck_3173_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_code_3149_);
lean_dec(v_v_3142_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3173_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v___x_3153_; 
lean_inc(v___y_3147_);
lean_inc_ref(v___y_3146_);
lean_inc(v___y_3145_);
lean_inc_ref(v___y_3144_);
lean_inc_ref(v___y_3143_);
v___x_3153_ = lean_apply_7(v_f_3141_, v_code_3149_, v___y_3143_, v___y_3144_, v___y_3145_, v___y_3146_, v___y_3147_, lean_box(0));
if (lean_ptr_tag(v___x_3153_) == 0)
{
lean_object* v_a_3154_; lean_object* v___x_3156_; uint8_t v_isShared_3157_; uint8_t v_isSharedCheck_3164_; 
v_a_3154_ = lean_ctor_get(v___x_3153_, 0);
v_isSharedCheck_3164_ = !lean_is_exclusive(v___x_3153_);
if (v_isSharedCheck_3164_ == 0)
{
v___x_3156_ = v___x_3153_;
v_isShared_3157_ = v_isSharedCheck_3164_;
goto v_resetjp_3155_;
}
else
{
lean_inc(v_a_3154_);
lean_dec(v___x_3153_);
v___x_3156_ = lean_box(0);
v_isShared_3157_ = v_isSharedCheck_3164_;
goto v_resetjp_3155_;
}
v_resetjp_3155_:
{
lean_object* v___x_3159_; 
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 0, v_a_3154_);
v___x_3159_ = v___x_3151_;
goto v_reusejp_3158_;
}
else
{
lean_object* v_reuseFailAlloc_3163_; 
v_reuseFailAlloc_3163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3163_, 0, v_a_3154_);
v___x_3159_ = v_reuseFailAlloc_3163_;
goto v_reusejp_3158_;
}
v_reusejp_3158_:
{
lean_object* v___x_3161_; 
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 0, v___x_3159_);
v___x_3161_ = v___x_3156_;
goto v_reusejp_3160_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v___x_3159_);
v___x_3161_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3160_;
}
v_reusejp_3160_:
{
return v___x_3161_;
}
}
}
}
else
{
lean_object* v_a_3165_; lean_object* v___x_3167_; uint8_t v_isShared_3168_; uint8_t v_isSharedCheck_3172_; 
lean_del_object(v___x_3151_);
v_a_3165_ = lean_ctor_get(v___x_3153_, 0);
v_isSharedCheck_3172_ = !lean_is_exclusive(v___x_3153_);
if (v_isSharedCheck_3172_ == 0)
{
v___x_3167_ = v___x_3153_;
v_isShared_3168_ = v_isSharedCheck_3172_;
goto v_resetjp_3166_;
}
else
{
lean_inc(v_a_3165_);
lean_dec(v___x_3153_);
v___x_3167_ = lean_box(0);
v_isShared_3168_ = v_isSharedCheck_3172_;
goto v_resetjp_3166_;
}
v_resetjp_3166_:
{
lean_object* v___x_3170_; 
if (v_isShared_3168_ == 0)
{
v___x_3170_ = v___x_3167_;
goto v_reusejp_3169_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v_a_3165_);
v___x_3170_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3169_;
}
v_reusejp_3169_:
{
return v___x_3170_;
}
}
}
}
}
else
{
lean_object* v___x_3174_; 
lean_dec_ref(v_f_3141_);
v___x_3174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3174_, 0, v_v_3142_);
return v___x_3174_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg___boxed(lean_object* v_f_3175_, lean_object* v_v_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v_f_3175_, v_v_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_);
lean_dec(v___y_3181_);
lean_dec_ref(v___y_3180_);
lean_dec(v___y_3179_);
lean_dec_ref(v___y_3178_);
lean_dec_ref(v___y_3177_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(uint8_t v_pu_3184_, lean_object* v_f_3185_, lean_object* v_v_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v___x_3193_; 
v___x_3193_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v_f_3185_, v_v_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___boxed(lean_object* v_pu_3194_, lean_object* v_f_3195_, lean_object* v_v_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_){
_start:
{
uint8_t v_pu_boxed_3203_; lean_object* v_res_3204_; 
v_pu_boxed_3203_ = lean_unbox(v_pu_3194_);
v_res_3204_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1(v_pu_boxed_3203_, v_f_3195_, v_v_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_);
lean_dec(v___y_3201_);
lean_dec_ref(v___y_3200_);
lean_dec(v___y_3199_);
lean_dec_ref(v___y_3198_);
lean_dec_ref(v___y_3197_);
return v_res_3204_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(lean_object* v_code_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_){
_start:
{
lean_object* v_alreadyFound_3213_; uint8_t v_relaxedReuse_3214_; lean_object* v_ownedness_3215_; lean_object* v___y_3216_; lean_object* v___y_3217_; lean_object* v___y_3218_; lean_object* v___y_3219_; uint8_t v_relaxedReuse_3222_; 
v_relaxedReuse_3222_ = lean_ctor_get_uint8(v___y_3206_, sizeof(void*)*2);
if (v_relaxedReuse_3222_ == 0)
{
lean_object* v_ownedness_3223_; lean_object* v___x_3224_; 
v_ownedness_3223_ = lean_ctor_get(v___y_3206_, 1);
v___x_3224_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v_alreadyFound_3213_ = v___x_3224_;
v_relaxedReuse_3214_ = v_relaxedReuse_3222_;
v_ownedness_3215_ = v_ownedness_3223_;
v___y_3216_ = v___y_3207_;
v___y_3217_ = v___y_3208_;
v___y_3218_ = v___y_3209_;
v___y_3219_ = v___y_3210_;
goto v___jp_3212_;
}
else
{
lean_object* v_ownedness_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; 
v_ownedness_3225_ = lean_ctor_get(v___y_3206_, 1);
v___x_3226_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v___x_3227_ = lean_st_mk_ref(v___x_3226_);
lean_inc_ref(v_code_3205_);
v___x_3228_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_collectResets(v_code_3205_, v___x_3227_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
if (lean_ptr_tag(v___x_3228_) == 0)
{
lean_object* v___x_3229_; 
lean_dec_ref_known(v___x_3228_, 1);
v___x_3229_ = lean_st_ref_get(v___x_3227_);
lean_dec(v___x_3227_);
v_alreadyFound_3213_ = v___x_3229_;
v_relaxedReuse_3214_ = v_relaxedReuse_3222_;
v_ownedness_3215_ = v_ownedness_3225_;
v___y_3216_ = v___y_3207_;
v___y_3217_ = v___y_3208_;
v___y_3218_ = v___y_3209_;
v___y_3219_ = v___y_3210_;
goto v___jp_3212_;
}
else
{
lean_object* v_a_3230_; lean_object* v___x_3232_; uint8_t v_isShared_3233_; uint8_t v_isSharedCheck_3237_; 
lean_dec(v___x_3227_);
lean_dec_ref(v_code_3205_);
v_a_3230_ = lean_ctor_get(v___x_3228_, 0);
v_isSharedCheck_3237_ = !lean_is_exclusive(v___x_3228_);
if (v_isSharedCheck_3237_ == 0)
{
v___x_3232_ = v___x_3228_;
v_isShared_3233_ = v_isSharedCheck_3237_;
goto v_resetjp_3231_;
}
else
{
lean_inc(v_a_3230_);
lean_dec(v___x_3228_);
v___x_3232_ = lean_box(0);
v_isShared_3233_ = v_isSharedCheck_3237_;
goto v_resetjp_3231_;
}
v_resetjp_3231_:
{
lean_object* v___x_3235_; 
if (v_isShared_3233_ == 0)
{
v___x_3235_ = v___x_3232_;
goto v_reusejp_3234_;
}
else
{
lean_object* v_reuseFailAlloc_3236_; 
v_reuseFailAlloc_3236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3236_, 0, v_a_3230_);
v___x_3235_ = v_reuseFailAlloc_3236_;
goto v_reusejp_3234_;
}
v_reusejp_3234_:
{
return v___x_3235_;
}
}
}
}
v___jp_3212_:
{
lean_object* v___x_3220_; lean_object* v___x_3221_; 
lean_inc_ref(v_ownedness_3215_);
v___x_3220_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3220_, 0, v_alreadyFound_3213_);
lean_ctor_set(v___x_3220_, 1, v_ownedness_3215_);
lean_ctor_set_uint8(v___x_3220_, sizeof(void*)*2, v_relaxedReuse_3214_);
v___x_3221_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Code_insertResetReuse(v_code_3205_, v___x_3220_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_);
lean_dec_ref_known(v___x_3220_, 2);
return v___x_3221_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0___boxed(lean_object* v_code_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_){
_start:
{
lean_object* v_res_3245_; 
v_res_3245_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___lam__0(v_code_3238_, v___y_3239_, v___y_3240_, v___y_3241_, v___y_3242_, v___y_3243_);
lean_dec(v___y_3243_);
lean_dec_ref(v___y_3242_);
lean_dec(v___y_3241_);
lean_dec_ref(v___y_3240_);
lean_dec_ref(v___y_3239_);
return v_res_3245_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(lean_object* v_decl_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_){
_start:
{
lean_object* v_toSignature_3254_; lean_object* v_value_3255_; uint8_t v_recursive_3256_; lean_object* v_inlineAttr_x3f_3257_; lean_object* v___x_3259_; uint8_t v_isShared_3260_; uint8_t v_isSharedCheck_3282_; 
v_toSignature_3254_ = lean_ctor_get(v_decl_3247_, 0);
v_value_3255_ = lean_ctor_get(v_decl_3247_, 1);
v_recursive_3256_ = lean_ctor_get_uint8(v_decl_3247_, sizeof(void*)*3);
v_inlineAttr_x3f_3257_ = lean_ctor_get(v_decl_3247_, 2);
v_isSharedCheck_3282_ = !lean_is_exclusive(v_decl_3247_);
if (v_isSharedCheck_3282_ == 0)
{
v___x_3259_ = v_decl_3247_;
v_isShared_3260_ = v_isSharedCheck_3282_;
goto v_resetjp_3258_;
}
else
{
lean_inc(v_inlineAttr_x3f_3257_);
lean_inc(v_value_3255_);
lean_inc(v_toSignature_3254_);
lean_dec(v_decl_3247_);
v___x_3259_ = lean_box(0);
v_isShared_3260_ = v_isSharedCheck_3282_;
goto v_resetjp_3258_;
}
v_resetjp_3258_:
{
lean_object* v___f_3261_; lean_object* v___x_3262_; 
v___f_3261_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___closed__0));
v___x_3262_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__1___redArg(v___f_3261_, v_value_3255_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_);
if (lean_ptr_tag(v___x_3262_) == 0)
{
lean_object* v_a_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3273_; 
v_a_3263_ = lean_ctor_get(v___x_3262_, 0);
v_isSharedCheck_3273_ = !lean_is_exclusive(v___x_3262_);
if (v_isSharedCheck_3273_ == 0)
{
v___x_3265_ = v___x_3262_;
v_isShared_3266_ = v_isSharedCheck_3273_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_a_3263_);
lean_dec(v___x_3262_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3273_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v___x_3268_; 
if (v_isShared_3260_ == 0)
{
lean_ctor_set(v___x_3259_, 1, v_a_3263_);
v___x_3268_ = v___x_3259_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3272_; 
v_reuseFailAlloc_3272_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3272_, 0, v_toSignature_3254_);
lean_ctor_set(v_reuseFailAlloc_3272_, 1, v_a_3263_);
lean_ctor_set(v_reuseFailAlloc_3272_, 2, v_inlineAttr_x3f_3257_);
lean_ctor_set_uint8(v_reuseFailAlloc_3272_, sizeof(void*)*3, v_recursive_3256_);
v___x_3268_ = v_reuseFailAlloc_3272_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
lean_object* v___x_3270_; 
if (v_isShared_3266_ == 0)
{
lean_ctor_set(v___x_3265_, 0, v___x_3268_);
v___x_3270_ = v___x_3265_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v___x_3268_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
return v___x_3270_;
}
}
}
}
else
{
lean_object* v_a_3274_; lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3281_; 
lean_del_object(v___x_3259_);
lean_dec(v_inlineAttr_x3f_3257_);
lean_dec_ref(v_toSignature_3254_);
v_a_3274_ = lean_ctor_get(v___x_3262_, 0);
v_isSharedCheck_3281_ = !lean_is_exclusive(v___x_3262_);
if (v_isSharedCheck_3281_ == 0)
{
v___x_3276_ = v___x_3262_;
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
else
{
lean_inc(v_a_3274_);
lean_dec(v___x_3262_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v___x_3279_; 
if (v_isShared_3277_ == 0)
{
v___x_3279_ = v___x_3276_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v_a_3274_);
v___x_3279_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
return v___x_3279_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore___boxed(lean_object* v_decl_3283_, lean_object* v_a_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_){
_start:
{
lean_object* v_res_3290_; 
v_res_3290_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v_decl_3283_, v_a_3284_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_);
lean_dec(v_a_3288_);
lean_dec_ref(v_a_3287_);
lean_dec(v_a_3286_);
lean_dec_ref(v_a_3285_);
lean_dec_ref(v_a_3284_);
return v_res_3290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(lean_object* v_decl_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_, lean_object* v_a_3294_, lean_object* v_a_3295_){
_start:
{
lean_object* v___x_3297_; 
v___x_3297_ = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_3292_);
if (lean_ptr_tag(v___x_3297_) == 0)
{
lean_object* v_a_3298_; lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3325_; 
v_a_3298_ = lean_ctor_get(v___x_3297_, 0);
v_isSharedCheck_3325_ = !lean_is_exclusive(v___x_3297_);
if (v_isSharedCheck_3325_ == 0)
{
v___x_3300_ = v___x_3297_;
v_isShared_3301_ = v_isSharedCheck_3325_;
goto v_resetjp_3299_;
}
else
{
lean_inc(v_a_3298_);
lean_dec(v___x_3297_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3325_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
uint8_t v_resetReuse_3302_; 
v_resetReuse_3302_ = lean_ctor_get_uint8(v_a_3298_, sizeof(void*)*4 + 2);
lean_dec(v_a_3298_);
if (v_resetReuse_3302_ == 0)
{
lean_object* v___x_3304_; 
if (v_isShared_3301_ == 0)
{
lean_ctor_set(v___x_3300_, 0, v_decl_3291_);
v___x_3304_ = v___x_3300_;
goto v_reusejp_3303_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v_decl_3291_);
v___x_3304_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3303_;
}
v_reusejp_3303_:
{
return v___x_3304_;
}
}
else
{
lean_object* v___x_3306_; 
lean_del_object(v___x_3300_);
lean_inc_ref(v_decl_3291_);
v___x_3306_ = l_Lean_Compiler_LCNF_Decl_analyzePropagatedBorrows(v_decl_3291_, v_a_3292_, v_a_3293_, v_a_3294_, v_a_3295_);
if (lean_ptr_tag(v___x_3306_) == 0)
{
lean_object* v_a_3307_; lean_object* v___x_3308_; 
v_a_3307_ = lean_ctor_get(v___x_3306_, 0);
lean_inc_n(v_a_3307_, 2);
lean_dec_ref_known(v___x_3306_, 1);
v___x_3308_ = l_Lean_Compiler_LCNF_Decl_applyOwnedness(v_decl_3291_, v_a_3307_, v_a_3292_, v_a_3293_, v_a_3294_, v_a_3295_);
if (lean_ptr_tag(v___x_3308_) == 0)
{
lean_object* v_a_3309_; lean_object* v___x_3310_; uint8_t v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; 
v_a_3309_ = lean_ctor_get(v___x_3308_, 0);
lean_inc(v_a_3309_);
lean_dec_ref_known(v___x_3308_, 1);
v___x_3310_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore_spec__0___closed__0);
v___x_3311_ = 0;
lean_inc(v_a_3307_);
v___x_3312_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3312_, 0, v___x_3310_);
lean_ctor_set(v___x_3312_, 1, v_a_3307_);
lean_ctor_set_uint8(v___x_3312_, sizeof(void*)*2, v___x_3311_);
v___x_3313_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v_a_3309_, v___x_3312_, v_a_3292_, v_a_3293_, v_a_3294_, v_a_3295_);
lean_dec_ref_known(v___x_3312_, 2);
if (lean_ptr_tag(v___x_3313_) == 0)
{
lean_object* v_a_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v_a_3314_ = lean_ctor_get(v___x_3313_, 0);
lean_inc(v_a_3314_);
lean_dec_ref_known(v___x_3313_, 1);
v___x_3315_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3315_, 0, v___x_3310_);
lean_ctor_set(v___x_3315_, 1, v_a_3307_);
lean_ctor_set_uint8(v___x_3315_, sizeof(void*)*2, v_resetReuse_3302_);
v___x_3316_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuseCore(v_a_3314_, v___x_3315_, v_a_3292_, v_a_3293_, v_a_3294_, v_a_3295_);
lean_dec_ref_known(v___x_3315_, 2);
return v___x_3316_;
}
else
{
lean_dec(v_a_3307_);
return v___x_3313_;
}
}
else
{
lean_dec(v_a_3307_);
return v___x_3308_;
}
}
else
{
lean_object* v_a_3317_; lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3324_; 
lean_dec_ref(v_decl_3291_);
v_a_3317_ = lean_ctor_get(v___x_3306_, 0);
v_isSharedCheck_3324_ = !lean_is_exclusive(v___x_3306_);
if (v_isSharedCheck_3324_ == 0)
{
v___x_3319_ = v___x_3306_;
v_isShared_3320_ = v_isSharedCheck_3324_;
goto v_resetjp_3318_;
}
else
{
lean_inc(v_a_3317_);
lean_dec(v___x_3306_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3324_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
lean_object* v___x_3322_; 
if (v_isShared_3320_ == 0)
{
v___x_3322_ = v___x_3319_;
goto v_reusejp_3321_;
}
else
{
lean_object* v_reuseFailAlloc_3323_; 
v_reuseFailAlloc_3323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3323_, 0, v_a_3317_);
v___x_3322_ = v_reuseFailAlloc_3323_;
goto v_reusejp_3321_;
}
v_reusejp_3321_:
{
return v___x_3322_;
}
}
}
}
}
}
else
{
lean_object* v_a_3326_; lean_object* v___x_3328_; uint8_t v_isShared_3329_; uint8_t v_isSharedCheck_3333_; 
lean_dec_ref(v_decl_3291_);
v_a_3326_ = lean_ctor_get(v___x_3297_, 0);
v_isSharedCheck_3333_ = !lean_is_exclusive(v___x_3297_);
if (v_isSharedCheck_3333_ == 0)
{
v___x_3328_ = v___x_3297_;
v_isShared_3329_ = v_isSharedCheck_3333_;
goto v_resetjp_3327_;
}
else
{
lean_inc(v_a_3326_);
lean_dec(v___x_3297_);
v___x_3328_ = lean_box(0);
v_isShared_3329_ = v_isSharedCheck_3333_;
goto v_resetjp_3327_;
}
v_resetjp_3327_:
{
lean_object* v___x_3331_; 
if (v_isShared_3329_ == 0)
{
v___x_3331_ = v___x_3328_;
goto v_reusejp_3330_;
}
else
{
lean_object* v_reuseFailAlloc_3332_; 
v_reuseFailAlloc_3332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3332_, 0, v_a_3326_);
v___x_3331_ = v_reuseFailAlloc_3332_;
goto v_reusejp_3330_;
}
v_reusejp_3330_:
{
return v___x_3331_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse___boxed(lean_object* v_decl_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_, lean_object* v_a_3339_){
_start:
{
lean_object* v_res_3340_; 
v_res_3340_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse(v_decl_3334_, v_a_3335_, v_a_3336_, v_a_3337_, v_a_3338_);
lean_dec(v_a_3338_);
lean_dec_ref(v_a_3337_);
lean_dec(v_a_3336_);
lean_dec_ref(v_a_3335_);
return v_res_3340_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_insertResetReuse___closed__3(void){
_start:
{
lean_object* v___x_3345_; lean_object* v___x_3346_; uint8_t v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; 
v___x_3345_ = lean_unsigned_to_nat(0u);
v___x_3346_ = ((lean_object*)(l_Lean_Compiler_LCNF_insertResetReuse___closed__2));
v___x_3347_ = 2;
v___x_3348_ = ((lean_object*)(l_Lean_Compiler_LCNF_insertResetReuse___closed__1));
v___x_3349_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_3348_, v___x_3347_, v___x_3346_, v___x_3345_);
return v___x_3349_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_insertResetReuse(void){
_start:
{
lean_object* v___x_3350_; 
v___x_3350_ = lean_obj_once(&l_Lean_Compiler_LCNF_insertResetReuse___closed__3, &l_Lean_Compiler_LCNF_insertResetReuse___closed__3_once, _init_l_Lean_Compiler_LCNF_insertResetReuse___closed__3);
return v___x_3350_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3406_ = lean_unsigned_to_nat(2506150707u);
v___x_3407_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3408_ = l_Lean_Name_num___override(v___x_3407_, v___x_3406_);
return v___x_3408_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; 
v___x_3410_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3411_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_3412_ = l_Lean_Name_str___override(v___x_3411_, v___x_3410_);
return v___x_3412_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; 
v___x_3414_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3415_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_3416_ = l_Lean_Name_str___override(v___x_3415_, v___x_3414_);
return v___x_3416_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; 
v___x_3417_ = lean_unsigned_to_nat(2u);
v___x_3418_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_3419_ = l_Lean_Name_num___override(v___x_3418_, v___x_3417_);
return v___x_3419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3421_; uint8_t v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; 
v___x_3421_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_));
v___x_3422_ = 1;
v___x_3423_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_);
v___x_3424_ = l_Lean_registerTraceClass(v___x_3421_, v___x_3422_, v___x_3423_);
return v___x_3424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2____boxed(lean_object* v_a_3425_){
_start:
{
lean_object* v_res_3426_; 
v_res_3426_ = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_();
return v_res_3426_;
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
res = l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ResetReuse_2506150707____hygCtx___hyg_2_();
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
