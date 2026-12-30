// Lean compiler output
// Module: Lean.Meta.Sym.LiftLet
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.ReplaceS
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
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_EStateM_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_seqRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
uint8_t lean_usize_dec_lt(size_t, size_t);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Std_HashMap_instInhabited___redArg();
lean_object* l_EStateM_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
static const lean_string_object l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instInhabitedDecl;
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv_unsafe__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv_unsafe__1___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv_unsafe__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__1, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_map, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_pure, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_seqRight, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_bind, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.ReplaceS"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Sym.Internal.liftBuilderM"};
static const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`Sym.liftLets` internal error, input term is not closed"};
static const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3;
static const lean_string_object l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.go.visit"};
static const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Meta.Sym.LiftLet"};
static const lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "_private.Lean.Meta.Sym.LiftLet.0.Lean.Meta.Sym.LiftLet.mkLets"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "assertion violation: p < i\n          "};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_liftLets___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_liftLets___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_liftLets___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_liftLets___closed__1;
static const lean_array_object l_Lean_Meta_Sym_liftLets___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_liftLets___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_liftLets___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_liftLets___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_liftLets___closed__3;
static const lean_string_object l_Lean_Meta_Sym_liftLets___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`Sym.liftLets` internal error, input term has loose bound variables"};
static const lean_object* l_Lean_Meta_Sym_liftLets___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_liftLets___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Sym_liftLets___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_liftLets___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_liftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_liftLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__3(void){
_start:
{
uint8_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_7_ = 0;
v___x_8_ = lean_box(0);
v___x_9_ = lean_obj_once(&l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__2, &l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__2_once, _init_l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__2);
v___x_10_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_8_);
lean_ctor_set(v___x_10_, 2, v___x_9_);
lean_ctor_set(v___x_10_, 3, v___x_9_);
lean_ctor_set_uint8(v___x_10_, sizeof(void*)*4, v___x_7_);
return v___x_10_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default(void){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_once(&l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__3, &l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__3_once, _init_l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default___closed__3);
return v___x_11_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instInhabitedDecl(void){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default;
return v___x_12_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv_unsafe__1(lean_object* v_xs_13_){
_start:
{
size_t v___x_14_; size_t v___x_15_; size_t v___x_16_; uint64_t v___x_17_; 
v___x_14_ = lean_ptr_addr(v_xs_13_);
v___x_15_ = ((size_t)3ULL);
v___x_16_ = lean_usize_shift_right(v___x_14_, v___x_15_);
v___x_17_ = lean_usize_to_uint64(v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv_unsafe__1___boxed(lean_object* v_xs_18_){
_start:
{
uint64_t v_res_19_; lean_object* v_r_20_; 
v_res_19_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv_unsafe__1(v_xs_18_);
lean_dec_ref(v_xs_18_);
v_r_20_ = lean_box_uint64(v_res_19_);
return v_r_20_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv(lean_object* v_xs_21_){
_start:
{
size_t v___x_22_; size_t v___x_23_; size_t v___x_24_; uint64_t v___x_25_; 
v___x_22_ = lean_ptr_addr(v_xs_21_);
v___x_23_ = ((size_t)3ULL);
v___x_24_ = lean_usize_shift_right(v___x_22_, v___x_23_);
v___x_25_ = lean_usize_to_uint64(v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv___boxed(lean_object* v_xs_26_){
_start:
{
uint64_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hashPtrEnv(v_xs_26_);
lean_dec_ref(v_xs_26_);
v_r_28_ = lean_box_uint64(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv_unsafe__1(lean_object* v_xs_29_, lean_object* v_ys_30_){
_start:
{
size_t v___x_31_; size_t v___x_32_; uint8_t v___x_33_; 
v___x_31_ = lean_ptr_addr(v_xs_29_);
v___x_32_ = lean_ptr_addr(v_ys_30_);
v___x_33_ = lean_usize_dec_eq(v___x_31_, v___x_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv_unsafe__1___boxed(lean_object* v_xs_34_, lean_object* v_ys_35_){
_start:
{
uint8_t v_res_36_; lean_object* v_r_37_; 
v_res_36_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv_unsafe__1(v_xs_34_, v_ys_35_);
lean_dec_ref(v_ys_35_);
lean_dec_ref(v_xs_34_);
v_r_37_ = lean_box(v_res_36_);
return v_r_37_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv(lean_object* v_xs_38_, lean_object* v_ys_39_){
_start:
{
size_t v___x_40_; size_t v___x_41_; uint8_t v___x_42_; 
v___x_40_ = lean_ptr_addr(v_xs_38_);
v___x_41_ = lean_ptr_addr(v_ys_39_);
v___x_42_ = lean_usize_dec_eq(v___x_40_, v___x_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv___boxed(lean_object* v_xs_43_, lean_object* v_ys_44_){
_start:
{
uint8_t v_res_45_; lean_object* v_r_46_; 
v_res_45_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_isSameEnv(v_xs_43_, v_ys_44_);
lean_dec_ref(v_ys_44_);
lean_dec_ref(v_xs_43_);
v_r_46_ = lean_box(v_res_45_);
return v_r_46_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___lam__0(lean_object* v_k_47_){
_start:
{
size_t v___x_48_; size_t v___x_49_; size_t v___x_50_; uint64_t v___x_51_; 
v___x_48_ = lean_ptr_addr(v_k_47_);
v___x_49_ = ((size_t)3ULL);
v___x_50_ = lean_usize_shift_right(v___x_48_, v___x_49_);
v___x_51_ = lean_usize_to_uint64(v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___lam__0___boxed(lean_object* v_k_52_){
_start:
{
uint64_t v_res_53_; lean_object* v_r_54_; 
v_res_53_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instHashableEnvPtr___lam__0(v_k_52_);
lean_dec_ref(v_k_52_);
v_r_54_ = lean_box_uint64(v_res_53_);
return v_r_54_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___lam__0(lean_object* v_k_u2081_57_, lean_object* v_k_u2082_58_){
_start:
{
size_t v___x_59_; size_t v___x_60_; uint8_t v___x_61_; 
v___x_59_ = lean_ptr_addr(v_k_u2081_57_);
v___x_60_ = lean_ptr_addr(v_k_u2082_58_);
v___x_61_ = lean_usize_dec_eq(v___x_59_, v___x_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___lam__0___boxed(lean_object* v_k_u2081_62_, lean_object* v_k_u2082_63_){
_start:
{
uint8_t v_res_64_; lean_object* v_r_65_; 
v_res_64_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instBEqEnvPtr___lam__0(v_k_u2081_62_, v_k_u2082_63_);
lean_dec_ref(v_k_u2082_63_);
lean_dec_ref(v_k_u2081_62_);
v_r_65_ = lean_box(v_res_64_);
return v_r_65_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_68_, lean_object* v_x_69_){
_start:
{
if (!lean_is_scalar(v_x_69_))
{
lean_object* v_key_70_; lean_object* v_value_71_; lean_object* v_tail_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_98_; 
v_key_70_ = lean_ctor_get(v_x_69_, 0);
v_value_71_ = lean_ctor_get(v_x_69_, 1);
v_tail_72_ = lean_ctor_get(v_x_69_, 2);
v_isSharedCheck_98_ = !lean_is_exclusive(v_x_69_);
if (v_isSharedCheck_98_ == 0)
{
v___x_74_ = v_x_69_;
v_isShared_75_ = v_isSharedCheck_98_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_tail_72_);
lean_inc(v_value_71_);
lean_inc(v_key_70_);
lean_dec(v_x_69_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_98_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; size_t v___x_77_; size_t v___x_78_; size_t v___x_79_; uint64_t v___x_80_; uint64_t v___x_81_; uint64_t v___x_82_; uint64_t v_fold_83_; uint64_t v___x_84_; uint64_t v___x_85_; uint64_t v___x_86_; size_t v___x_87_; size_t v___x_88_; size_t v___x_89_; size_t v___x_90_; size_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_94_; 
v___x_76_ = lean_array_get_size(v_x_68_);
v___x_77_ = lean_ptr_addr(v_key_70_);
v___x_78_ = ((size_t)3ULL);
v___x_79_ = lean_usize_shift_right(v___x_77_, v___x_78_);
v___x_80_ = lean_usize_to_uint64(v___x_79_);
v___x_81_ = 32ULL;
v___x_82_ = lean_uint64_shift_right(v___x_80_, v___x_81_);
v_fold_83_ = lean_uint64_xor(v___x_80_, v___x_82_);
v___x_84_ = 16ULL;
v___x_85_ = lean_uint64_shift_right(v_fold_83_, v___x_84_);
v___x_86_ = lean_uint64_xor(v_fold_83_, v___x_85_);
v___x_87_ = lean_uint64_to_usize(v___x_86_);
v___x_88_ = lean_usize_of_nat(v___x_76_);
v___x_89_ = ((size_t)1ULL);
v___x_90_ = lean_usize_sub(v___x_88_, v___x_89_);
v___x_91_ = lean_usize_land(v___x_87_, v___x_90_);
v___x_92_ = lean_array_uget_borrowed(v_x_68_, v___x_91_);
lean_inc(v___x_92_);
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 2, v___x_92_);
v___x_94_ = v___x_74_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v_key_70_);
lean_ctor_set(v_reuseFailAlloc_97_, 1, v_value_71_);
lean_ctor_set(v_reuseFailAlloc_97_, 2, v___x_92_);
v___x_94_ = v_reuseFailAlloc_97_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
lean_object* v___x_95_; 
v___x_95_ = lean_array_uset(v_x_68_, v___x_91_, v___x_94_);
v_x_68_ = v___x_95_;
v_x_69_ = v_tail_72_;
goto _start;
}
}
}
else
{
return v_x_68_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4___redArg(lean_object* v_i_99_, lean_object* v_source_100_, lean_object* v_target_101_){
_start:
{
lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_102_ = lean_array_get_size(v_source_100_);
v___x_103_ = lean_nat_dec_lt(v_i_99_, v___x_102_);
if (v___x_103_ == 0)
{
lean_dec_ref(v_source_100_);
lean_dec(v_i_99_);
return v_target_101_;
}
else
{
lean_object* v_xs_104_; lean_object* v_es_105_; lean_object* v___x_106_; lean_object* v_source_107_; lean_object* v_target_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v_xs_104_ = lean_ensure_exclusive_array(v_source_100_);
v_es_105_ = lean_array_fget_borrowed(v_xs_104_, v_i_99_);
v___x_106_ = lean_box(0);
v_source_107_ = lean_array_fset_exclusive_no_dec(v_xs_104_, v_i_99_, v___x_106_);
v_target_108_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5___redArg(v_target_101_, v_es_105_);
v___x_109_ = lean_unsigned_to_nat(1u);
v___x_110_ = lean_nat_add(v_i_99_, v___x_109_);
lean_dec(v_i_99_);
v_i_99_ = v___x_110_;
v_source_100_ = v_source_107_;
v_target_101_ = v_target_108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3___redArg(lean_object* v_data_112_){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v_nbuckets_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_113_ = lean_array_get_size(v_data_112_);
v___x_114_ = lean_unsigned_to_nat(2u);
v_nbuckets_115_ = lean_nat_mul(v___x_113_, v___x_114_);
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = lean_box(0);
v___x_118_ = lean_mk_array(v_nbuckets_115_, v___x_117_);
v___x_119_ = lean_array_propagate_mark(v_data_112_, v___x_118_);
v___x_120_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4___redArg(v___x_116_, v_data_112_, v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4___redArg(lean_object* v_a_121_, lean_object* v_b_122_, lean_object* v_x_123_){
_start:
{
if (!lean_is_scalar(v_x_123_))
{
lean_object* v_key_124_; lean_object* v_value_125_; lean_object* v_tail_126_; lean_object* v___x_128_; uint8_t v_isShared_129_; uint8_t v_isSharedCheck_140_; 
v_key_124_ = lean_ctor_get(v_x_123_, 0);
v_value_125_ = lean_ctor_get(v_x_123_, 1);
v_tail_126_ = lean_ctor_get(v_x_123_, 2);
v_isSharedCheck_140_ = !lean_is_exclusive(v_x_123_);
if (v_isSharedCheck_140_ == 0)
{
v___x_128_ = v_x_123_;
v_isShared_129_ = v_isSharedCheck_140_;
goto v_resetjp_127_;
}
else
{
lean_inc(v_tail_126_);
lean_inc(v_value_125_);
lean_inc(v_key_124_);
lean_dec(v_x_123_);
v___x_128_ = lean_box(0);
v_isShared_129_ = v_isSharedCheck_140_;
goto v_resetjp_127_;
}
v_resetjp_127_:
{
size_t v___x_130_; size_t v___x_131_; uint8_t v___x_132_; 
v___x_130_ = lean_ptr_addr(v_key_124_);
v___x_131_ = lean_ptr_addr(v_a_121_);
v___x_132_ = lean_usize_dec_eq(v___x_130_, v___x_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; lean_object* v___x_135_; 
v___x_133_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4___redArg(v_a_121_, v_b_122_, v_tail_126_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 2, v___x_133_);
v___x_135_ = v___x_128_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_key_124_);
lean_ctor_set(v_reuseFailAlloc_136_, 1, v_value_125_);
lean_ctor_set(v_reuseFailAlloc_136_, 2, v___x_133_);
v___x_135_ = v_reuseFailAlloc_136_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
return v___x_135_;
}
}
else
{
lean_object* v___x_138_; 
lean_dec(v_value_125_);
lean_dec(v_key_124_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 1, v_b_122_);
lean_ctor_set(v___x_128_, 0, v_a_121_);
v___x_138_ = v___x_128_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_a_121_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_b_122_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_tail_126_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
return v___x_138_;
}
}
}
}
else
{
lean_dec(v_b_122_);
lean_dec_ref(v_a_121_);
return v_x_123_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg(lean_object* v_a_141_, lean_object* v_x_142_){
_start:
{
if (!lean_is_scalar(v_x_142_))
{
lean_object* v_key_144_; lean_object* v_tail_145_; size_t v___x_146_; size_t v___x_147_; uint8_t v___x_148_; 
v_key_144_ = lean_ctor_get(v_x_142_, 0);
v_tail_145_ = lean_ctor_get(v_x_142_, 2);
v___x_146_ = lean_ptr_addr(v_key_144_);
v___x_147_ = lean_ptr_addr(v_a_141_);
v___x_148_ = lean_usize_dec_eq(v___x_146_, v___x_147_);
if (v___x_148_ == 0)
{
v_x_142_ = v_tail_145_;
goto _start;
}
else
{
return v___x_148_;
}
}
else
{
uint8_t v___x_143_; 
v___x_143_ = 0;
return v___x_143_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg___boxed(lean_object* v_a_150_, lean_object* v_x_151_){
_start:
{
uint8_t v_res_152_; lean_object* v_r_153_; 
v_res_152_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg(v_a_150_, v_x_151_);
lean_dec(v_x_151_);
lean_dec_ref(v_a_150_);
v_r_153_ = lean_box(v_res_152_);
return v_r_153_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(lean_object* v_m_154_, lean_object* v_a_155_, lean_object* v_b_156_){
_start:
{
lean_object* v_size_157_; lean_object* v_buckets_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_204_; 
v_size_157_ = lean_ctor_get(v_m_154_, 0);
v_buckets_158_ = lean_ctor_get(v_m_154_, 1);
v_isSharedCheck_204_ = !lean_is_exclusive(v_m_154_);
if (v_isSharedCheck_204_ == 0)
{
v___x_160_ = v_m_154_;
v_isShared_161_ = v_isSharedCheck_204_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_buckets_158_);
lean_inc(v_size_157_);
lean_dec(v_m_154_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_204_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
lean_object* v___x_162_; size_t v___x_163_; size_t v___x_164_; size_t v___x_165_; uint64_t v___x_166_; uint64_t v___x_167_; uint64_t v___x_168_; uint64_t v_fold_169_; uint64_t v___x_170_; uint64_t v___x_171_; uint64_t v___x_172_; size_t v___x_173_; size_t v___x_174_; size_t v___x_175_; size_t v___x_176_; size_t v___x_177_; lean_object* v_bkt_178_; uint8_t v___x_179_; 
v___x_162_ = lean_array_get_size(v_buckets_158_);
v___x_163_ = lean_ptr_addr(v_a_155_);
v___x_164_ = ((size_t)3ULL);
v___x_165_ = lean_usize_shift_right(v___x_163_, v___x_164_);
v___x_166_ = lean_usize_to_uint64(v___x_165_);
v___x_167_ = 32ULL;
v___x_168_ = lean_uint64_shift_right(v___x_166_, v___x_167_);
v_fold_169_ = lean_uint64_xor(v___x_166_, v___x_168_);
v___x_170_ = 16ULL;
v___x_171_ = lean_uint64_shift_right(v_fold_169_, v___x_170_);
v___x_172_ = lean_uint64_xor(v_fold_169_, v___x_171_);
v___x_173_ = lean_uint64_to_usize(v___x_172_);
v___x_174_ = lean_usize_of_nat(v___x_162_);
v___x_175_ = ((size_t)1ULL);
v___x_176_ = lean_usize_sub(v___x_174_, v___x_175_);
v___x_177_ = lean_usize_land(v___x_173_, v___x_176_);
v_bkt_178_ = lean_array_uget_borrowed(v_buckets_158_, v___x_177_);
v___x_179_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg(v_a_155_, v_bkt_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; lean_object* v_size_x27_181_; lean_object* v___x_182_; lean_object* v_buckets_x27_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_180_ = lean_unsigned_to_nat(1u);
v_size_x27_181_ = lean_nat_add(v_size_157_, v___x_180_);
lean_dec(v_size_157_);
lean_inc(v_bkt_178_);
v___x_182_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_182_, 0, v_a_155_);
lean_ctor_set(v___x_182_, 1, v_b_156_);
lean_ctor_set(v___x_182_, 2, v_bkt_178_);
v_buckets_x27_183_ = lean_array_uset(v_buckets_158_, v___x_177_, v___x_182_);
v___x_184_ = lean_unsigned_to_nat(4u);
v___x_185_ = lean_nat_mul(v_size_x27_181_, v___x_184_);
v___x_186_ = lean_unsigned_to_nat(3u);
v___x_187_ = lean_nat_div(v___x_185_, v___x_186_);
lean_dec(v___x_185_);
v___x_188_ = lean_array_get_size(v_buckets_x27_183_);
v___x_189_ = lean_nat_dec_le(v___x_187_, v___x_188_);
lean_dec(v___x_187_);
if (v___x_189_ == 0)
{
lean_object* v_val_190_; lean_object* v___x_192_; 
v_val_190_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3___redArg(v_buckets_x27_183_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v_val_190_);
lean_ctor_set(v___x_160_, 0, v_size_x27_181_);
v___x_192_ = v___x_160_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_size_x27_181_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_val_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
else
{
lean_object* v___x_195_; 
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v_buckets_x27_183_);
lean_ctor_set(v___x_160_, 0, v_size_x27_181_);
v___x_195_ = v___x_160_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_size_x27_181_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_buckets_x27_183_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
else
{
lean_object* v___x_197_; lean_object* v_buckets_x27_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_202_; 
lean_inc(v_bkt_178_);
v___x_197_ = lean_box(0);
v_buckets_x27_198_ = lean_array_uset(v_buckets_158_, v___x_177_, v___x_197_);
v___x_199_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4___redArg(v_a_155_, v_b_156_, v_bkt_178_);
v___x_200_ = lean_array_uset(v_buckets_x27_198_, v___x_177_, v___x_199_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v___x_200_);
v___x_202_ = v___x_160_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v_size_157_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v___x_200_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg(lean_object* v_a_205_, lean_object* v_x_206_){
_start:
{
if (!lean_is_scalar(v_x_206_))
{
lean_object* v_key_208_; lean_object* v_value_209_; lean_object* v_tail_210_; size_t v___x_211_; size_t v___x_212_; uint8_t v___x_213_; 
v_key_208_ = lean_ctor_get(v_x_206_, 0);
v_value_209_ = lean_ctor_get(v_x_206_, 1);
v_tail_210_ = lean_ctor_get(v_x_206_, 2);
v___x_211_ = lean_ptr_addr(v_key_208_);
v___x_212_ = lean_ptr_addr(v_a_205_);
v___x_213_ = lean_usize_dec_eq(v___x_211_, v___x_212_);
if (v___x_213_ == 0)
{
v_x_206_ = v_tail_210_;
goto _start;
}
else
{
lean_object* v___x_215_; 
lean_inc(v_value_209_);
v___x_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_215_, 0, v_value_209_);
return v___x_215_;
}
}
else
{
lean_object* v___x_207_; 
v___x_207_ = lean_box(0);
return v___x_207_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg___boxed(lean_object* v_a_216_, lean_object* v_x_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg(v_a_216_, v_x_217_);
lean_dec(v_x_217_);
lean_dec_ref(v_a_216_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(lean_object* v_m_219_, lean_object* v_a_220_){
_start:
{
lean_object* v_buckets_221_; lean_object* v___x_222_; size_t v___x_223_; size_t v___x_224_; size_t v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; uint64_t v_fold_229_; uint64_t v___x_230_; uint64_t v___x_231_; uint64_t v___x_232_; size_t v___x_233_; size_t v___x_234_; size_t v___x_235_; size_t v___x_236_; size_t v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v_buckets_221_ = lean_ctor_get(v_m_219_, 1);
v___x_222_ = lean_array_get_size(v_buckets_221_);
v___x_223_ = lean_ptr_addr(v_a_220_);
v___x_224_ = ((size_t)3ULL);
v___x_225_ = lean_usize_shift_right(v___x_223_, v___x_224_);
v___x_226_ = lean_usize_to_uint64(v___x_225_);
v___x_227_ = 32ULL;
v___x_228_ = lean_uint64_shift_right(v___x_226_, v___x_227_);
v_fold_229_ = lean_uint64_xor(v___x_226_, v___x_228_);
v___x_230_ = 16ULL;
v___x_231_ = lean_uint64_shift_right(v_fold_229_, v___x_230_);
v___x_232_ = lean_uint64_xor(v_fold_229_, v___x_231_);
v___x_233_ = lean_uint64_to_usize(v___x_232_);
v___x_234_ = lean_usize_of_nat(v___x_222_);
v___x_235_ = ((size_t)1ULL);
v___x_236_ = lean_usize_sub(v___x_234_, v___x_235_);
v___x_237_ = lean_usize_land(v___x_233_, v___x_236_);
v___x_238_ = lean_array_uget_borrowed(v_buckets_221_, v___x_237_);
v___x_239_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg(v_a_220_, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg___boxed(lean_object* v_m_240_, lean_object* v_a_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(v_m_240_, v_a_241_);
lean_dec_ref(v_a_241_);
lean_dec_ref(v_m_240_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0___boxed(lean_object* v_fn_243_, lean_object* v_arg_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0(v_fn_243_, v_arg_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_);
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
lean_dec(v___y_245_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___boxed(lean_object* v_e_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_){
_start:
{
lean_object* v_res_263_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_e_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
v_res_263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_263_, 0, _res.v0);
}
lean_dec(v_a_261_);
lean_dec_ref(v_a_260_);
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
return v_res_263_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(lean_object* v_e_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_e_274_; lean_object* v_k_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___y_282_; 
switch(lean_ptr_tag(v_e_264_))
{
case 8:
{
uint8_t v___x_306_; uint8_t v_tag_307_; lean_object* v___x_308_; 
lean_dec_ref_known(v_e_264_, 4);
v___x_306_ = 1;
v_tag_307_ = 0;
v___x_308_ = lean_box(v___x_306_);
struct lean_results_1 _res = {v___x_308_, v_tag_307_};
return _res;
}
case 5:
{
lean_object* v_fn_309_; lean_object* v_arg_310_; lean_object* v___f_311_; 
v_fn_309_ = lean_ctor_get(v_e_264_, 0);
v_arg_310_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_arg_310_);
lean_inc_ref(v_fn_309_);
v___f_311_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0___boxed), 10, 2);
lean_closure_set(v___f_311_, 0, v_fn_309_);
lean_closure_set(v___f_311_, 1, v_arg_310_);
v_e_274_ = v_e_264_;
v_k_275_ = v___f_311_;
v___y_276_ = v_a_265_;
v___y_277_ = v_a_266_;
v___y_278_ = v_a_267_;
v___y_279_ = v_a_268_;
v___y_280_ = v_a_269_;
v___y_281_ = v_a_270_;
v___y_282_ = v_a_271_;
goto v___jp_273_;
}
case 10:
{
lean_object* v_expr_312_; lean_object* v___x_313_; 
v_expr_312_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_expr_312_);
v___x_313_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___boxed), 9, 1);
lean_closure_set(v___x_313_, 0, v_expr_312_);
v_e_274_ = v_e_264_;
v_k_275_ = v___x_313_;
v___y_276_ = v_a_265_;
v___y_277_ = v_a_266_;
v___y_278_ = v_a_267_;
v___y_279_ = v_a_268_;
v___y_280_ = v_a_269_;
v___y_281_ = v_a_270_;
v___y_282_ = v_a_271_;
goto v___jp_273_;
}
case 11:
{
lean_object* v_struct_314_; lean_object* v___x_315_; 
v_struct_314_ = lean_ctor_get(v_e_264_, 2);
lean_inc_ref(v_struct_314_);
v___x_315_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___boxed), 9, 1);
lean_closure_set(v___x_315_, 0, v_struct_314_);
v_e_274_ = v_e_264_;
v_k_275_ = v___x_315_;
v___y_276_ = v_a_265_;
v___y_277_ = v_a_266_;
v___y_278_ = v_a_267_;
v___y_279_ = v_a_268_;
v___y_280_ = v_a_269_;
v___y_281_ = v_a_270_;
v___y_282_ = v_a_271_;
goto v___jp_273_;
}
default: 
{
uint8_t v___x_316_; uint8_t v_tag_317_; lean_object* v___x_318_; 
lean_dec_ref(v_e_264_);
v___x_316_ = 0;
v_tag_317_ = 0;
v___x_318_ = lean_box(v___x_316_);
struct lean_results_1 _res = {v___x_318_, v_tag_317_};
return _res;
}
}
v___jp_273_:
{
lean_object* v___x_283_; lean_object* v_hasLetCache_284_; lean_object* v___x_285_; 
v___x_283_ = lean_st_ref_get(v___y_276_);
v_hasLetCache_284_ = lean_ctor_get(v___x_283_, 2);
lean_inc_ref(v_hasLetCache_284_);
lean_dec(v___x_283_);
v___x_285_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(v_hasLetCache_284_, v_e_274_);
lean_dec_ref(v_hasLetCache_284_);
if (lean_obj_tag(v___x_285_) == 1)
{
lean_object* v_val_286_; uint8_t v_tag_287_; 
lean_dec_ref(v_k_275_);
lean_dec_ref(v_e_274_);
v_val_286_ = lean_ctor_get(v___x_285_, 0);
lean_inc(v_val_286_);
lean_dec_ref_known(v___x_285_, 1);
v_tag_287_ = 0;
struct lean_results_1 _res = {v_val_286_, v_tag_287_};
return _res;
}
else
{
lean_object* v___x_288_; 
lean_dec(v___x_285_);
lean_inc(v___y_282_);
lean_inc_ref(v___y_281_);
lean_inc(v___y_280_);
lean_inc_ref(v___y_279_);
lean_inc(v___y_278_);
lean_inc_ref(v___y_277_);
lean_inc(v___y_276_);
v___x_288_ = lean_apply_8(v_k_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_, lean_box(0));
if (lean_ptr_tag(v___x_288_) == 0)
{
lean_object* v_a_289_; lean_object* v___x_290_; lean_object* v_cache_291_; lean_object* v_cacheClosed_292_; lean_object* v_hasLetCache_293_; lean_object* v_decls_294_; lean_object* v_valueMap_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_305_; 
v_a_289_ = lean_ctor_get(v___x_288_, 0);
lean_inc(v_a_289_);
lean_dec_ref_known(v___x_288_, 1);
v___x_290_ = lean_st_ref_take(v___y_276_);
v_cache_291_ = lean_ctor_get(v___x_290_, 0);
v_cacheClosed_292_ = lean_ctor_get(v___x_290_, 1);
v_hasLetCache_293_ = lean_ctor_get(v___x_290_, 2);
v_decls_294_ = lean_ctor_get(v___x_290_, 3);
v_valueMap_295_ = lean_ctor_get(v___x_290_, 4);
v_isSharedCheck_305_ = !lean_is_exclusive(v___x_290_);
if (v_isSharedCheck_305_ == 0)
{
v___x_297_ = v___x_290_;
v_isShared_298_ = v_isSharedCheck_305_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_valueMap_295_);
lean_inc(v_decls_294_);
lean_inc(v_hasLetCache_293_);
lean_inc(v_cacheClosed_292_);
lean_inc(v_cache_291_);
lean_dec(v___x_290_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_305_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v___x_301_; 
lean_inc(v_a_289_);
v___x_299_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(v_hasLetCache_293_, v_e_274_, v_a_289_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 2, v___x_299_);
v___x_301_ = v___x_297_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_cache_291_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_cacheClosed_292_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_304_, 3, v_decls_294_);
lean_ctor_set(v_reuseFailAlloc_304_, 4, v_valueMap_295_);
v___x_301_ = v_reuseFailAlloc_304_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_302_; uint8_t v_tag_303_; 
v___x_302_ = lean_st_ref_put(v___y_276_, v___x_301_);
v_tag_303_ = 0;
struct lean_results_1 _res = {v_a_289_, v_tag_303_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_274_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_288_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_288_);
lean_dec_ref(v___x_288_);
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0(lean_object* v_fn_319_, lean_object* v_arg_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
lean_object* v___y_329_; uint8_t v___y_330_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_fn_319_, v___y_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
if (v___y_330_ == 0)
{
uint8_t v___x_331_; 
v___x_331_ = lean_unbox(v___y_329_);
if (v___x_331_ == 0)
{
lean_dec(v___y_329_);
return l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_arg_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
}
else
{
lean_dec_ref(v_arg_320_);
struct lean_results_1 _res = {v___y_329_, v___y_330_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_320_);
struct lean_results_1 _res = {v___y_329_, v___y_330_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0(lean_object* v_00_u03b2_334_, lean_object* v_m_335_, lean_object* v_a_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(v_m_335_, v_a_336_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___boxed(lean_object* v_00_u03b2_338_, lean_object* v_m_339_, lean_object* v_a_340_){
_start:
{
lean_object* v_res_341_; 
v_res_341_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0(v_00_u03b2_338_, v_m_339_, v_a_340_);
lean_dec_ref(v_a_340_);
lean_dec_ref(v_m_339_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1(lean_object* v_00_u03b2_342_, lean_object* v_m_343_, lean_object* v_a_344_, lean_object* v_b_345_){
_start:
{
lean_object* v___x_346_; 
v___x_346_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(v_m_343_, v_a_344_, v_b_345_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0(lean_object* v_00_u03b2_347_, lean_object* v_a_348_, lean_object* v_x_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg(v_a_348_, v_x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___boxed(lean_object* v_00_u03b2_351_, lean_object* v_a_352_, lean_object* v_x_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0(v_00_u03b2_351_, v_a_352_, v_x_353_);
lean_dec(v_x_353_);
lean_dec_ref(v_a_352_);
return v_res_354_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2(lean_object* v_00_u03b2_355_, lean_object* v_a_356_, lean_object* v_x_357_){
_start:
{
uint8_t v___x_358_; 
v___x_358_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg(v_a_356_, v_x_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___boxed(lean_object* v_00_u03b2_359_, lean_object* v_a_360_, lean_object* v_x_361_){
_start:
{
uint8_t v_res_362_; lean_object* v_r_363_; 
v_res_362_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2(v_00_u03b2_359_, v_a_360_, v_x_361_);
lean_dec(v_x_361_);
lean_dec_ref(v_a_360_);
v_r_363_ = lean_box(v_res_362_);
return v_r_363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3(lean_object* v_00_u03b2_364_, lean_object* v_data_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3___redArg(v_data_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4(lean_object* v_00_u03b2_367_, lean_object* v_a_368_, lean_object* v_b_369_, lean_object* v_x_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4___redArg(v_a_368_, v_b_369_, v_x_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_372_, lean_object* v_i_373_, lean_object* v_source_374_, lean_object* v_target_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4___redArg(v_i_373_, v_source_374_, v_target_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5___redArg(v_x_378_, v_x_379_);
return v___x_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(lean_object* v_fvarId_381_, lean_object* v___y_382_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l_Lean_Expr_fvar___override(v_fvarId_381_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_384_, v___y_382_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg___boxed(lean_object* v_fvarId_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(v_fvarId_387_, v___y_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v___y_388_);
return v_res_390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2(lean_object* v_fvarId_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(v_fvarId_391_, v___y_394_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___boxed(lean_object* v_fvarId_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
lean_object* v_res_411_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2(v_fvarId_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v_res_411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_411_, 0, _res.v0);
}
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
return v_res_411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(lean_object* v___y_412_){
_start:
{
lean_object* v___x_414_; lean_object* v_ngen_415_; lean_object* v_namePrefix_416_; lean_object* v_idx_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_447_; 
v___x_414_ = lean_st_ref_get(v___y_412_);
v_ngen_415_ = lean_ctor_get(v___x_414_, 2);
lean_inc_ref(v_ngen_415_);
lean_dec(v___x_414_);
v_namePrefix_416_ = lean_ctor_get(v_ngen_415_, 0);
v_idx_417_ = lean_ctor_get(v_ngen_415_, 1);
v_isSharedCheck_447_ = !lean_is_exclusive(v_ngen_415_);
if (v_isSharedCheck_447_ == 0)
{
v___x_419_ = v_ngen_415_;
v_isShared_420_ = v_isSharedCheck_447_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_idx_417_);
lean_inc(v_namePrefix_416_);
lean_dec(v_ngen_415_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_447_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v_r_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_425_; 
lean_inc(v_idx_417_);
lean_inc(v_namePrefix_416_);
v_r_421_ = l_Lean_Name_num___override(v_namePrefix_416_, v_idx_417_);
v___x_422_ = lean_unsigned_to_nat(1u);
v___x_423_ = lean_nat_add(v_idx_417_, v___x_422_);
lean_dec(v_idx_417_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v___x_423_);
v___x_425_ = v___x_419_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v_namePrefix_416_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v___x_423_);
v___x_425_ = v_reuseFailAlloc_446_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
lean_object* v___x_426_; lean_object* v_env_427_; lean_object* v_nextMacroScope_428_; lean_object* v_auxDeclNGen_429_; lean_object* v_traceState_430_; lean_object* v_cache_431_; lean_object* v_recordedDeps_432_; lean_object* v_messages_433_; lean_object* v_infoState_434_; lean_object* v_snapshotTasks_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_444_; 
v___x_426_ = lean_st_ref_take(v___y_412_);
v_env_427_ = lean_ctor_get(v___x_426_, 0);
v_nextMacroScope_428_ = lean_ctor_get(v___x_426_, 1);
v_auxDeclNGen_429_ = lean_ctor_get(v___x_426_, 3);
v_traceState_430_ = lean_ctor_get(v___x_426_, 4);
v_cache_431_ = lean_ctor_get(v___x_426_, 5);
v_recordedDeps_432_ = lean_ctor_get(v___x_426_, 6);
v_messages_433_ = lean_ctor_get(v___x_426_, 7);
v_infoState_434_ = lean_ctor_get(v___x_426_, 8);
v_snapshotTasks_435_ = lean_ctor_get(v___x_426_, 9);
v_isSharedCheck_444_ = !lean_is_exclusive(v___x_426_);
if (v_isSharedCheck_444_ == 0)
{
lean_object* v_unused_445_; 
v_unused_445_ = lean_ctor_get(v___x_426_, 2);
lean_dec(v_unused_445_);
v___x_437_ = v___x_426_;
v_isShared_438_ = v_isSharedCheck_444_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_snapshotTasks_435_);
lean_inc(v_infoState_434_);
lean_inc(v_messages_433_);
lean_inc(v_recordedDeps_432_);
lean_inc(v_cache_431_);
lean_inc(v_traceState_430_);
lean_inc(v_auxDeclNGen_429_);
lean_inc(v_nextMacroScope_428_);
lean_inc(v_env_427_);
lean_dec(v___x_426_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_444_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_440_; 
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 2, v___x_425_);
v___x_440_ = v___x_437_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_env_427_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_nextMacroScope_428_);
lean_ctor_set(v_reuseFailAlloc_443_, 2, v___x_425_);
lean_ctor_set(v_reuseFailAlloc_443_, 3, v_auxDeclNGen_429_);
lean_ctor_set(v_reuseFailAlloc_443_, 4, v_traceState_430_);
lean_ctor_set(v_reuseFailAlloc_443_, 5, v_cache_431_);
lean_ctor_set(v_reuseFailAlloc_443_, 6, v_recordedDeps_432_);
lean_ctor_set(v_reuseFailAlloc_443_, 7, v_messages_433_);
lean_ctor_set(v_reuseFailAlloc_443_, 8, v_infoState_434_);
lean_ctor_set(v_reuseFailAlloc_443_, 9, v_snapshotTasks_435_);
v___x_440_ = v_reuseFailAlloc_443_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
lean_object* v___x_441_; uint8_t v_tag_442_; 
v___x_441_ = lean_st_ref_put(v___y_412_, v___x_440_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v_r_421_, v_tag_442_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg___boxed(lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(v___y_448_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
lean_dec(v___y_448_);
return v_res_450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v___y_459_; uint8_t v___y_460_; uint8_t v_tag_461_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(v___y_457_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
v_tag_461_ = 0;
struct lean_results_1 _res = {v___y_459_, v_tag_461_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1___boxed(lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_){
_start:
{
lean_object* v_res_470_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(lean_object* v_a_471_, lean_object* v_x_472_){
_start:
{
if (!lean_is_scalar(v_x_472_))
{
lean_object* v_key_474_; lean_object* v_value_475_; lean_object* v_tail_476_; lean_object* v_fst_477_; lean_object* v_snd_478_; lean_object* v_fst_479_; lean_object* v_snd_480_; size_t v___x_481_; size_t v___x_482_; uint8_t v___x_483_; 
v_key_474_ = lean_ctor_get(v_x_472_, 0);
v_value_475_ = lean_ctor_get(v_x_472_, 1);
v_tail_476_ = lean_ctor_get(v_x_472_, 2);
v_fst_477_ = lean_ctor_get(v_key_474_, 0);
v_snd_478_ = lean_ctor_get(v_key_474_, 1);
v_fst_479_ = lean_ctor_get(v_a_471_, 0);
v_snd_480_ = lean_ctor_get(v_a_471_, 1);
v___x_481_ = lean_ptr_addr(v_fst_477_);
v___x_482_ = lean_ptr_addr(v_fst_479_);
v___x_483_ = lean_usize_dec_eq(v___x_481_, v___x_482_);
if (v___x_483_ == 0)
{
v_x_472_ = v_tail_476_;
goto _start;
}
else
{
size_t v___x_485_; size_t v___x_486_; uint8_t v___x_487_; 
v___x_485_ = lean_ptr_addr(v_snd_478_);
v___x_486_ = lean_ptr_addr(v_snd_480_);
v___x_487_ = lean_usize_dec_eq(v___x_485_, v___x_486_);
if (v___x_487_ == 0)
{
v_x_472_ = v_tail_476_;
goto _start;
}
else
{
lean_object* v___x_489_; 
lean_inc(v_value_475_);
v___x_489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_489_, 0, v_value_475_);
return v___x_489_;
}
}
}
else
{
lean_object* v___x_473_; 
v___x_473_ = lean_box(0);
return v___x_473_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg___boxed(lean_object* v_a_490_, lean_object* v_x_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(v_a_490_, v_x_491_);
lean_dec(v_x_491_);
lean_dec_ref(v_a_490_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(lean_object* v_m_493_, lean_object* v_a_494_){
_start:
{
lean_object* v_buckets_495_; lean_object* v_fst_496_; lean_object* v_snd_497_; lean_object* v___x_498_; size_t v___x_499_; size_t v___x_500_; size_t v___x_501_; uint64_t v___x_502_; size_t v___x_503_; size_t v___x_504_; uint64_t v___x_505_; uint64_t v___x_506_; uint64_t v___x_507_; uint64_t v___x_508_; uint64_t v_fold_509_; uint64_t v___x_510_; uint64_t v___x_511_; uint64_t v___x_512_; size_t v___x_513_; size_t v___x_514_; size_t v___x_515_; size_t v___x_516_; size_t v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v_buckets_495_ = lean_ctor_get(v_m_493_, 1);
v_fst_496_ = lean_ctor_get(v_a_494_, 0);
v_snd_497_ = lean_ctor_get(v_a_494_, 1);
v___x_498_ = lean_array_get_size(v_buckets_495_);
v___x_499_ = lean_ptr_addr(v_fst_496_);
v___x_500_ = ((size_t)3ULL);
v___x_501_ = lean_usize_shift_right(v___x_499_, v___x_500_);
v___x_502_ = lean_usize_to_uint64(v___x_501_);
v___x_503_ = lean_ptr_addr(v_snd_497_);
v___x_504_ = lean_usize_shift_right(v___x_503_, v___x_500_);
v___x_505_ = lean_usize_to_uint64(v___x_504_);
v___x_506_ = lean_uint64_mix_hash(v___x_502_, v___x_505_);
v___x_507_ = 32ULL;
v___x_508_ = lean_uint64_shift_right(v___x_506_, v___x_507_);
v_fold_509_ = lean_uint64_xor(v___x_506_, v___x_508_);
v___x_510_ = 16ULL;
v___x_511_ = lean_uint64_shift_right(v_fold_509_, v___x_510_);
v___x_512_ = lean_uint64_xor(v_fold_509_, v___x_511_);
v___x_513_ = lean_uint64_to_usize(v___x_512_);
v___x_514_ = lean_usize_of_nat(v___x_498_);
v___x_515_ = ((size_t)1ULL);
v___x_516_ = lean_usize_sub(v___x_514_, v___x_515_);
v___x_517_ = lean_usize_land(v___x_513_, v___x_516_);
v___x_518_ = lean_array_uget_borrowed(v_buckets_495_, v___x_517_);
v___x_519_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(v_a_494_, v___x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg___boxed(lean_object* v_m_520_, lean_object* v_a_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(v_m_520_, v_a_521_);
lean_dec_ref(v_a_521_);
lean_dec_ref(v_m_520_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(lean_object* v_a_523_, lean_object* v_b_524_, lean_object* v_x_525_){
_start:
{
if (!lean_is_scalar(v_x_525_))
{
lean_object* v_key_526_; lean_object* v_value_527_; lean_object* v_tail_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_548_; 
v_key_526_ = lean_ctor_get(v_x_525_, 0);
v_value_527_ = lean_ctor_get(v_x_525_, 1);
v_tail_528_ = lean_ctor_get(v_x_525_, 2);
v_isSharedCheck_548_ = !lean_is_exclusive(v_x_525_);
if (v_isSharedCheck_548_ == 0)
{
v___x_530_ = v_x_525_;
v_isShared_531_ = v_isSharedCheck_548_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_tail_528_);
lean_inc(v_value_527_);
lean_inc(v_key_526_);
lean_dec(v_x_525_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_548_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v_fst_537_; lean_object* v_snd_538_; lean_object* v_fst_539_; lean_object* v_snd_540_; size_t v___x_541_; size_t v___x_542_; uint8_t v___x_543_; 
v_fst_537_ = lean_ctor_get(v_key_526_, 0);
v_snd_538_ = lean_ctor_get(v_key_526_, 1);
v_fst_539_ = lean_ctor_get(v_a_523_, 0);
v_snd_540_ = lean_ctor_get(v_a_523_, 1);
v___x_541_ = lean_ptr_addr(v_fst_537_);
v___x_542_ = lean_ptr_addr(v_fst_539_);
v___x_543_ = lean_usize_dec_eq(v___x_541_, v___x_542_);
if (v___x_543_ == 0)
{
goto v___jp_532_;
}
else
{
size_t v___x_544_; size_t v___x_545_; uint8_t v___x_546_; 
v___x_544_ = lean_ptr_addr(v_snd_538_);
v___x_545_ = lean_ptr_addr(v_snd_540_);
v___x_546_ = lean_usize_dec_eq(v___x_544_, v___x_545_);
if (v___x_546_ == 0)
{
goto v___jp_532_;
}
else
{
lean_object* v___x_547_; 
lean_del_object(v___x_530_);
lean_dec(v_value_527_);
lean_dec(v_key_526_);
v___x_547_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_547_, 0, v_a_523_);
lean_ctor_set(v___x_547_, 1, v_b_524_);
lean_ctor_set(v___x_547_, 2, v_tail_528_);
return v___x_547_;
}
}
v___jp_532_:
{
lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_533_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(v_a_523_, v_b_524_, v_tail_528_);
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 2, v___x_533_);
v___x_535_ = v___x_530_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_key_526_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_value_527_);
lean_ctor_set(v_reuseFailAlloc_536_, 2, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
else
{
lean_dec(v_b_524_);
lean_dec_ref(v_a_523_);
return v_x_525_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(lean_object* v_a_549_, lean_object* v_x_550_){
_start:
{
if (!lean_is_scalar(v_x_550_))
{
lean_object* v_key_552_; lean_object* v_tail_553_; lean_object* v_fst_554_; lean_object* v_snd_555_; lean_object* v_fst_556_; lean_object* v_snd_557_; size_t v___x_558_; size_t v___x_559_; uint8_t v___x_560_; 
v_key_552_ = lean_ctor_get(v_x_550_, 0);
v_tail_553_ = lean_ctor_get(v_x_550_, 2);
v_fst_554_ = lean_ctor_get(v_key_552_, 0);
v_snd_555_ = lean_ctor_get(v_key_552_, 1);
v_fst_556_ = lean_ctor_get(v_a_549_, 0);
v_snd_557_ = lean_ctor_get(v_a_549_, 1);
v___x_558_ = lean_ptr_addr(v_fst_554_);
v___x_559_ = lean_ptr_addr(v_fst_556_);
v___x_560_ = lean_usize_dec_eq(v___x_558_, v___x_559_);
if (v___x_560_ == 0)
{
v_x_550_ = v_tail_553_;
goto _start;
}
else
{
size_t v___x_562_; size_t v___x_563_; uint8_t v___x_564_; 
v___x_562_ = lean_ptr_addr(v_snd_555_);
v___x_563_ = lean_ptr_addr(v_snd_557_);
v___x_564_ = lean_usize_dec_eq(v___x_562_, v___x_563_);
if (v___x_564_ == 0)
{
v_x_550_ = v_tail_553_;
goto _start;
}
else
{
return v___x_564_;
}
}
}
else
{
uint8_t v___x_551_; 
v___x_551_ = 0;
return v___x_551_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg___boxed(lean_object* v_a_566_, lean_object* v_x_567_){
_start:
{
uint8_t v_res_568_; lean_object* v_r_569_; 
v_res_568_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(v_a_566_, v_x_567_);
lean_dec(v_x_567_);
lean_dec_ref(v_a_566_);
v_r_569_ = lean_box(v_res_568_);
return v_r_569_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8___redArg(lean_object* v_x_570_, lean_object* v_x_571_){
_start:
{
if (!lean_is_scalar(v_x_571_))
{
lean_object* v_key_572_; lean_object* v_value_573_; lean_object* v_tail_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_606_; 
v_key_572_ = lean_ctor_get(v_x_571_, 0);
v_value_573_ = lean_ctor_get(v_x_571_, 1);
v_tail_574_ = lean_ctor_get(v_x_571_, 2);
v_isSharedCheck_606_ = !lean_is_exclusive(v_x_571_);
if (v_isSharedCheck_606_ == 0)
{
v___x_576_ = v_x_571_;
v_isShared_577_ = v_isSharedCheck_606_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_tail_574_);
lean_inc(v_value_573_);
lean_inc(v_key_572_);
lean_dec(v_x_571_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_606_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v_fst_578_; lean_object* v_snd_579_; lean_object* v___x_580_; size_t v___x_581_; size_t v___x_582_; size_t v___x_583_; uint64_t v___x_584_; size_t v___x_585_; size_t v___x_586_; uint64_t v___x_587_; uint64_t v___x_588_; uint64_t v___x_589_; uint64_t v___x_590_; uint64_t v_fold_591_; uint64_t v___x_592_; uint64_t v___x_593_; uint64_t v___x_594_; size_t v___x_595_; size_t v___x_596_; size_t v___x_597_; size_t v___x_598_; size_t v___x_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v_fst_578_ = lean_ctor_get(v_key_572_, 0);
v_snd_579_ = lean_ctor_get(v_key_572_, 1);
v___x_580_ = lean_array_get_size(v_x_570_);
v___x_581_ = lean_ptr_addr(v_fst_578_);
v___x_582_ = ((size_t)3ULL);
v___x_583_ = lean_usize_shift_right(v___x_581_, v___x_582_);
v___x_584_ = lean_usize_to_uint64(v___x_583_);
v___x_585_ = lean_ptr_addr(v_snd_579_);
v___x_586_ = lean_usize_shift_right(v___x_585_, v___x_582_);
v___x_587_ = lean_usize_to_uint64(v___x_586_);
v___x_588_ = lean_uint64_mix_hash(v___x_584_, v___x_587_);
v___x_589_ = 32ULL;
v___x_590_ = lean_uint64_shift_right(v___x_588_, v___x_589_);
v_fold_591_ = lean_uint64_xor(v___x_588_, v___x_590_);
v___x_592_ = 16ULL;
v___x_593_ = lean_uint64_shift_right(v_fold_591_, v___x_592_);
v___x_594_ = lean_uint64_xor(v_fold_591_, v___x_593_);
v___x_595_ = lean_uint64_to_usize(v___x_594_);
v___x_596_ = lean_usize_of_nat(v___x_580_);
v___x_597_ = ((size_t)1ULL);
v___x_598_ = lean_usize_sub(v___x_596_, v___x_597_);
v___x_599_ = lean_usize_land(v___x_595_, v___x_598_);
v___x_600_ = lean_array_uget_borrowed(v_x_570_, v___x_599_);
lean_inc(v___x_600_);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 2, v___x_600_);
v___x_602_ = v___x_576_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v_key_572_);
lean_ctor_set(v_reuseFailAlloc_605_, 1, v_value_573_);
lean_ctor_set(v_reuseFailAlloc_605_, 2, v___x_600_);
v___x_602_ = v_reuseFailAlloc_605_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; 
v___x_603_ = lean_array_uset(v_x_570_, v___x_599_, v___x_602_);
v_x_570_ = v___x_603_;
v_x_571_ = v_tail_574_;
goto _start;
}
}
}
else
{
return v_x_570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7___redArg(lean_object* v_i_607_, lean_object* v_source_608_, lean_object* v_target_609_){
_start:
{
lean_object* v___x_610_; uint8_t v___x_611_; 
v___x_610_ = lean_array_get_size(v_source_608_);
v___x_611_ = lean_nat_dec_lt(v_i_607_, v___x_610_);
if (v___x_611_ == 0)
{
lean_dec_ref(v_source_608_);
lean_dec(v_i_607_);
return v_target_609_;
}
else
{
lean_object* v_xs_612_; lean_object* v_es_613_; lean_object* v___x_614_; lean_object* v_source_615_; lean_object* v_target_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_xs_612_ = lean_ensure_exclusive_array(v_source_608_);
v_es_613_ = lean_array_fget_borrowed(v_xs_612_, v_i_607_);
v___x_614_ = lean_box(0);
v_source_615_ = lean_array_fset_exclusive_no_dec(v_xs_612_, v_i_607_, v___x_614_);
v_target_616_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8___redArg(v_target_609_, v_es_613_);
v___x_617_ = lean_unsigned_to_nat(1u);
v___x_618_ = lean_nat_add(v_i_607_, v___x_617_);
lean_dec(v_i_607_);
v_i_607_ = v___x_618_;
v_source_608_ = v_source_615_;
v_target_609_ = v_target_616_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6___redArg(lean_object* v_data_620_){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v_nbuckets_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_621_ = lean_array_get_size(v_data_620_);
v___x_622_ = lean_unsigned_to_nat(2u);
v_nbuckets_623_ = lean_nat_mul(v___x_621_, v___x_622_);
v___x_624_ = lean_unsigned_to_nat(0u);
v___x_625_ = lean_box(0);
v___x_626_ = lean_mk_array(v_nbuckets_623_, v___x_625_);
v___x_627_ = lean_array_propagate_mark(v_data_620_, v___x_626_);
v___x_628_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7___redArg(v___x_624_, v_data_620_, v___x_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3___redArg(lean_object* v_m_629_, lean_object* v_a_630_, lean_object* v_b_631_){
_start:
{
lean_object* v_size_632_; lean_object* v_buckets_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_685_; 
v_size_632_ = lean_ctor_get(v_m_629_, 0);
v_buckets_633_ = lean_ctor_get(v_m_629_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v_m_629_);
if (v_isSharedCheck_685_ == 0)
{
v___x_635_ = v_m_629_;
v_isShared_636_ = v_isSharedCheck_685_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_buckets_633_);
lean_inc(v_size_632_);
lean_dec(v_m_629_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_685_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v_fst_637_; lean_object* v_snd_638_; lean_object* v___x_639_; size_t v___x_640_; size_t v___x_641_; size_t v___x_642_; uint64_t v___x_643_; size_t v___x_644_; size_t v___x_645_; uint64_t v___x_646_; uint64_t v___x_647_; uint64_t v___x_648_; uint64_t v___x_649_; uint64_t v_fold_650_; uint64_t v___x_651_; uint64_t v___x_652_; uint64_t v___x_653_; size_t v___x_654_; size_t v___x_655_; size_t v___x_656_; size_t v___x_657_; size_t v___x_658_; lean_object* v_bkt_659_; uint8_t v___x_660_; 
v_fst_637_ = lean_ctor_get(v_a_630_, 0);
v_snd_638_ = lean_ctor_get(v_a_630_, 1);
v___x_639_ = lean_array_get_size(v_buckets_633_);
v___x_640_ = lean_ptr_addr(v_fst_637_);
v___x_641_ = ((size_t)3ULL);
v___x_642_ = lean_usize_shift_right(v___x_640_, v___x_641_);
v___x_643_ = lean_usize_to_uint64(v___x_642_);
v___x_644_ = lean_ptr_addr(v_snd_638_);
v___x_645_ = lean_usize_shift_right(v___x_644_, v___x_641_);
v___x_646_ = lean_usize_to_uint64(v___x_645_);
v___x_647_ = lean_uint64_mix_hash(v___x_643_, v___x_646_);
v___x_648_ = 32ULL;
v___x_649_ = lean_uint64_shift_right(v___x_647_, v___x_648_);
v_fold_650_ = lean_uint64_xor(v___x_647_, v___x_649_);
v___x_651_ = 16ULL;
v___x_652_ = lean_uint64_shift_right(v_fold_650_, v___x_651_);
v___x_653_ = lean_uint64_xor(v_fold_650_, v___x_652_);
v___x_654_ = lean_uint64_to_usize(v___x_653_);
v___x_655_ = lean_usize_of_nat(v___x_639_);
v___x_656_ = ((size_t)1ULL);
v___x_657_ = lean_usize_sub(v___x_655_, v___x_656_);
v___x_658_ = lean_usize_land(v___x_654_, v___x_657_);
v_bkt_659_ = lean_array_uget_borrowed(v_buckets_633_, v___x_658_);
v___x_660_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(v_a_630_, v_bkt_659_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; lean_object* v_size_x27_662_; lean_object* v___x_663_; lean_object* v_buckets_x27_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_661_ = lean_unsigned_to_nat(1u);
v_size_x27_662_ = lean_nat_add(v_size_632_, v___x_661_);
lean_dec(v_size_632_);
lean_inc(v_bkt_659_);
v___x_663_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_663_, 0, v_a_630_);
lean_ctor_set(v___x_663_, 1, v_b_631_);
lean_ctor_set(v___x_663_, 2, v_bkt_659_);
v_buckets_x27_664_ = lean_array_uset(v_buckets_633_, v___x_658_, v___x_663_);
v___x_665_ = lean_unsigned_to_nat(4u);
v___x_666_ = lean_nat_mul(v_size_x27_662_, v___x_665_);
v___x_667_ = lean_unsigned_to_nat(3u);
v___x_668_ = lean_nat_div(v___x_666_, v___x_667_);
lean_dec(v___x_666_);
v___x_669_ = lean_array_get_size(v_buckets_x27_664_);
v___x_670_ = lean_nat_dec_le(v___x_668_, v___x_669_);
lean_dec(v___x_668_);
if (v___x_670_ == 0)
{
lean_object* v_val_671_; lean_object* v___x_673_; 
v_val_671_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6___redArg(v_buckets_x27_664_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 1, v_val_671_);
lean_ctor_set(v___x_635_, 0, v_size_x27_662_);
v___x_673_ = v___x_635_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_size_x27_662_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_val_671_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
else
{
lean_object* v___x_676_; 
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 1, v_buckets_x27_664_);
lean_ctor_set(v___x_635_, 0, v_size_x27_662_);
v___x_676_ = v___x_635_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_size_x27_662_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_buckets_x27_664_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
else
{
lean_object* v___x_678_; lean_object* v_buckets_x27_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_683_; 
lean_inc(v_bkt_659_);
v___x_678_ = lean_box(0);
v_buckets_x27_679_ = lean_array_uset(v_buckets_633_, v___x_658_, v___x_678_);
v___x_680_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(v_a_630_, v_b_631_, v_bkt_659_);
v___x_681_ = lean_array_uset(v_buckets_x27_679_, v___x_658_, v___x_680_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 1, v___x_681_);
v___x_683_ = v___x_635_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_size_632_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v___x_681_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(lean_object* v_userName_686_, lean_object* v_type_687_, lean_object* v_value_688_, uint8_t v_nondep_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
lean_object* v___x_698_; lean_object* v_key_699_; lean_object* v___x_700_; lean_object* v_valueMap_701_; lean_object* v___x_702_; 
v___x_698_ = l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default;
lean_inc_ref(v_value_688_);
lean_inc_ref(v_type_687_);
v_key_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_699_, 0, v_type_687_);
lean_ctor_set(v_key_699_, 1, v_value_688_);
v___x_700_ = lean_st_ref_get(v_a_690_);
v_valueMap_701_ = lean_ctor_get(v___x_700_, 4);
lean_inc_ref(v_valueMap_701_);
lean_dec(v___x_700_);
v___x_702_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(v_valueMap_701_, v_key_699_);
lean_dec_ref(v_valueMap_701_);
if (lean_obj_tag(v___x_702_) == 1)
{
lean_object* v_val_703_; lean_object* v___y_705_; 
lean_dec_ref_known(v_key_699_, 2);
lean_dec_ref(v_value_688_);
lean_dec_ref(v_type_687_);
lean_dec(v_userName_686_);
v_val_703_ = lean_ctor_get(v___x_702_, 0);
lean_inc(v_val_703_);
lean_dec_ref_known(v___x_702_, 1);
if (v_nondep_689_ == 0)
{
lean_object* v___x_711_; lean_object* v_cache_712_; lean_object* v_cacheClosed_713_; lean_object* v_hasLetCache_714_; lean_object* v_decls_715_; lean_object* v_valueMap_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_743_; 
v___x_711_ = lean_st_ref_take(v_a_690_);
v_cache_712_ = lean_ctor_get(v___x_711_, 0);
v_cacheClosed_713_ = lean_ctor_get(v___x_711_, 1);
v_hasLetCache_714_ = lean_ctor_get(v___x_711_, 2);
v_decls_715_ = lean_ctor_get(v___x_711_, 3);
v_valueMap_716_ = lean_ctor_get(v___x_711_, 4);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_711_);
if (v_isSharedCheck_743_ == 0)
{
v___x_718_ = v___x_711_;
v_isShared_719_ = v_isSharedCheck_743_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_valueMap_716_);
lean_inc(v_decls_715_);
lean_inc(v_hasLetCache_714_);
lean_inc(v_cacheClosed_713_);
lean_inc(v_cache_712_);
lean_dec(v___x_711_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_743_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___y_721_; lean_object* v___x_726_; uint8_t v___x_727_; 
v___x_726_ = lean_array_get_size(v_decls_715_);
v___x_727_ = lean_nat_dec_lt(v_val_703_, v___x_726_);
if (v___x_727_ == 0)
{
v___y_721_ = v_decls_715_;
goto v___jp_720_;
}
else
{
lean_object* v_v_728_; lean_object* v_fvar_729_; lean_object* v_userName_730_; lean_object* v_type_731_; lean_object* v_value_732_; lean_object* v___x_734_; uint8_t v_isShared_735_; uint8_t v_isSharedCheck_742_; 
v_v_728_ = lean_array_fget(v_decls_715_, v_val_703_);
v_fvar_729_ = lean_ctor_get(v_v_728_, 0);
v_userName_730_ = lean_ctor_get(v_v_728_, 1);
v_type_731_ = lean_ctor_get(v_v_728_, 2);
v_value_732_ = lean_ctor_get(v_v_728_, 3);
v_isSharedCheck_742_ = !lean_is_exclusive(v_v_728_);
if (v_isSharedCheck_742_ == 0)
{
v___x_734_ = v_v_728_;
v_isShared_735_ = v_isSharedCheck_742_;
goto v_resetjp_733_;
}
else
{
lean_inc(v_value_732_);
lean_inc(v_type_731_);
lean_inc(v_userName_730_);
lean_inc(v_fvar_729_);
lean_dec(v_v_728_);
v___x_734_ = lean_box(0);
v_isShared_735_ = v_isSharedCheck_742_;
goto v_resetjp_733_;
}
v_resetjp_733_:
{
lean_object* v___x_736_; lean_object* v_xs_x27_737_; lean_object* v___x_739_; 
v___x_736_ = lean_box(0);
v_xs_x27_737_ = lean_array_fset(v_decls_715_, v_val_703_, v___x_736_);
if (v_isShared_735_ == 0)
{
v___x_739_ = v___x_734_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_fvar_729_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v_userName_730_);
lean_ctor_set(v_reuseFailAlloc_741_, 2, v_type_731_);
lean_ctor_set(v_reuseFailAlloc_741_, 3, v_value_732_);
v___x_739_ = v_reuseFailAlloc_741_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_740_; 
lean_ctor_set_uint8(v___x_739_, sizeof(void*)*4, v_nondep_689_);
v___x_740_ = lean_array_fset(v_xs_x27_737_, v_val_703_, v___x_739_);
v___y_721_ = v___x_740_;
goto v___jp_720_;
}
}
}
v___jp_720_:
{
lean_object* v___x_723_; 
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 3, v___y_721_);
v___x_723_ = v___x_718_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v_cache_712_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v_cacheClosed_713_);
lean_ctor_set(v_reuseFailAlloc_725_, 2, v_hasLetCache_714_);
lean_ctor_set(v_reuseFailAlloc_725_, 3, v___y_721_);
lean_ctor_set(v_reuseFailAlloc_725_, 4, v_valueMap_716_);
v___x_723_ = v_reuseFailAlloc_725_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_724_; 
v___x_724_ = lean_st_ref_put(v_a_690_, v___x_723_);
v___y_705_ = v_a_690_;
goto v___jp_704_;
}
}
}
}
else
{
v___y_705_ = v_a_690_;
goto v___jp_704_;
}
v___jp_704_:
{
lean_object* v___x_706_; lean_object* v_decls_707_; lean_object* v___x_708_; lean_object* v_fvar_709_; uint8_t v_tag_710_; 
v___x_706_ = lean_st_ref_get(v___y_705_);
v_decls_707_ = lean_ctor_get(v___x_706_, 3);
lean_inc_ref(v_decls_707_);
lean_dec(v___x_706_);
v___x_708_ = lean_array_get(v___x_698_, v_decls_707_, v_val_703_);
lean_dec(v_val_703_);
lean_dec_ref(v_decls_707_);
v_fvar_709_ = lean_ctor_get(v___x_708_, 0);
lean_inc_ref(v_fvar_709_);
lean_dec(v___x_708_);
v_tag_710_ = 0;
struct lean_results_1 _res = {v_fvar_709_, v_tag_710_};
return _res;
}
}
else
{
lean_object* v___y_744_; uint8_t v___y_745_; 
lean_dec(v___x_702_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(v_a_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
lean_object* v___y_746_; uint8_t v___y_747_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(v___y_744_, v_a_692_);
v___y_746_ = _res.v0;
v___y_747_ = _res.v1;
}
if (v___y_747_ == 0)
{
lean_object* v___x_748_; lean_object* v_decls_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v_cache_752_; lean_object* v_cacheClosed_753_; lean_object* v_hasLetCache_754_; lean_object* v_decls_755_; lean_object* v_valueMap_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_768_; 
v___x_748_ = lean_st_ref_get(v_a_690_);
v_decls_749_ = lean_ctor_get(v___x_748_, 3);
lean_inc_ref(v_decls_749_);
lean_dec(v___x_748_);
v___x_750_ = lean_array_get_size(v_decls_749_);
lean_dec_ref(v_decls_749_);
v___x_751_ = lean_st_ref_take(v_a_690_);
v_cache_752_ = lean_ctor_get(v___x_751_, 0);
v_cacheClosed_753_ = lean_ctor_get(v___x_751_, 1);
v_hasLetCache_754_ = lean_ctor_get(v___x_751_, 2);
v_decls_755_ = lean_ctor_get(v___x_751_, 3);
v_valueMap_756_ = lean_ctor_get(v___x_751_, 4);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_768_ == 0)
{
v___x_758_ = v___x_751_;
v_isShared_759_ = v_isSharedCheck_768_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_valueMap_756_);
lean_inc(v_decls_755_);
lean_inc(v_hasLetCache_754_);
lean_inc(v_cacheClosed_753_);
lean_inc(v_cache_752_);
lean_dec(v___x_751_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_768_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_764_; 
lean_inc(v___y_746_);
v___x_760_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_760_, 0, v___y_746_);
lean_ctor_set(v___x_760_, 1, v_userName_686_);
lean_ctor_set(v___x_760_, 2, v_type_687_);
lean_ctor_set(v___x_760_, 3, v_value_688_);
lean_ctor_set_uint8(v___x_760_, sizeof(void*)*4, v_nondep_689_);
v___x_761_ = lean_array_push(v_decls_755_, v___x_760_);
v___x_762_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3___redArg(v_valueMap_756_, v_key_699_, v___x_750_);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 4, v___x_762_);
lean_ctor_set(v___x_758_, 3, v___x_761_);
v___x_764_ = v___x_758_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_cache_752_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_cacheClosed_753_);
lean_ctor_set(v_reuseFailAlloc_767_, 2, v_hasLetCache_754_);
lean_ctor_set(v_reuseFailAlloc_767_, 3, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_767_, 4, v___x_762_);
v___x_764_ = v_reuseFailAlloc_767_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
lean_object* v___x_765_; uint8_t v_tag_766_; 
v___x_765_ = lean_st_ref_put(v_a_690_, v___x_764_);
v_tag_766_ = 0;
struct lean_results_1 _res = {v___y_746_, v_tag_766_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_key_699_, 2);
lean_dec_ref(v_value_688_);
lean_dec_ref(v_type_687_);
lean_dec(v_userName_686_);
struct lean_results_1 _res = {v___y_746_, v___y_747_};
return _res;
}
}
else
{
uint8_t v_tag_769_; 
lean_dec_ref_known(v_key_699_, 2);
lean_dec_ref(v_value_688_);
lean_dec_ref(v_type_687_);
lean_dec(v_userName_686_);
v_tag_769_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_769_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl___boxed(lean_object* v_userName_770_, lean_object* v_type_771_, lean_object* v_value_772_, lean_object* v_nondep_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_){
_start:
{
uint8_t v_nondep_boxed_782_; lean_object* v_res_783_; 
v_nondep_boxed_782_ = lean_unbox(v_nondep_773_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(v_userName_770_, v_type_771_, v_value_772_, v_nondep_boxed_782_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_, v_a_780_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v_a_780_);
lean_dec_ref(v_a_779_);
lean_dec(v_a_778_);
lean_dec_ref(v_a_777_);
lean_dec(v_a_776_);
lean_dec_ref(v_a_775_);
lean_dec(v_a_774_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0(lean_object* v_00_u03b2_784_, lean_object* v_m_785_, lean_object* v_a_786_){
_start:
{
lean_object* v___x_787_; 
v___x_787_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(v_m_785_, v_a_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___boxed(lean_object* v_00_u03b2_788_, lean_object* v_m_789_, lean_object* v_a_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0(v_00_u03b2_788_, v_m_789_, v_a_790_);
lean_dec_ref(v_a_790_);
lean_dec_ref(v_m_789_);
return v_res_791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2(lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(v___y_798_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___boxed(lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
lean_object* v_res_810_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2(v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
v_res_810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_810_, 0, _res.v0);
}
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3(lean_object* v_00_u03b2_811_, lean_object* v_m_812_, lean_object* v_a_813_, lean_object* v_b_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3___redArg(v_m_812_, v_a_813_, v_b_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0(lean_object* v_00_u03b2_816_, lean_object* v_a_817_, lean_object* v_x_818_){
_start:
{
lean_object* v___x_819_; 
v___x_819_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(v_a_817_, v_x_818_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_820_, lean_object* v_a_821_, lean_object* v_x_822_){
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0(v_00_u03b2_820_, v_a_821_, v_x_822_);
lean_dec(v_x_822_);
lean_dec_ref(v_a_821_);
return v_res_823_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5(lean_object* v_00_u03b2_824_, lean_object* v_a_825_, lean_object* v_x_826_){
_start:
{
uint8_t v___x_827_; 
v___x_827_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(v_a_825_, v_x_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___boxed(lean_object* v_00_u03b2_828_, lean_object* v_a_829_, lean_object* v_x_830_){
_start:
{
uint8_t v_res_831_; lean_object* v_r_832_; 
v_res_831_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5(v_00_u03b2_828_, v_a_829_, v_x_830_);
lean_dec(v_x_830_);
lean_dec_ref(v_a_829_);
v_r_832_ = lean_box(v_res_831_);
return v_r_832_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6(lean_object* v_00_u03b2_833_, lean_object* v_data_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6___redArg(v_data_834_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7(lean_object* v_00_u03b2_836_, lean_object* v_a_837_, lean_object* v_b_838_, lean_object* v_x_839_){
_start:
{
lean_object* v___x_840_; 
v___x_840_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(v_a_837_, v_b_838_, v_x_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7(lean_object* v_00_u03b2_841_, lean_object* v_i_842_, lean_object* v_source_843_, lean_object* v_target_844_){
_start:
{
lean_object* v___x_845_; 
v___x_845_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7___redArg(v_i_842_, v_source_843_, v_target_844_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8(lean_object* v_00_u03b2_846_, lean_object* v_x_847_, lean_object* v_x_848_){
_start:
{
lean_object* v___x_849_; 
v___x_849_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8___redArg(v_x_847_, v_x_848_);
return v___x_849_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0(void){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(lean_object* v_msg_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
lean_object* v___x_859_; lean_object* v___x_1048__overap_860_; lean_object* v___x_861_; 
v___x_859_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0);
v___x_1048__overap_860_ = lean_panic_fn_borrowed(v___x_859_, v_msg_851_);
lean_inc(v___y_857_);
lean_inc_ref(v___y_856_);
lean_inc(v___y_855_);
lean_inc_ref(v___y_854_);
lean_inc(v___y_853_);
lean_inc_ref(v___y_852_);
v___x_861_ = lean_apply_7(v___x_1048__overap_860_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_861_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_861_);
lean_dec_ref(v___x_861_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___boxed(lean_object* v_msg_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v_msg_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(lean_object* v_x_871_, uint8_t v_bi_872_, lean_object* v_t_873_, lean_object* v_b_874_, lean_object* v___y_875_, uint8_t v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v___y_880_; lean_object* v___y_881_; 
if (v___y_876_ == 0)
{
v___y_880_ = v___y_875_;
v___y_881_ = v___y_878_;
goto v___jp_879_;
}
else
{
lean_object* v___x_903_; 
v___x_903_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_873_, v___y_876_, v___y_877_, v___y_878_);
if (lean_ptr_tag(v___x_903_) == 0)
{
lean_object* v_a_904_; lean_object* v___x_905_; 
v_a_904_ = lean_ctor_get(v___x_903_, 1);
lean_inc(v_a_904_);
lean_dec_ref_known(v___x_903_, 2);
v___x_905_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_874_, v___y_876_, v___y_877_, v_a_904_);
if (lean_ptr_tag(v___x_905_) == 0)
{
lean_object* v_a_906_; 
v_a_906_ = lean_ctor_get(v___x_905_, 1);
lean_inc(v_a_906_);
lean_dec_ref_known(v___x_905_, 2);
v___y_880_ = v___y_875_;
v___y_881_ = v_a_906_;
goto v___jp_879_;
}
else
{
lean_object* v_a_907_; lean_object* v_a_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_915_; 
lean_dec_ref(v___y_875_);
lean_dec_ref(v_b_874_);
lean_dec_ref(v_t_873_);
lean_dec(v_x_871_);
v_a_907_ = lean_ctor_get(v___x_905_, 0);
v_a_908_ = lean_ctor_get(v___x_905_, 1);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_905_);
if (v_isSharedCheck_915_ == 0)
{
v___x_910_ = v___x_905_;
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_a_908_);
lean_inc(v_a_907_);
lean_dec(v___x_905_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_913_; 
if (v_isShared_911_ == 0)
{
v___x_913_ = v___x_910_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_907_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v_a_908_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
else
{
lean_object* v_a_916_; lean_object* v_a_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_924_; 
lean_dec_ref(v___y_875_);
lean_dec_ref(v_b_874_);
lean_dec_ref(v_t_873_);
lean_dec(v_x_871_);
v_a_916_ = lean_ctor_get(v___x_903_, 0);
v_a_917_ = lean_ctor_get(v___x_903_, 1);
v_isSharedCheck_924_ = !lean_is_exclusive(v___x_903_);
if (v_isSharedCheck_924_ == 0)
{
v___x_919_ = v___x_903_;
v_isShared_920_ = v_isSharedCheck_924_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_a_917_);
lean_inc(v_a_916_);
lean_dec(v___x_903_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_924_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v___x_922_; 
if (v_isShared_920_ == 0)
{
v___x_922_ = v___x_919_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v_a_916_);
lean_ctor_set(v_reuseFailAlloc_923_, 1, v_a_917_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
}
v___jp_879_:
{
lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_882_ = l_Lean_Expr_lam___override(v_x_871_, v_t_873_, v_b_874_, v_bi_872_);
v___x_883_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_882_, v___y_881_);
if (lean_ptr_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; lean_object* v_a_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_893_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
v_a_885_ = lean_ctor_get(v___x_883_, 1);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_893_ == 0)
{
v___x_887_ = v___x_883_;
v_isShared_888_ = v_isSharedCheck_893_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_a_885_);
lean_inc(v_a_884_);
lean_dec(v___x_883_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_893_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_889_; lean_object* v___x_891_; 
v___x_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_889_, 0, v_a_884_);
lean_ctor_set(v___x_889_, 1, v___y_880_);
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 0, v___x_889_);
v___x_891_ = v___x_887_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___x_889_);
lean_ctor_set(v_reuseFailAlloc_892_, 1, v_a_885_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
else
{
lean_object* v_a_894_; lean_object* v_a_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_902_; 
lean_dec_ref(v___y_880_);
v_a_894_ = lean_ctor_get(v___x_883_, 0);
v_a_895_ = lean_ctor_get(v___x_883_, 1);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_902_ == 0)
{
v___x_897_ = v___x_883_;
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_a_895_);
lean_inc(v_a_894_);
lean_dec(v___x_883_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_900_; 
if (v_isShared_898_ == 0)
{
v___x_900_ = v___x_897_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_a_894_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_a_895_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2___boxed(lean_object* v_x_925_, lean_object* v_bi_926_, lean_object* v_t_927_, lean_object* v_b_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
uint8_t v_bi_boxed_933_; uint8_t v___y_13461__boxed_934_; lean_object* v_res_935_; 
v_bi_boxed_933_ = lean_unbox(v_bi_926_);
v___y_13461__boxed_934_ = lean_unbox(v___y_930_);
v_res_935_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_x_925_, v_bi_boxed_933_, v_t_927_, v_b_928_, v___y_929_, v___y_13461__boxed_934_, v___y_931_, v___y_932_);
lean_dec_ref(v___y_931_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(lean_object* v_structName_936_, lean_object* v_idx_937_, lean_object* v_struct_938_, lean_object* v___y_939_, uint8_t v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_){
_start:
{
lean_object* v___y_944_; lean_object* v___y_945_; 
if (v___y_940_ == 0)
{
v___y_944_ = v___y_939_;
v___y_945_ = v___y_942_;
goto v___jp_943_;
}
else
{
lean_object* v___x_967_; 
v___x_967_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_struct_938_, v___y_940_, v___y_941_, v___y_942_);
if (lean_ptr_tag(v___x_967_) == 0)
{
lean_object* v_a_968_; 
v_a_968_ = lean_ctor_get(v___x_967_, 1);
lean_inc(v_a_968_);
lean_dec_ref_known(v___x_967_, 2);
v___y_944_ = v___y_939_;
v___y_945_ = v_a_968_;
goto v___jp_943_;
}
else
{
lean_object* v_a_969_; lean_object* v_a_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_977_; 
lean_dec_ref(v___y_939_);
lean_dec_ref(v_struct_938_);
lean_dec(v_idx_937_);
lean_dec(v_structName_936_);
v_a_969_ = lean_ctor_get(v___x_967_, 0);
v_a_970_ = lean_ctor_get(v___x_967_, 1);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_967_);
if (v_isSharedCheck_977_ == 0)
{
v___x_972_ = v___x_967_;
v_isShared_973_ = v_isSharedCheck_977_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_a_970_);
lean_inc(v_a_969_);
lean_dec(v___x_967_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_977_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___x_975_; 
if (v_isShared_973_ == 0)
{
v___x_975_ = v___x_972_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v_a_969_);
lean_ctor_set(v_reuseFailAlloc_976_, 1, v_a_970_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
v___jp_943_:
{
lean_object* v___x_946_; lean_object* v___x_947_; 
v___x_946_ = l_Lean_Expr_proj___override(v_structName_936_, v_idx_937_, v_struct_938_);
v___x_947_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_946_, v___y_945_);
if (lean_ptr_tag(v___x_947_) == 0)
{
lean_object* v_a_948_; lean_object* v_a_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_957_; 
v_a_948_ = lean_ctor_get(v___x_947_, 0);
v_a_949_ = lean_ctor_get(v___x_947_, 1);
v_isSharedCheck_957_ = !lean_is_exclusive(v___x_947_);
if (v_isSharedCheck_957_ == 0)
{
v___x_951_ = v___x_947_;
v_isShared_952_ = v_isSharedCheck_957_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_a_949_);
lean_inc(v_a_948_);
lean_dec(v___x_947_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_957_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_953_; lean_object* v___x_955_; 
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v_a_948_);
lean_ctor_set(v___x_953_, 1, v___y_944_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 0, v___x_953_);
v___x_955_ = v___x_951_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_953_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v_a_949_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
else
{
lean_object* v_a_958_; lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_966_; 
lean_dec_ref(v___y_944_);
v_a_958_ = lean_ctor_get(v___x_947_, 0);
v_a_959_ = lean_ctor_get(v___x_947_, 1);
v_isSharedCheck_966_ = !lean_is_exclusive(v___x_947_);
if (v_isSharedCheck_966_ == 0)
{
v___x_961_ = v___x_947_;
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_inc(v_a_958_);
lean_dec(v___x_947_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_966_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_964_; 
if (v_isShared_962_ == 0)
{
v___x_964_ = v___x_961_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_a_958_);
lean_ctor_set(v_reuseFailAlloc_965_, 1, v_a_959_);
v___x_964_ = v_reuseFailAlloc_965_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
return v___x_964_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6___boxed(lean_object* v_structName_978_, lean_object* v_idx_979_, lean_object* v_struct_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
uint8_t v___y_13567__boxed_985_; lean_object* v_res_986_; 
v___y_13567__boxed_985_ = lean_unbox(v___y_982_);
v_res_986_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(v_structName_978_, v_idx_979_, v_struct_980_, v___y_981_, v___y_13567__boxed_985_, v___y_983_, v___y_984_);
lean_dec_ref(v___y_983_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(lean_object* v_f_987_, lean_object* v_a_988_, lean_object* v___y_989_, uint8_t v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v___y_994_; lean_object* v___y_995_; 
if (v___y_990_ == 0)
{
v___y_994_ = v___y_989_;
v___y_995_ = v___y_992_;
goto v___jp_993_;
}
else
{
lean_object* v___x_1017_; 
v___x_1017_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_987_, v___y_990_, v___y_991_, v___y_992_);
if (lean_ptr_tag(v___x_1017_) == 0)
{
lean_object* v_a_1018_; lean_object* v___x_1019_; 
v_a_1018_ = lean_ctor_get(v___x_1017_, 1);
lean_inc(v_a_1018_);
lean_dec_ref_known(v___x_1017_, 2);
v___x_1019_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_988_, v___y_990_, v___y_991_, v_a_1018_);
if (lean_ptr_tag(v___x_1019_) == 0)
{
lean_object* v_a_1020_; 
v_a_1020_ = lean_ctor_get(v___x_1019_, 1);
lean_inc(v_a_1020_);
lean_dec_ref_known(v___x_1019_, 2);
v___y_994_ = v___y_989_;
v___y_995_ = v_a_1020_;
goto v___jp_993_;
}
else
{
lean_object* v_a_1021_; lean_object* v_a_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1029_; 
lean_dec_ref(v___y_989_);
lean_dec_ref(v_a_988_);
lean_dec_ref(v_f_987_);
v_a_1021_ = lean_ctor_get(v___x_1019_, 0);
v_a_1022_ = lean_ctor_get(v___x_1019_, 1);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_1019_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1024_ = v___x_1019_;
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_a_1022_);
lean_inc(v_a_1021_);
lean_dec(v___x_1019_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1027_; 
if (v_isShared_1025_ == 0)
{
v___x_1027_ = v___x_1024_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_a_1021_);
lean_ctor_set(v_reuseFailAlloc_1028_, 1, v_a_1022_);
v___x_1027_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
return v___x_1027_;
}
}
}
}
else
{
lean_object* v_a_1030_; lean_object* v_a_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1038_; 
lean_dec_ref(v___y_989_);
lean_dec_ref(v_a_988_);
lean_dec_ref(v_f_987_);
v_a_1030_ = lean_ctor_get(v___x_1017_, 0);
v_a_1031_ = lean_ctor_get(v___x_1017_, 1);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1033_ = v___x_1017_;
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_a_1031_);
lean_inc(v_a_1030_);
lean_dec(v___x_1017_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1036_; 
if (v_isShared_1034_ == 0)
{
v___x_1036_ = v___x_1033_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v_a_1030_);
lean_ctor_set(v_reuseFailAlloc_1037_, 1, v_a_1031_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
}
}
v___jp_993_:
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = l_Lean_Expr_app___override(v_f_987_, v_a_988_);
v___x_997_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_996_, v___y_995_);
if (lean_ptr_tag(v___x_997_) == 0)
{
lean_object* v_a_998_; lean_object* v_a_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1007_; 
v_a_998_ = lean_ctor_get(v___x_997_, 0);
v_a_999_ = lean_ctor_get(v___x_997_, 1);
v_isSharedCheck_1007_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_1001_ = v___x_997_;
v_isShared_1002_ = v_isSharedCheck_1007_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_a_999_);
lean_inc(v_a_998_);
lean_dec(v___x_997_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1007_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v___x_1003_; lean_object* v___x_1005_; 
v___x_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1003_, 0, v_a_998_);
lean_ctor_set(v___x_1003_, 1, v___y_994_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 0, v___x_1003_);
v___x_1005_ = v___x_1001_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_1003_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_a_999_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
else
{
lean_object* v_a_1008_; lean_object* v_a_1009_; lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1016_; 
lean_dec_ref(v___y_994_);
v_a_1008_ = lean_ctor_get(v___x_997_, 0);
v_a_1009_ = lean_ctor_get(v___x_997_, 1);
v_isSharedCheck_1016_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_1011_ = v___x_997_;
v_isShared_1012_ = v_isSharedCheck_1016_;
goto v_resetjp_1010_;
}
else
{
lean_inc(v_a_1009_);
lean_inc(v_a_1008_);
lean_dec(v___x_997_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1016_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v___x_1014_; 
if (v_isShared_1012_ == 0)
{
v___x_1014_ = v___x_1011_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_a_1008_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v_a_1009_);
v___x_1014_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
return v___x_1014_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1___boxed(lean_object* v_f_1039_, lean_object* v_a_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
uint8_t v___y_13650__boxed_1045_; lean_object* v_res_1046_; 
v___y_13650__boxed_1045_ = lean_unbox(v___y_1042_);
v_res_1046_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_f_1039_, v_a_1040_, v___y_1041_, v___y_13650__boxed_1045_, v___y_1043_, v___y_1044_);
lean_dec_ref(v___y_1043_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(lean_object* v_x_1047_, lean_object* v_t_1048_, lean_object* v_v_1049_, lean_object* v_b_1050_, uint8_t v_nondep_1051_, lean_object* v___y_1052_, uint8_t v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v___y_1057_; lean_object* v___y_1058_; 
if (v___y_1053_ == 0)
{
v___y_1057_ = v___y_1052_;
v___y_1058_ = v___y_1055_;
goto v___jp_1056_;
}
else
{
lean_object* v___x_1080_; 
v___x_1080_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_1048_, v___y_1053_, v___y_1054_, v___y_1055_);
if (lean_ptr_tag(v___x_1080_) == 0)
{
lean_object* v_a_1081_; lean_object* v___x_1082_; 
v_a_1081_ = lean_ctor_get(v___x_1080_, 1);
lean_inc(v_a_1081_);
lean_dec_ref_known(v___x_1080_, 2);
v___x_1082_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_v_1049_, v___y_1053_, v___y_1054_, v_a_1081_);
if (lean_ptr_tag(v___x_1082_) == 0)
{
lean_object* v_a_1083_; lean_object* v___x_1084_; 
v_a_1083_ = lean_ctor_get(v___x_1082_, 1);
lean_inc(v_a_1083_);
lean_dec_ref_known(v___x_1082_, 2);
v___x_1084_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_1050_, v___y_1053_, v___y_1054_, v_a_1083_);
if (lean_ptr_tag(v___x_1084_) == 0)
{
lean_object* v_a_1085_; 
v_a_1085_ = lean_ctor_get(v___x_1084_, 1);
lean_inc(v_a_1085_);
lean_dec_ref_known(v___x_1084_, 2);
v___y_1057_ = v___y_1052_;
v___y_1058_ = v_a_1085_;
goto v___jp_1056_;
}
else
{
lean_object* v_a_1086_; lean_object* v_a_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1094_; 
lean_dec_ref(v___y_1052_);
lean_dec_ref(v_b_1050_);
lean_dec_ref(v_v_1049_);
lean_dec_ref(v_t_1048_);
lean_dec(v_x_1047_);
v_a_1086_ = lean_ctor_get(v___x_1084_, 0);
v_a_1087_ = lean_ctor_get(v___x_1084_, 1);
v_isSharedCheck_1094_ = !lean_is_exclusive(v___x_1084_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1089_ = v___x_1084_;
v_isShared_1090_ = v_isSharedCheck_1094_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_a_1087_);
lean_inc(v_a_1086_);
lean_dec(v___x_1084_);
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
v_reuseFailAlloc_1093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_a_1086_);
lean_ctor_set(v_reuseFailAlloc_1093_, 1, v_a_1087_);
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
lean_object* v_a_1095_; lean_object* v_a_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1103_; 
lean_dec_ref(v___y_1052_);
lean_dec_ref(v_b_1050_);
lean_dec_ref(v_v_1049_);
lean_dec_ref(v_t_1048_);
lean_dec(v_x_1047_);
v_a_1095_ = lean_ctor_get(v___x_1082_, 0);
v_a_1096_ = lean_ctor_get(v___x_1082_, 1);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1082_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1098_ = v___x_1082_;
v_isShared_1099_ = v_isSharedCheck_1103_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_a_1096_);
lean_inc(v_a_1095_);
lean_dec(v___x_1082_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1103_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
lean_object* v___x_1101_; 
if (v_isShared_1099_ == 0)
{
v___x_1101_ = v___x_1098_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v_a_1095_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_a_1096_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
}
else
{
lean_object* v_a_1104_; lean_object* v_a_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1112_; 
lean_dec_ref(v___y_1052_);
lean_dec_ref(v_b_1050_);
lean_dec_ref(v_v_1049_);
lean_dec_ref(v_t_1048_);
lean_dec(v_x_1047_);
v_a_1104_ = lean_ctor_get(v___x_1080_, 0);
v_a_1105_ = lean_ctor_get(v___x_1080_, 1);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1080_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1107_ = v___x_1080_;
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_a_1105_);
lean_inc(v_a_1104_);
lean_dec(v___x_1080_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1110_; 
if (v_isShared_1108_ == 0)
{
v___x_1110_ = v___x_1107_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v_a_1104_);
lean_ctor_set(v_reuseFailAlloc_1111_, 1, v_a_1105_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
v___jp_1056_:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = l_Lean_Expr_letE___override(v_x_1047_, v_t_1048_, v_v_1049_, v_b_1050_, v_nondep_1051_);
v___x_1060_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1059_, v___y_1058_);
if (lean_ptr_tag(v___x_1060_) == 0)
{
lean_object* v_a_1061_; lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1070_; 
v_a_1061_ = lean_ctor_get(v___x_1060_, 0);
v_a_1062_ = lean_ctor_get(v___x_1060_, 1);
v_isSharedCheck_1070_ = !lean_is_exclusive(v___x_1060_);
if (v_isSharedCheck_1070_ == 0)
{
v___x_1064_ = v___x_1060_;
v_isShared_1065_ = v_isSharedCheck_1070_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_inc(v_a_1061_);
lean_dec(v___x_1060_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1070_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1066_; lean_object* v___x_1068_; 
v___x_1066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1066_, 0, v_a_1061_);
lean_ctor_set(v___x_1066_, 1, v___y_1057_);
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 0, v___x_1066_);
v___x_1068_ = v___x_1064_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v_a_1062_);
v___x_1068_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
return v___x_1068_;
}
}
}
else
{
lean_object* v_a_1071_; lean_object* v_a_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1079_; 
lean_dec_ref(v___y_1057_);
v_a_1071_ = lean_ctor_get(v___x_1060_, 0);
v_a_1072_ = lean_ctor_get(v___x_1060_, 1);
v_isSharedCheck_1079_ = !lean_is_exclusive(v___x_1060_);
if (v_isSharedCheck_1079_ == 0)
{
v___x_1074_ = v___x_1060_;
v_isShared_1075_ = v_isSharedCheck_1079_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_a_1072_);
lean_inc(v_a_1071_);
lean_dec(v___x_1060_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1079_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v___x_1077_; 
if (v_isShared_1075_ == 0)
{
v___x_1077_ = v___x_1074_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_a_1071_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v_a_1072_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
return v___x_1077_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4___boxed(lean_object* v_x_1113_, lean_object* v_t_1114_, lean_object* v_v_1115_, lean_object* v_b_1116_, lean_object* v_nondep_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
uint8_t v_nondep_boxed_1122_; uint8_t v___y_13756__boxed_1123_; lean_object* v_res_1124_; 
v_nondep_boxed_1122_ = lean_unbox(v_nondep_1117_);
v___y_13756__boxed_1123_ = lean_unbox(v___y_1119_);
v_res_1124_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_x_1113_, v_t_1114_, v_v_1115_, v_b_1116_, v_nondep_boxed_1122_, v___y_1118_, v___y_13756__boxed_1123_, v___y_1120_, v___y_1121_);
lean_dec_ref(v___y_1120_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(lean_object* v_msg_1132_, lean_object* v___y_1133_, uint8_t v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v___f_1137_; lean_object* v___f_1138_; lean_object* v___f_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___f_1149_; lean_object* v___f_1150_; lean_object* v___f_1151_; lean_object* v___f_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_12975__overap_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___f_1137_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__0));
v___f_1138_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__1));
v___f_1139_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__2));
v___x_1140_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__3));
v___x_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
lean_ctor_set(v___x_1141_, 1, v___f_1137_);
v___x_1142_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__4));
v___x_1143_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__5));
v___x_1144_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1141_);
lean_ctor_set(v___x_1144_, 1, v___x_1142_);
lean_ctor_set(v___x_1144_, 2, v___f_1138_);
lean_ctor_set(v___x_1144_, 3, v___f_1139_);
lean_ctor_set(v___x_1144_, 4, v___x_1143_);
v___x_1145_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__6));
v___x_1146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1144_);
lean_ctor_set(v___x_1146_, 1, v___x_1145_);
v___x_1147_ = l_ReaderT_instMonad___redArg(v___x_1146_);
v___x_1148_ = l_ReaderT_instMonad___redArg(v___x_1147_);
lean_inc_ref_n(v___x_1148_, 6);
v___f_1149_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1149_, 0, v___x_1148_);
v___f_1150_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1150_, 0, v___x_1148_);
v___f_1151_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1151_, 0, v___x_1148_);
v___f_1152_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1152_, 0, v___x_1148_);
v___x_1153_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1153_, 0, lean_box(0));
lean_closure_set(v___x_1153_, 1, lean_box(0));
lean_closure_set(v___x_1153_, 2, v___x_1148_);
v___x_1154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
lean_ctor_set(v___x_1154_, 1, v___f_1149_);
v___x_1155_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1155_, 0, lean_box(0));
lean_closure_set(v___x_1155_, 1, lean_box(0));
lean_closure_set(v___x_1155_, 2, v___x_1148_);
v___x_1156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1154_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
lean_ctor_set(v___x_1156_, 2, v___f_1150_);
lean_ctor_set(v___x_1156_, 3, v___f_1151_);
lean_ctor_set(v___x_1156_, 4, v___f_1152_);
v___x_1157_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1157_, 0, lean_box(0));
lean_closure_set(v___x_1157_, 1, lean_box(0));
lean_closure_set(v___x_1157_, 2, v___x_1148_);
v___x_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1156_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
v___x_1159_ = l_Lean_instInhabitedExpr;
v___x_1160_ = l_instInhabitedOfMonad___redArg(v___x_1158_, v___x_1159_);
v___x_12975__overap_1161_ = lean_panic_fn_borrowed(v___x_1160_, v_msg_1132_);
lean_dec(v___x_1160_);
v___x_1162_ = lean_box(v___y_1134_);
lean_inc_ref(v___y_1135_);
v___x_1163_ = lean_apply_4(v___x_12975__overap_1161_, v___y_1133_, v___x_1162_, v___y_1135_, v___y_1136_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___boxed(lean_object* v_msg_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
uint8_t v___y_13899__boxed_1169_; lean_object* v_res_1170_; 
v___y_13899__boxed_1169_ = lean_unbox(v___y_1166_);
v_res_1170_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(v_msg_1164_, v___y_1165_, v___y_13899__boxed_1169_, v___y_1167_, v___y_1168_);
lean_dec_ref(v___y_1167_);
return v_res_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(lean_object* v_d_1171_, lean_object* v_e_1172_, lean_object* v___y_1173_, uint8_t v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v___y_1178_; lean_object* v___y_1179_; 
if (v___y_1174_ == 0)
{
v___y_1178_ = v___y_1173_;
v___y_1179_ = v___y_1176_;
goto v___jp_1177_;
}
else
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_1172_, v___y_1174_, v___y_1175_, v___y_1176_);
if (lean_ptr_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 1);
lean_inc(v_a_1202_);
lean_dec_ref_known(v___x_1201_, 2);
v___y_1178_ = v___y_1173_;
v___y_1179_ = v_a_1202_;
goto v___jp_1177_;
}
else
{
lean_object* v_a_1203_; lean_object* v_a_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1211_; 
lean_dec_ref(v___y_1173_);
lean_dec_ref(v_e_1172_);
lean_dec(v_d_1171_);
v_a_1203_ = lean_ctor_get(v___x_1201_, 0);
v_a_1204_ = lean_ctor_get(v___x_1201_, 1);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1206_ = v___x_1201_;
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_a_1204_);
lean_inc(v_a_1203_);
lean_dec(v___x_1201_);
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
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_a_1203_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_a_1204_);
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
v___jp_1177_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = l_Lean_Expr_mdata___override(v_d_1171_, v_e_1172_);
v___x_1181_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1180_, v___y_1179_);
if (lean_ptr_tag(v___x_1181_) == 0)
{
lean_object* v_a_1182_; lean_object* v_a_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1191_; 
v_a_1182_ = lean_ctor_get(v___x_1181_, 0);
v_a_1183_ = lean_ctor_get(v___x_1181_, 1);
v_isSharedCheck_1191_ = !lean_is_exclusive(v___x_1181_);
if (v_isSharedCheck_1191_ == 0)
{
v___x_1185_ = v___x_1181_;
v_isShared_1186_ = v_isSharedCheck_1191_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_a_1183_);
lean_inc(v_a_1182_);
lean_dec(v___x_1181_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1191_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v___x_1187_; lean_object* v___x_1189_; 
v___x_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1187_, 0, v_a_1182_);
lean_ctor_set(v___x_1187_, 1, v___y_1178_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 0, v___x_1187_);
v___x_1189_ = v___x_1185_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v___x_1187_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v_a_1183_);
v___x_1189_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
return v___x_1189_;
}
}
}
else
{
lean_object* v_a_1192_; lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
lean_dec_ref(v___y_1178_);
v_a_1192_ = lean_ctor_get(v___x_1181_, 0);
v_a_1193_ = lean_ctor_get(v___x_1181_, 1);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1181_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1181_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_inc(v_a_1192_);
lean_dec(v___x_1181_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1192_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_a_1193_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5___boxed(lean_object* v_d_1212_, lean_object* v_e_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
uint8_t v___y_13970__boxed_1218_; lean_object* v_res_1219_; 
v___y_13970__boxed_1218_ = lean_unbox(v___y_1215_);
v_res_1219_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(v_d_1212_, v_e_1213_, v___y_1214_, v___y_13970__boxed_1218_, v___y_1216_, v___y_1217_);
lean_dec_ref(v___y_1216_);
return v_res_1219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(lean_object* v_x_1220_, uint8_t v_bi_1221_, lean_object* v_t_1222_, lean_object* v_b_1223_, lean_object* v___y_1224_, uint8_t v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_){
_start:
{
lean_object* v___y_1229_; lean_object* v___y_1230_; 
if (v___y_1225_ == 0)
{
v___y_1229_ = v___y_1224_;
v___y_1230_ = v___y_1227_;
goto v___jp_1228_;
}
else
{
lean_object* v___x_1252_; 
v___x_1252_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_1222_, v___y_1225_, v___y_1226_, v___y_1227_);
if (lean_ptr_tag(v___x_1252_) == 0)
{
lean_object* v_a_1253_; lean_object* v___x_1254_; 
v_a_1253_ = lean_ctor_get(v___x_1252_, 1);
lean_inc(v_a_1253_);
lean_dec_ref_known(v___x_1252_, 2);
v___x_1254_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_1223_, v___y_1225_, v___y_1226_, v_a_1253_);
if (lean_ptr_tag(v___x_1254_) == 0)
{
lean_object* v_a_1255_; 
v_a_1255_ = lean_ctor_get(v___x_1254_, 1);
lean_inc(v_a_1255_);
lean_dec_ref_known(v___x_1254_, 2);
v___y_1229_ = v___y_1224_;
v___y_1230_ = v_a_1255_;
goto v___jp_1228_;
}
else
{
lean_object* v_a_1256_; lean_object* v_a_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1264_; 
lean_dec_ref(v___y_1224_);
lean_dec_ref(v_b_1223_);
lean_dec_ref(v_t_1222_);
lean_dec(v_x_1220_);
v_a_1256_ = lean_ctor_get(v___x_1254_, 0);
v_a_1257_ = lean_ctor_get(v___x_1254_, 1);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___x_1254_);
if (v_isSharedCheck_1264_ == 0)
{
v___x_1259_ = v___x_1254_;
v_isShared_1260_ = v_isSharedCheck_1264_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_a_1257_);
lean_inc(v_a_1256_);
lean_dec(v___x_1254_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1264_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1262_; 
if (v_isShared_1260_ == 0)
{
v___x_1262_ = v___x_1259_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_a_1256_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v_a_1257_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
}
}
else
{
lean_object* v_a_1265_; lean_object* v_a_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1273_; 
lean_dec_ref(v___y_1224_);
lean_dec_ref(v_b_1223_);
lean_dec_ref(v_t_1222_);
lean_dec(v_x_1220_);
v_a_1265_ = lean_ctor_get(v___x_1252_, 0);
v_a_1266_ = lean_ctor_get(v___x_1252_, 1);
v_isSharedCheck_1273_ = !lean_is_exclusive(v___x_1252_);
if (v_isSharedCheck_1273_ == 0)
{
v___x_1268_ = v___x_1252_;
v_isShared_1269_ = v_isSharedCheck_1273_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_a_1266_);
lean_inc(v_a_1265_);
lean_dec(v___x_1252_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1273_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1271_; 
if (v_isShared_1269_ == 0)
{
v___x_1271_ = v___x_1268_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_a_1265_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v_a_1266_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
}
}
v___jp_1228_:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1231_ = l_Lean_Expr_forallE___override(v_x_1220_, v_t_1222_, v_b_1223_, v_bi_1221_);
v___x_1232_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1231_, v___y_1230_);
if (lean_ptr_tag(v___x_1232_) == 0)
{
lean_object* v_a_1233_; lean_object* v_a_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1242_; 
v_a_1233_ = lean_ctor_get(v___x_1232_, 0);
v_a_1234_ = lean_ctor_get(v___x_1232_, 1);
v_isSharedCheck_1242_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1236_ = v___x_1232_;
v_isShared_1237_ = v_isSharedCheck_1242_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_a_1234_);
lean_inc(v_a_1233_);
lean_dec(v___x_1232_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1242_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1238_; lean_object* v___x_1240_; 
v___x_1238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1238_, 0, v_a_1233_);
lean_ctor_set(v___x_1238_, 1, v___y_1229_);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 0, v___x_1238_);
v___x_1240_ = v___x_1236_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v___x_1238_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v_a_1234_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
return v___x_1240_;
}
}
}
else
{
lean_object* v_a_1243_; lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1251_; 
lean_dec_ref(v___y_1229_);
v_a_1243_ = lean_ctor_get(v___x_1232_, 0);
v_a_1244_ = lean_ctor_get(v___x_1232_, 1);
v_isSharedCheck_1251_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1246_ = v___x_1232_;
v_isShared_1247_ = v_isSharedCheck_1251_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_inc(v_a_1243_);
lean_dec(v___x_1232_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1251_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
if (v_isShared_1247_ == 0)
{
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_a_1243_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v_a_1244_);
v___x_1249_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
return v___x_1249_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3___boxed(lean_object* v_x_1274_, lean_object* v_bi_1275_, lean_object* v_t_1276_, lean_object* v_b_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
uint8_t v_bi_boxed_1282_; uint8_t v___y_14053__boxed_1283_; lean_object* v_res_1284_; 
v_bi_boxed_1282_ = lean_unbox(v_bi_1275_);
v___y_14053__boxed_1283_ = lean_unbox(v___y_1279_);
v_res_1284_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_x_1274_, v_bi_boxed_1282_, v_t_1276_, v_b_1277_, v___y_1278_, v___y_14053__boxed_1283_, v___y_1280_, v___y_1281_);
lean_dec_ref(v___y_1280_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(lean_object* v_a_1285_, lean_object* v_x_1286_){
_start:
{
if (!lean_is_scalar(v_x_1286_))
{
lean_object* v_key_1288_; lean_object* v_value_1289_; lean_object* v_tail_1290_; lean_object* v_fst_1291_; lean_object* v_snd_1292_; lean_object* v_fst_1293_; lean_object* v_snd_1294_; size_t v___x_1295_; size_t v___x_1296_; uint8_t v___x_1297_; 
v_key_1288_ = lean_ctor_get(v_x_1286_, 0);
v_value_1289_ = lean_ctor_get(v_x_1286_, 1);
v_tail_1290_ = lean_ctor_get(v_x_1286_, 2);
v_fst_1291_ = lean_ctor_get(v_key_1288_, 0);
v_snd_1292_ = lean_ctor_get(v_key_1288_, 1);
v_fst_1293_ = lean_ctor_get(v_a_1285_, 0);
v_snd_1294_ = lean_ctor_get(v_a_1285_, 1);
v___x_1295_ = lean_ptr_addr(v_fst_1291_);
v___x_1296_ = lean_ptr_addr(v_fst_1293_);
v___x_1297_ = lean_usize_dec_eq(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
v_x_1286_ = v_tail_1290_;
goto _start;
}
else
{
uint8_t v___x_1299_; 
v___x_1299_ = lean_nat_dec_eq(v_snd_1292_, v_snd_1294_);
if (v___x_1299_ == 0)
{
v_x_1286_ = v_tail_1290_;
goto _start;
}
else
{
lean_object* v___x_1301_; 
lean_inc(v_value_1289_);
v___x_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1301_, 0, v_value_1289_);
return v___x_1301_;
}
}
}
else
{
lean_object* v___x_1287_; 
v___x_1287_ = lean_box(0);
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg___boxed(lean_object* v_a_1302_, lean_object* v_x_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1302_, v_x_1303_);
lean_dec(v_x_1303_);
lean_dec_ref(v_a_1302_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(lean_object* v_m_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v_buckets_1307_; lean_object* v_fst_1308_; lean_object* v_snd_1309_; lean_object* v___x_1310_; size_t v___x_1311_; size_t v___x_1312_; size_t v___x_1313_; uint64_t v___x_1314_; uint64_t v___x_1315_; uint64_t v___x_1316_; uint64_t v___x_1317_; uint64_t v___x_1318_; uint64_t v_fold_1319_; uint64_t v___x_1320_; uint64_t v___x_1321_; uint64_t v___x_1322_; size_t v___x_1323_; size_t v___x_1324_; size_t v___x_1325_; size_t v___x_1326_; size_t v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v_buckets_1307_ = lean_ctor_get(v_m_1305_, 1);
v_fst_1308_ = lean_ctor_get(v_a_1306_, 0);
v_snd_1309_ = lean_ctor_get(v_a_1306_, 1);
v___x_1310_ = lean_array_get_size(v_buckets_1307_);
v___x_1311_ = lean_ptr_addr(v_fst_1308_);
v___x_1312_ = ((size_t)3ULL);
v___x_1313_ = lean_usize_shift_right(v___x_1311_, v___x_1312_);
v___x_1314_ = lean_usize_to_uint64(v___x_1313_);
v___x_1315_ = lean_uint64_of_nat(v_snd_1309_);
v___x_1316_ = lean_uint64_mix_hash(v___x_1314_, v___x_1315_);
v___x_1317_ = 32ULL;
v___x_1318_ = lean_uint64_shift_right(v___x_1316_, v___x_1317_);
v_fold_1319_ = lean_uint64_xor(v___x_1316_, v___x_1318_);
v___x_1320_ = 16ULL;
v___x_1321_ = lean_uint64_shift_right(v_fold_1319_, v___x_1320_);
v___x_1322_ = lean_uint64_xor(v_fold_1319_, v___x_1321_);
v___x_1323_ = lean_uint64_to_usize(v___x_1322_);
v___x_1324_ = lean_usize_of_nat(v___x_1310_);
v___x_1325_ = ((size_t)1ULL);
v___x_1326_ = lean_usize_sub(v___x_1324_, v___x_1325_);
v___x_1327_ = lean_usize_land(v___x_1323_, v___x_1326_);
v___x_1328_ = lean_array_uget_borrowed(v_buckets_1307_, v___x_1327_);
v___x_1329_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1306_, v___x_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_1330_, lean_object* v_a_1331_){
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_m_1330_, v_a_1331_);
lean_dec_ref(v_a_1331_);
lean_dec_ref(v_m_1330_);
return v_res_1332_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1336_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2));
v___x_1337_ = lean_unsigned_to_nat(67u);
v___x_1338_ = lean_unsigned_to_nat(35u);
v___x_1339_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__1));
v___x_1340_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__0));
v___x_1341_ = l_mkPanicMessageWithDecl(v___x_1340_, v___x_1339_, v___x_1338_, v___x_1337_, v___x_1336_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(lean_object* v_n_1342_, lean_object* v_xs_1343_, lean_object* v_e_1344_, lean_object* v_offset_1345_, lean_object* v_a_1346_, uint8_t v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
switch(lean_ptr_tag(v_e_1344_))
{
case 5:
{
lean_object* v_fn_1350_; lean_object* v_arg_1351_; lean_object* v___x_1352_; 
v_fn_1350_ = lean_ctor_get(v_e_1344_, 0);
v_arg_1351_ = lean_ctor_get(v_e_1344_, 1);
lean_inc(v_offset_1345_);
lean_inc_ref(v_fn_1350_);
v___x_1352_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_fn_1350_, v_offset_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_ptr_tag(v___x_1352_) == 0)
{
lean_object* v_a_1353_; lean_object* v_a_1354_; lean_object* v_fst_1355_; lean_object* v_snd_1356_; lean_object* v___x_1357_; 
v_a_1353_ = lean_ctor_get(v___x_1352_, 0);
lean_inc(v_a_1353_);
v_a_1354_ = lean_ctor_get(v___x_1352_, 1);
lean_inc(v_a_1354_);
lean_dec_ref_known(v___x_1352_, 2);
v_fst_1355_ = lean_ctor_get(v_a_1353_, 0);
lean_inc(v_fst_1355_);
v_snd_1356_ = lean_ctor_get(v_a_1353_, 1);
lean_inc(v_snd_1356_);
lean_dec(v_a_1353_);
lean_inc_ref(v_arg_1351_);
v___x_1357_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_arg_1351_, v_offset_1345_, v_snd_1356_, v_a_1347_, v_a_1348_, v_a_1354_);
if (lean_ptr_tag(v___x_1357_) == 0)
{
lean_object* v_a_1358_; lean_object* v_a_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1383_; 
v_a_1358_ = lean_ctor_get(v___x_1357_, 0);
v_a_1359_ = lean_ctor_get(v___x_1357_, 1);
v_isSharedCheck_1383_ = !lean_is_exclusive(v___x_1357_);
if (v_isSharedCheck_1383_ == 0)
{
v___x_1361_ = v___x_1357_;
v_isShared_1362_ = v_isSharedCheck_1383_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_a_1359_);
lean_inc(v_a_1358_);
lean_dec(v___x_1357_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1383_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v_fst_1363_; lean_object* v_snd_1364_; lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1382_; 
v_fst_1363_ = lean_ctor_get(v_a_1358_, 0);
v_snd_1364_ = lean_ctor_get(v_a_1358_, 1);
v_isSharedCheck_1382_ = !lean_is_exclusive(v_a_1358_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1366_ = v_a_1358_;
v_isShared_1367_ = v_isSharedCheck_1382_;
goto v_resetjp_1365_;
}
else
{
lean_inc(v_snd_1364_);
lean_inc(v_fst_1363_);
lean_dec(v_a_1358_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1382_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
size_t v___x_1368_; size_t v___x_1369_; uint8_t v___x_1370_; 
v___x_1368_ = lean_ptr_addr(v_fn_1350_);
v___x_1369_ = lean_ptr_addr(v_fst_1355_);
v___x_1370_ = lean_usize_dec_eq(v___x_1368_, v___x_1369_);
if (v___x_1370_ == 0)
{
lean_object* v___x_1371_; 
lean_del_object(v___x_1366_);
lean_del_object(v___x_1361_);
lean_dec_ref_known(v_e_1344_, 2);
v___x_1371_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_1355_, v_fst_1363_, v_snd_1364_, v_a_1347_, v_a_1348_, v_a_1359_);
return v___x_1371_;
}
else
{
size_t v___x_1372_; size_t v___x_1373_; uint8_t v___x_1374_; 
v___x_1372_ = lean_ptr_addr(v_arg_1351_);
v___x_1373_ = lean_ptr_addr(v_fst_1363_);
v___x_1374_ = lean_usize_dec_eq(v___x_1372_, v___x_1373_);
if (v___x_1374_ == 0)
{
lean_object* v___x_1375_; 
lean_del_object(v___x_1366_);
lean_del_object(v___x_1361_);
lean_dec_ref_known(v_e_1344_, 2);
v___x_1375_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_1355_, v_fst_1363_, v_snd_1364_, v_a_1347_, v_a_1348_, v_a_1359_);
return v___x_1375_;
}
else
{
lean_object* v___x_1377_; 
lean_dec(v_fst_1363_);
lean_dec(v_fst_1355_);
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 0, v_e_1344_);
v___x_1377_ = v___x_1366_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v_e_1344_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_snd_1364_);
v___x_1377_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
lean_object* v___x_1379_; 
if (v_isShared_1362_ == 0)
{
lean_ctor_set(v___x_1361_, 0, v___x_1377_);
v___x_1379_ = v___x_1361_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1380_; 
v_reuseFailAlloc_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1380_, 0, v___x_1377_);
lean_ctor_set(v_reuseFailAlloc_1380_, 1, v_a_1359_);
v___x_1379_ = v_reuseFailAlloc_1380_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
return v___x_1379_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1355_);
lean_dec_ref_known(v_e_1344_, 2);
return v___x_1357_;
}
}
else
{
lean_dec_ref_known(v_e_1344_, 2);
lean_dec(v_offset_1345_);
return v___x_1352_;
}
}
case 6:
{
lean_object* v_binderName_1384_; lean_object* v_binderType_1385_; lean_object* v_body_1386_; uint8_t v_binderInfo_1387_; lean_object* v___x_1388_; 
v_binderName_1384_ = lean_ctor_get(v_e_1344_, 0);
v_binderType_1385_ = lean_ctor_get(v_e_1344_, 1);
v_body_1386_ = lean_ctor_get(v_e_1344_, 2);
v_binderInfo_1387_ = lean_ctor_get_uint8(v_e_1344_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1345_);
lean_inc_ref(v_binderType_1385_);
v___x_1388_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_binderType_1385_, v_offset_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_ptr_tag(v___x_1388_) == 0)
{
lean_object* v_a_1389_; lean_object* v_a_1390_; lean_object* v_fst_1391_; lean_object* v_snd_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; 
v_a_1389_ = lean_ctor_get(v___x_1388_, 0);
lean_inc(v_a_1389_);
v_a_1390_ = lean_ctor_get(v___x_1388_, 1);
lean_inc(v_a_1390_);
lean_dec_ref_known(v___x_1388_, 2);
v_fst_1391_ = lean_ctor_get(v_a_1389_, 0);
lean_inc(v_fst_1391_);
v_snd_1392_ = lean_ctor_get(v_a_1389_, 1);
lean_inc(v_snd_1392_);
lean_dec(v_a_1389_);
v___x_1393_ = lean_unsigned_to_nat(1u);
v___x_1394_ = lean_nat_add(v_offset_1345_, v___x_1393_);
lean_dec(v_offset_1345_);
lean_inc_ref(v_body_1386_);
v___x_1395_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_body_1386_, v___x_1394_, v_snd_1392_, v_a_1347_, v_a_1348_, v_a_1390_);
if (lean_ptr_tag(v___x_1395_) == 0)
{
lean_object* v_a_1396_; lean_object* v_a_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1421_; 
v_a_1396_ = lean_ctor_get(v___x_1395_, 0);
v_a_1397_ = lean_ctor_get(v___x_1395_, 1);
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1395_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1399_ = v___x_1395_;
v_isShared_1400_ = v_isSharedCheck_1421_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_a_1397_);
lean_inc(v_a_1396_);
lean_dec(v___x_1395_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1421_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_fst_1401_; lean_object* v_snd_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1420_; 
v_fst_1401_ = lean_ctor_get(v_a_1396_, 0);
v_snd_1402_ = lean_ctor_get(v_a_1396_, 1);
v_isSharedCheck_1420_ = !lean_is_exclusive(v_a_1396_);
if (v_isSharedCheck_1420_ == 0)
{
v___x_1404_ = v_a_1396_;
v_isShared_1405_ = v_isSharedCheck_1420_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_snd_1402_);
lean_inc(v_fst_1401_);
lean_dec(v_a_1396_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1420_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
size_t v___x_1406_; size_t v___x_1407_; uint8_t v___x_1408_; 
v___x_1406_ = lean_ptr_addr(v_binderType_1385_);
v___x_1407_ = lean_ptr_addr(v_fst_1391_);
v___x_1408_ = lean_usize_dec_eq(v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
lean_object* v___x_1409_; 
lean_inc(v_binderName_1384_);
lean_del_object(v___x_1404_);
lean_del_object(v___x_1399_);
lean_dec_ref_known(v_e_1344_, 3);
v___x_1409_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_1384_, v_binderInfo_1387_, v_fst_1391_, v_fst_1401_, v_snd_1402_, v_a_1347_, v_a_1348_, v_a_1397_);
return v___x_1409_;
}
else
{
size_t v___x_1410_; size_t v___x_1411_; uint8_t v___x_1412_; 
v___x_1410_ = lean_ptr_addr(v_body_1386_);
v___x_1411_ = lean_ptr_addr(v_fst_1401_);
v___x_1412_ = lean_usize_dec_eq(v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; 
lean_inc(v_binderName_1384_);
lean_del_object(v___x_1404_);
lean_del_object(v___x_1399_);
lean_dec_ref_known(v_e_1344_, 3);
v___x_1413_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_1384_, v_binderInfo_1387_, v_fst_1391_, v_fst_1401_, v_snd_1402_, v_a_1347_, v_a_1348_, v_a_1397_);
return v___x_1413_;
}
else
{
lean_object* v___x_1415_; 
lean_dec(v_fst_1401_);
lean_dec(v_fst_1391_);
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 0, v_e_1344_);
v___x_1415_ = v___x_1404_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_e_1344_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_snd_1402_);
v___x_1415_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
lean_object* v___x_1417_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v___x_1415_);
v___x_1417_ = v___x_1399_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v___x_1415_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v_a_1397_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1391_);
lean_dec_ref_known(v_e_1344_, 3);
return v___x_1395_;
}
}
else
{
lean_dec_ref_known(v_e_1344_, 3);
lean_dec(v_offset_1345_);
return v___x_1388_;
}
}
case 7:
{
lean_object* v_binderName_1422_; lean_object* v_binderType_1423_; lean_object* v_body_1424_; uint8_t v_binderInfo_1425_; lean_object* v___x_1426_; 
v_binderName_1422_ = lean_ctor_get(v_e_1344_, 0);
v_binderType_1423_ = lean_ctor_get(v_e_1344_, 1);
v_body_1424_ = lean_ctor_get(v_e_1344_, 2);
v_binderInfo_1425_ = lean_ctor_get_uint8(v_e_1344_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1345_);
lean_inc_ref(v_binderType_1423_);
v___x_1426_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_binderType_1423_, v_offset_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_ptr_tag(v___x_1426_) == 0)
{
lean_object* v_a_1427_; lean_object* v_a_1428_; lean_object* v_fst_1429_; lean_object* v_snd_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v_a_1427_ = lean_ctor_get(v___x_1426_, 0);
lean_inc(v_a_1427_);
v_a_1428_ = lean_ctor_get(v___x_1426_, 1);
lean_inc(v_a_1428_);
lean_dec_ref_known(v___x_1426_, 2);
v_fst_1429_ = lean_ctor_get(v_a_1427_, 0);
lean_inc(v_fst_1429_);
v_snd_1430_ = lean_ctor_get(v_a_1427_, 1);
lean_inc(v_snd_1430_);
lean_dec(v_a_1427_);
v___x_1431_ = lean_unsigned_to_nat(1u);
v___x_1432_ = lean_nat_add(v_offset_1345_, v___x_1431_);
lean_dec(v_offset_1345_);
lean_inc_ref(v_body_1424_);
v___x_1433_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_body_1424_, v___x_1432_, v_snd_1430_, v_a_1347_, v_a_1348_, v_a_1428_);
if (lean_ptr_tag(v___x_1433_) == 0)
{
lean_object* v_a_1434_; lean_object* v_a_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1459_; 
v_a_1434_ = lean_ctor_get(v___x_1433_, 0);
v_a_1435_ = lean_ctor_get(v___x_1433_, 1);
v_isSharedCheck_1459_ = !lean_is_exclusive(v___x_1433_);
if (v_isSharedCheck_1459_ == 0)
{
v___x_1437_ = v___x_1433_;
v_isShared_1438_ = v_isSharedCheck_1459_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_a_1435_);
lean_inc(v_a_1434_);
lean_dec(v___x_1433_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1459_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v_fst_1439_; lean_object* v_snd_1440_; lean_object* v___x_1442_; uint8_t v_isShared_1443_; uint8_t v_isSharedCheck_1458_; 
v_fst_1439_ = lean_ctor_get(v_a_1434_, 0);
v_snd_1440_ = lean_ctor_get(v_a_1434_, 1);
v_isSharedCheck_1458_ = !lean_is_exclusive(v_a_1434_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1442_ = v_a_1434_;
v_isShared_1443_ = v_isSharedCheck_1458_;
goto v_resetjp_1441_;
}
else
{
lean_inc(v_snd_1440_);
lean_inc(v_fst_1439_);
lean_dec(v_a_1434_);
v___x_1442_ = lean_box(0);
v_isShared_1443_ = v_isSharedCheck_1458_;
goto v_resetjp_1441_;
}
v_resetjp_1441_:
{
size_t v___x_1444_; size_t v___x_1445_; uint8_t v___x_1446_; 
v___x_1444_ = lean_ptr_addr(v_binderType_1423_);
v___x_1445_ = lean_ptr_addr(v_fst_1429_);
v___x_1446_ = lean_usize_dec_eq(v___x_1444_, v___x_1445_);
if (v___x_1446_ == 0)
{
lean_object* v___x_1447_; 
lean_inc(v_binderName_1422_);
lean_del_object(v___x_1442_);
lean_del_object(v___x_1437_);
lean_dec_ref_known(v_e_1344_, 3);
v___x_1447_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_1422_, v_binderInfo_1425_, v_fst_1429_, v_fst_1439_, v_snd_1440_, v_a_1347_, v_a_1348_, v_a_1435_);
return v___x_1447_;
}
else
{
size_t v___x_1448_; size_t v___x_1449_; uint8_t v___x_1450_; 
v___x_1448_ = lean_ptr_addr(v_body_1424_);
v___x_1449_ = lean_ptr_addr(v_fst_1439_);
v___x_1450_ = lean_usize_dec_eq(v___x_1448_, v___x_1449_);
if (v___x_1450_ == 0)
{
lean_object* v___x_1451_; 
lean_inc(v_binderName_1422_);
lean_del_object(v___x_1442_);
lean_del_object(v___x_1437_);
lean_dec_ref_known(v_e_1344_, 3);
v___x_1451_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_1422_, v_binderInfo_1425_, v_fst_1429_, v_fst_1439_, v_snd_1440_, v_a_1347_, v_a_1348_, v_a_1435_);
return v___x_1451_;
}
else
{
lean_object* v___x_1453_; 
lean_dec(v_fst_1439_);
lean_dec(v_fst_1429_);
if (v_isShared_1443_ == 0)
{
lean_ctor_set(v___x_1442_, 0, v_e_1344_);
v___x_1453_ = v___x_1442_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v_e_1344_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v_snd_1440_);
v___x_1453_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1455_; 
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 0, v___x_1453_);
v___x_1455_ = v___x_1437_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1453_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_a_1435_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1429_);
lean_dec_ref_known(v_e_1344_, 3);
return v___x_1433_;
}
}
else
{
lean_dec_ref_known(v_e_1344_, 3);
lean_dec(v_offset_1345_);
return v___x_1426_;
}
}
case 8:
{
lean_object* v_declName_1460_; lean_object* v_type_1461_; lean_object* v_value_1462_; lean_object* v_body_1463_; uint8_t v_nondep_1464_; lean_object* v___x_1465_; 
v_declName_1460_ = lean_ctor_get(v_e_1344_, 0);
v_type_1461_ = lean_ctor_get(v_e_1344_, 1);
v_value_1462_ = lean_ctor_get(v_e_1344_, 2);
v_body_1463_ = lean_ctor_get(v_e_1344_, 3);
v_nondep_1464_ = lean_ctor_get_uint8(v_e_1344_, sizeof(void*)*4 + 8);
lean_inc(v_offset_1345_);
lean_inc_ref(v_type_1461_);
v___x_1465_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_type_1461_, v_offset_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_ptr_tag(v___x_1465_) == 0)
{
lean_object* v_a_1466_; lean_object* v_a_1467_; lean_object* v_fst_1468_; lean_object* v_snd_1469_; lean_object* v___x_1470_; 
v_a_1466_ = lean_ctor_get(v___x_1465_, 0);
lean_inc(v_a_1466_);
v_a_1467_ = lean_ctor_get(v___x_1465_, 1);
lean_inc(v_a_1467_);
lean_dec_ref_known(v___x_1465_, 2);
v_fst_1468_ = lean_ctor_get(v_a_1466_, 0);
lean_inc(v_fst_1468_);
v_snd_1469_ = lean_ctor_get(v_a_1466_, 1);
lean_inc(v_snd_1469_);
lean_dec(v_a_1466_);
lean_inc(v_offset_1345_);
lean_inc_ref(v_value_1462_);
v___x_1470_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_value_1462_, v_offset_1345_, v_snd_1469_, v_a_1347_, v_a_1348_, v_a_1467_);
if (lean_ptr_tag(v___x_1470_) == 0)
{
lean_object* v_a_1471_; lean_object* v_a_1472_; lean_object* v_fst_1473_; lean_object* v_snd_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; 
v_a_1471_ = lean_ctor_get(v___x_1470_, 0);
lean_inc(v_a_1471_);
v_a_1472_ = lean_ctor_get(v___x_1470_, 1);
lean_inc(v_a_1472_);
lean_dec_ref_known(v___x_1470_, 2);
v_fst_1473_ = lean_ctor_get(v_a_1471_, 0);
lean_inc(v_fst_1473_);
v_snd_1474_ = lean_ctor_get(v_a_1471_, 1);
lean_inc(v_snd_1474_);
lean_dec(v_a_1471_);
v___x_1475_ = lean_unsigned_to_nat(1u);
v___x_1476_ = lean_nat_add(v_offset_1345_, v___x_1475_);
lean_dec(v_offset_1345_);
lean_inc_ref(v_body_1463_);
v___x_1477_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_body_1463_, v___x_1476_, v_snd_1474_, v_a_1347_, v_a_1348_, v_a_1472_);
if (lean_ptr_tag(v___x_1477_) == 0)
{
lean_object* v_a_1478_; lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1507_; 
v_a_1478_ = lean_ctor_get(v___x_1477_, 0);
v_a_1479_ = lean_ctor_get(v___x_1477_, 1);
v_isSharedCheck_1507_ = !lean_is_exclusive(v___x_1477_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1481_ = v___x_1477_;
v_isShared_1482_ = v_isSharedCheck_1507_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_inc(v_a_1478_);
lean_dec(v___x_1477_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1507_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v_fst_1483_; lean_object* v_snd_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1506_; 
v_fst_1483_ = lean_ctor_get(v_a_1478_, 0);
v_snd_1484_ = lean_ctor_get(v_a_1478_, 1);
v_isSharedCheck_1506_ = !lean_is_exclusive(v_a_1478_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1486_ = v_a_1478_;
v_isShared_1487_ = v_isSharedCheck_1506_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_snd_1484_);
lean_inc(v_fst_1483_);
lean_dec(v_a_1478_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1506_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
size_t v___x_1488_; size_t v___x_1489_; uint8_t v___x_1490_; 
v___x_1488_ = lean_ptr_addr(v_type_1461_);
v___x_1489_ = lean_ptr_addr(v_fst_1468_);
v___x_1490_ = lean_usize_dec_eq(v___x_1488_, v___x_1489_);
if (v___x_1490_ == 0)
{
lean_object* v___x_1491_; 
lean_inc(v_declName_1460_);
lean_del_object(v___x_1486_);
lean_del_object(v___x_1481_);
lean_dec_ref_known(v_e_1344_, 4);
v___x_1491_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_1460_, v_fst_1468_, v_fst_1473_, v_fst_1483_, v_nondep_1464_, v_snd_1484_, v_a_1347_, v_a_1348_, v_a_1479_);
return v___x_1491_;
}
else
{
size_t v___x_1492_; size_t v___x_1493_; uint8_t v___x_1494_; 
v___x_1492_ = lean_ptr_addr(v_value_1462_);
v___x_1493_ = lean_ptr_addr(v_fst_1473_);
v___x_1494_ = lean_usize_dec_eq(v___x_1492_, v___x_1493_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; 
lean_inc(v_declName_1460_);
lean_del_object(v___x_1486_);
lean_del_object(v___x_1481_);
lean_dec_ref_known(v_e_1344_, 4);
v___x_1495_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_1460_, v_fst_1468_, v_fst_1473_, v_fst_1483_, v_nondep_1464_, v_snd_1484_, v_a_1347_, v_a_1348_, v_a_1479_);
return v___x_1495_;
}
else
{
size_t v___x_1496_; size_t v___x_1497_; uint8_t v___x_1498_; 
v___x_1496_ = lean_ptr_addr(v_body_1463_);
v___x_1497_ = lean_ptr_addr(v_fst_1483_);
v___x_1498_ = lean_usize_dec_eq(v___x_1496_, v___x_1497_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; 
lean_inc(v_declName_1460_);
lean_del_object(v___x_1486_);
lean_del_object(v___x_1481_);
lean_dec_ref_known(v_e_1344_, 4);
v___x_1499_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_1460_, v_fst_1468_, v_fst_1473_, v_fst_1483_, v_nondep_1464_, v_snd_1484_, v_a_1347_, v_a_1348_, v_a_1479_);
return v___x_1499_;
}
else
{
lean_object* v___x_1501_; 
lean_dec(v_fst_1483_);
lean_dec(v_fst_1473_);
lean_dec(v_fst_1468_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v_e_1344_);
v___x_1501_ = v___x_1486_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_e_1344_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v_snd_1484_);
v___x_1501_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
lean_object* v___x_1503_; 
if (v_isShared_1482_ == 0)
{
lean_ctor_set(v___x_1481_, 0, v___x_1501_);
v___x_1503_ = v___x_1481_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v___x_1501_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_a_1479_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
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
lean_dec(v_fst_1473_);
lean_dec(v_fst_1468_);
lean_dec_ref_known(v_e_1344_, 4);
return v___x_1477_;
}
}
else
{
lean_dec(v_fst_1468_);
lean_dec_ref_known(v_e_1344_, 4);
lean_dec(v_offset_1345_);
return v___x_1470_;
}
}
else
{
lean_dec_ref_known(v_e_1344_, 4);
lean_dec(v_offset_1345_);
return v___x_1465_;
}
}
case 10:
{
lean_object* v_data_1508_; lean_object* v_expr_1509_; lean_object* v___x_1510_; 
v_data_1508_ = lean_ctor_get(v_e_1344_, 0);
v_expr_1509_ = lean_ctor_get(v_e_1344_, 1);
lean_inc_ref(v_expr_1509_);
v___x_1510_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_expr_1509_, v_offset_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_ptr_tag(v___x_1510_) == 0)
{
lean_object* v_a_1511_; lean_object* v_a_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1532_; 
v_a_1511_ = lean_ctor_get(v___x_1510_, 0);
v_a_1512_ = lean_ctor_get(v___x_1510_, 1);
v_isSharedCheck_1532_ = !lean_is_exclusive(v___x_1510_);
if (v_isSharedCheck_1532_ == 0)
{
v___x_1514_ = v___x_1510_;
v_isShared_1515_ = v_isSharedCheck_1532_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_a_1512_);
lean_inc(v_a_1511_);
lean_dec(v___x_1510_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1532_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v_fst_1516_; lean_object* v_snd_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1531_; 
v_fst_1516_ = lean_ctor_get(v_a_1511_, 0);
v_snd_1517_ = lean_ctor_get(v_a_1511_, 1);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_a_1511_);
if (v_isSharedCheck_1531_ == 0)
{
v___x_1519_ = v_a_1511_;
v_isShared_1520_ = v_isSharedCheck_1531_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_snd_1517_);
lean_inc(v_fst_1516_);
lean_dec(v_a_1511_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1531_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
size_t v___x_1521_; size_t v___x_1522_; uint8_t v___x_1523_; 
v___x_1521_ = lean_ptr_addr(v_expr_1509_);
v___x_1522_ = lean_ptr_addr(v_fst_1516_);
v___x_1523_ = lean_usize_dec_eq(v___x_1521_, v___x_1522_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; 
lean_inc(v_data_1508_);
lean_del_object(v___x_1519_);
lean_del_object(v___x_1514_);
lean_dec_ref_known(v_e_1344_, 2);
v___x_1524_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(v_data_1508_, v_fst_1516_, v_snd_1517_, v_a_1347_, v_a_1348_, v_a_1512_);
return v___x_1524_;
}
else
{
lean_object* v___x_1526_; 
lean_dec(v_fst_1516_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 0, v_e_1344_);
v___x_1526_ = v___x_1519_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v_e_1344_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v_snd_1517_);
v___x_1526_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
lean_object* v___x_1528_; 
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 0, v___x_1526_);
v___x_1528_ = v___x_1514_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v___x_1526_);
lean_ctor_set(v_reuseFailAlloc_1529_, 1, v_a_1512_);
v___x_1528_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
return v___x_1528_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1344_, 2);
return v___x_1510_;
}
}
case 11:
{
lean_object* v_typeName_1533_; lean_object* v_idx_1534_; lean_object* v_struct_1535_; lean_object* v___x_1536_; 
v_typeName_1533_ = lean_ctor_get(v_e_1344_, 0);
v_idx_1534_ = lean_ctor_get(v_e_1344_, 1);
v_struct_1535_ = lean_ctor_get(v_e_1344_, 2);
lean_inc_ref(v_struct_1535_);
v___x_1536_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1342_, v_xs_1343_, v_struct_1535_, v_offset_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_ptr_tag(v___x_1536_) == 0)
{
lean_object* v_a_1537_; lean_object* v_a_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1558_; 
v_a_1537_ = lean_ctor_get(v___x_1536_, 0);
v_a_1538_ = lean_ctor_get(v___x_1536_, 1);
v_isSharedCheck_1558_ = !lean_is_exclusive(v___x_1536_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1540_ = v___x_1536_;
v_isShared_1541_ = v_isSharedCheck_1558_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_a_1538_);
lean_inc(v_a_1537_);
lean_dec(v___x_1536_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1558_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v_fst_1542_; lean_object* v_snd_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1557_; 
v_fst_1542_ = lean_ctor_get(v_a_1537_, 0);
v_snd_1543_ = lean_ctor_get(v_a_1537_, 1);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_a_1537_);
if (v_isSharedCheck_1557_ == 0)
{
v___x_1545_ = v_a_1537_;
v_isShared_1546_ = v_isSharedCheck_1557_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_snd_1543_);
lean_inc(v_fst_1542_);
lean_dec(v_a_1537_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1557_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
size_t v___x_1547_; size_t v___x_1548_; uint8_t v___x_1549_; 
v___x_1547_ = lean_ptr_addr(v_struct_1535_);
v___x_1548_ = lean_ptr_addr(v_fst_1542_);
v___x_1549_ = lean_usize_dec_eq(v___x_1547_, v___x_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; 
lean_inc(v_idx_1534_);
lean_inc(v_typeName_1533_);
lean_del_object(v___x_1545_);
lean_del_object(v___x_1540_);
lean_dec_ref_known(v_e_1344_, 3);
v___x_1550_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(v_typeName_1533_, v_idx_1534_, v_fst_1542_, v_snd_1543_, v_a_1347_, v_a_1348_, v_a_1538_);
return v___x_1550_;
}
else
{
lean_object* v___x_1552_; 
lean_dec(v_fst_1542_);
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 0, v_e_1344_);
v___x_1552_ = v___x_1545_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_e_1344_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_snd_1543_);
v___x_1552_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1554_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 0, v___x_1552_);
v___x_1554_ = v___x_1540_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1552_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_a_1538_);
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
}
else
{
lean_dec_ref_known(v_e_1344_, 3);
return v___x_1536_;
}
}
default: 
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
lean_dec(v_offset_1345_);
lean_dec_ref(v_e_1344_);
v___x_1559_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3);
v___x_1560_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(v___x_1559_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1560_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(lean_object* v_n_1561_, lean_object* v_xs_1562_, lean_object* v_e_1563_, lean_object* v_offset_1564_, lean_object* v_a_1565_, uint8_t v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_){
_start:
{
lean_object* v_key_1569_; lean_object* v___x_1570_; 
lean_inc(v_offset_1564_);
lean_inc_ref(v_e_1563_);
v_key_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1569_, 0, v_e_1563_);
lean_ctor_set(v_key_1569_, 1, v_offset_1564_);
v___x_1570_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_a_1565_, v_key_1569_);
if (lean_obj_tag(v___x_1570_) == 1)
{
lean_object* v_val_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
lean_dec_ref_known(v_key_1569_, 2);
lean_dec(v_offset_1564_);
lean_dec_ref(v_e_1563_);
v_val_1571_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_val_1571_);
lean_dec_ref_known(v___x_1570_, 1);
v___x_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1572_, 0, v_val_1571_);
lean_ctor_set(v___x_1572_, 1, v_a_1565_);
v___x_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1572_);
lean_ctor_set(v___x_1573_, 1, v_a_1568_);
return v___x_1573_;
}
else
{
lean_dec(v___x_1570_);
switch(lean_ptr_tag(v_e_1563_))
{
case 0:
{
lean_object* v_deBruijnIndex_1574_; uint8_t v___x_1575_; 
v_deBruijnIndex_1574_ = lean_ctor_get(v_e_1563_, 0);
v___x_1575_ = lean_nat_dec_le(v_offset_1564_, v_deBruijnIndex_1574_);
if (v___x_1575_ == 0)
{
lean_object* v___x_1576_; 
lean_dec(v_offset_1564_);
v___x_1576_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1576_;
}
else
{
lean_object* v_size_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
lean_inc(v_deBruijnIndex_1574_);
lean_dec_ref_known(v_e_1563_, 1);
v_size_1577_ = lean_ctor_get(v_xs_1562_, 2);
v___x_1578_ = l_Lean_instInhabitedExpr;
v___x_1579_ = lean_nat_sub(v_deBruijnIndex_1574_, v_offset_1564_);
lean_dec(v_offset_1564_);
lean_dec(v_deBruijnIndex_1574_);
v___x_1580_ = lean_nat_sub(v_n_1561_, v___x_1579_);
lean_dec(v___x_1579_);
v___x_1581_ = lean_unsigned_to_nat(1u);
v___x_1582_ = lean_nat_sub(v___x_1580_, v___x_1581_);
lean_dec(v___x_1580_);
v___x_1583_ = lean_nat_dec_lt(v___x_1582_, v_size_1577_);
if (v___x_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; 
lean_dec(v___x_1582_);
v___x_1584_ = l_outOfBounds___redArg(v___x_1578_);
v___x_1585_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v___x_1584_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1585_;
}
else
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1586_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1578_, v_xs_1562_, v___x_1582_);
lean_dec(v___x_1582_);
v___x_1587_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v___x_1586_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1587_;
}
}
}
case 9:
{
lean_object* v___x_1588_; 
lean_dec(v_offset_1564_);
v___x_1588_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1588_;
}
case 2:
{
lean_object* v___x_1589_; 
lean_dec(v_offset_1564_);
v___x_1589_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1589_;
}
case 1:
{
lean_object* v___x_1590_; 
lean_dec(v_offset_1564_);
v___x_1590_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1590_;
}
case 4:
{
lean_object* v___x_1591_; 
lean_dec(v_offset_1564_);
v___x_1591_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1591_;
}
case 3:
{
lean_object* v___x_1592_; 
lean_dec(v_offset_1564_);
v___x_1592_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1592_;
}
default: 
{
lean_object* v___x_1593_; uint8_t v___x_1594_; 
v___x_1593_ = l_Lean_Expr_looseBVarRange(v_e_1563_);
v___x_1594_ = lean_nat_dec_le(v___x_1593_, v_offset_1564_);
lean_dec(v___x_1593_);
if (v___x_1594_ == 0)
{
switch(lean_ptr_tag(v_e_1563_))
{
case 9:
{
lean_object* v___x_1595_; 
lean_dec(v_offset_1564_);
v___x_1595_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1595_;
}
case 2:
{
lean_object* v___x_1596_; 
lean_dec(v_offset_1564_);
v___x_1596_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1596_;
}
case 0:
{
lean_object* v___x_1597_; 
lean_dec(v_offset_1564_);
v___x_1597_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1597_;
}
case 1:
{
lean_object* v___x_1598_; 
lean_dec(v_offset_1564_);
v___x_1598_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1598_;
}
case 4:
{
lean_object* v___x_1599_; 
lean_dec(v_offset_1564_);
v___x_1599_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1599_;
}
case 3:
{
lean_object* v___x_1600_; 
lean_dec(v_offset_1564_);
v___x_1600_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1600_;
}
default: 
{
lean_object* v___x_1601_; 
v___x_1601_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(v_n_1561_, v_xs_1562_, v_e_1563_, v_offset_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
if (lean_ptr_tag(v___x_1601_) == 0)
{
lean_object* v_a_1602_; lean_object* v_a_1603_; lean_object* v_fst_1604_; lean_object* v_snd_1605_; lean_object* v___x_1606_; 
v_a_1602_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_a_1602_);
v_a_1603_ = lean_ctor_get(v___x_1601_, 1);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1601_, 2);
v_fst_1604_ = lean_ctor_get(v_a_1602_, 0);
lean_inc(v_fst_1604_);
v_snd_1605_ = lean_ctor_get(v_a_1602_, 1);
lean_inc(v_snd_1605_);
lean_dec(v_a_1602_);
v___x_1606_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_fst_1604_, v_snd_1605_, v_a_1566_, v_a_1567_, v_a_1603_);
return v___x_1606_;
}
else
{
lean_dec_ref_known(v_key_1569_, 2);
return v___x_1601_;
}
}
}
}
else
{
lean_object* v___x_1607_; 
lean_dec(v_offset_1564_);
v___x_1607_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1569_, v_e_1563_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
return v___x_1607_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0___boxed(lean_object* v_n_1608_, lean_object* v_xs_1609_, lean_object* v_e_1610_, lean_object* v_offset_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_){
_start:
{
uint8_t v_a_boxed_1616_; lean_object* v_res_1617_; 
v_a_boxed_1616_ = lean_unbox(v_a_1613_);
v_res_1617_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1608_, v_xs_1609_, v_e_1610_, v_offset_1611_, v_a_1612_, v_a_boxed_1616_, v_a_1614_, v_a_1615_);
lean_dec_ref(v_a_1614_);
lean_dec_ref(v_xs_1609_);
lean_dec(v_n_1608_);
return v_res_1617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___boxed(lean_object* v_n_1618_, lean_object* v_xs_1619_, lean_object* v_e_1620_, lean_object* v_offset_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_){
_start:
{
uint8_t v_a_boxed_1626_; lean_object* v_res_1627_; 
v_a_boxed_1626_ = lean_unbox(v_a_1623_);
v_res_1627_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(v_n_1618_, v_xs_1619_, v_e_1620_, v_offset_1621_, v_a_1622_, v_a_boxed_1626_, v_a_1624_, v_a_1625_);
lean_dec_ref(v_a_1624_);
lean_dec_ref(v_xs_1619_);
lean_dec(v_n_1618_);
return v_res_1627_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1628_ = lean_box(0);
v___x_1629_ = lean_unsigned_to_nat(16u);
v___x_1630_ = lean_mk_array(v___x_1629_, v___x_1628_);
return v___x_1630_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1631_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0);
v___x_1632_ = lean_unsigned_to_nat(0u);
v___x_1633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1632_);
lean_ctor_set(v___x_1633_, 1, v___x_1631_);
return v___x_1633_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0(lean_object* v_e_1634_, lean_object* v_size_1635_, lean_object* v___x_1636_, lean_object* v_xs_1637_, uint8_t v_debug_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v___x_1641_; 
v___x_1641_ = lean_unsigned_to_nat(0u);
switch(lean_ptr_tag(v_e_1634_))
{
case 0:
{
lean_object* v_deBruijnIndex_1642_; uint8_t v___x_1643_; 
v_deBruijnIndex_1642_ = lean_ctor_get(v_e_1634_, 0);
v___x_1643_ = lean_nat_dec_le(v___x_1641_, v_deBruijnIndex_1642_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1644_, 0, v_e_1634_);
lean_ctor_set(v___x_1644_, 1, v___y_1640_);
return v___x_1644_;
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
lean_inc(v_deBruijnIndex_1642_);
lean_dec_ref_known(v_e_1634_, 1);
v___x_1645_ = lean_nat_sub(v_size_1635_, v_deBruijnIndex_1642_);
lean_dec(v_deBruijnIndex_1642_);
v___x_1646_ = lean_unsigned_to_nat(1u);
v___x_1647_ = lean_nat_sub(v___x_1645_, v___x_1646_);
lean_dec(v___x_1645_);
v___x_1648_ = lean_nat_dec_lt(v___x_1647_, v_size_1635_);
if (v___x_1648_ == 0)
{
lean_object* v___x_1649_; lean_object* v___x_1650_; 
lean_dec(v___x_1647_);
v___x_1649_ = l_outOfBounds___redArg(v___x_1636_);
v___x_1650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
lean_ctor_set(v___x_1650_, 1, v___y_1640_);
return v___x_1650_;
}
else
{
lean_object* v___x_1651_; lean_object* v___x_1652_; 
v___x_1651_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1636_, v_xs_1637_, v___x_1647_);
lean_dec(v___x_1647_);
v___x_1652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1651_);
lean_ctor_set(v___x_1652_, 1, v___y_1640_);
return v___x_1652_;
}
}
}
case 9:
{
lean_object* v___x_1653_; 
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v_e_1634_);
lean_ctor_set(v___x_1653_, 1, v___y_1640_);
return v___x_1653_;
}
case 2:
{
lean_object* v___x_1654_; 
v___x_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1654_, 0, v_e_1634_);
lean_ctor_set(v___x_1654_, 1, v___y_1640_);
return v___x_1654_;
}
case 1:
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1655_, 0, v_e_1634_);
lean_ctor_set(v___x_1655_, 1, v___y_1640_);
return v___x_1655_;
}
case 4:
{
lean_object* v___x_1656_; 
v___x_1656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1656_, 0, v_e_1634_);
lean_ctor_set(v___x_1656_, 1, v___y_1640_);
return v___x_1656_;
}
case 3:
{
lean_object* v___x_1657_; 
v___x_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1657_, 0, v_e_1634_);
lean_ctor_set(v___x_1657_, 1, v___y_1640_);
return v___x_1657_;
}
default: 
{
lean_object* v___x_1658_; uint8_t v___x_1659_; 
v___x_1658_ = l_Lean_Expr_looseBVarRange(v_e_1634_);
v___x_1659_ = lean_nat_dec_le(v___x_1658_, v___x_1641_);
lean_dec(v___x_1658_);
if (v___x_1659_ == 0)
{
switch(lean_ptr_tag(v_e_1634_))
{
case 9:
{
lean_object* v___x_1660_; 
v___x_1660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1660_, 0, v_e_1634_);
lean_ctor_set(v___x_1660_, 1, v___y_1640_);
return v___x_1660_;
}
case 2:
{
lean_object* v___x_1661_; 
v___x_1661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1661_, 0, v_e_1634_);
lean_ctor_set(v___x_1661_, 1, v___y_1640_);
return v___x_1661_;
}
case 0:
{
lean_object* v___x_1662_; 
v___x_1662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1662_, 0, v_e_1634_);
lean_ctor_set(v___x_1662_, 1, v___y_1640_);
return v___x_1662_;
}
case 1:
{
lean_object* v___x_1663_; 
v___x_1663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1663_, 0, v_e_1634_);
lean_ctor_set(v___x_1663_, 1, v___y_1640_);
return v___x_1663_;
}
case 4:
{
lean_object* v___x_1664_; 
v___x_1664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1664_, 0, v_e_1634_);
lean_ctor_set(v___x_1664_, 1, v___y_1640_);
return v___x_1664_;
}
case 3:
{
lean_object* v___x_1665_; 
v___x_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1665_, 0, v_e_1634_);
lean_ctor_set(v___x_1665_, 1, v___y_1640_);
return v___x_1665_;
}
default: 
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1);
v___x_1667_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(v_size_1635_, v_xs_1637_, v_e_1634_, v___x_1641_, v___x_1666_, v_debug_1638_, v___y_1639_, v___y_1640_);
if (lean_ptr_tag(v___x_1667_) == 0)
{
lean_object* v_a_1668_; lean_object* v_a_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1677_; 
v_a_1668_ = lean_ctor_get(v___x_1667_, 0);
v_a_1669_ = lean_ctor_get(v___x_1667_, 1);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1667_);
if (v_isSharedCheck_1677_ == 0)
{
v___x_1671_ = v___x_1667_;
v_isShared_1672_ = v_isSharedCheck_1677_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_a_1669_);
lean_inc(v_a_1668_);
lean_dec(v___x_1667_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1677_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
lean_object* v_fst_1673_; lean_object* v___x_1675_; 
v_fst_1673_ = lean_ctor_get(v_a_1668_, 0);
lean_inc(v_fst_1673_);
lean_dec(v_a_1668_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 0, v_fst_1673_);
v___x_1675_ = v___x_1671_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_fst_1673_);
lean_ctor_set(v_reuseFailAlloc_1676_, 1, v_a_1669_);
v___x_1675_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
return v___x_1675_;
}
}
}
else
{
lean_object* v_a_1678_; lean_object* v_a_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1686_; 
v_a_1678_ = lean_ctor_get(v___x_1667_, 0);
v_a_1679_ = lean_ctor_get(v___x_1667_, 1);
v_isSharedCheck_1686_ = !lean_is_exclusive(v___x_1667_);
if (v_isSharedCheck_1686_ == 0)
{
v___x_1681_ = v___x_1667_;
v_isShared_1682_ = v_isSharedCheck_1686_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_a_1679_);
lean_inc(v_a_1678_);
lean_dec(v___x_1667_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1686_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v___x_1684_; 
if (v_isShared_1682_ == 0)
{
v___x_1684_ = v___x_1681_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v_a_1678_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v_a_1679_);
v___x_1684_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
return v___x_1684_;
}
}
}
}
}
}
else
{
lean_object* v___x_1687_; 
v___x_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1687_, 0, v_e_1634_);
lean_ctor_set(v___x_1687_, 1, v___y_1640_);
return v___x_1687_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___boxed(lean_object* v_e_1688_, lean_object* v_size_1689_, lean_object* v___x_1690_, lean_object* v_xs_1691_, lean_object* v_debug_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
uint8_t v_debug_boxed_1695_; lean_object* v_res_1696_; 
v_debug_boxed_1695_ = lean_unbox(v_debug_1692_);
v_res_1696_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0(v_e_1688_, v_size_1689_, v___x_1690_, v_xs_1691_, v_debug_boxed_1695_, v___y_1693_, v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec_ref(v_xs_1691_);
lean_dec_ref(v___x_1690_);
lean_dec(v_size_1689_);
return v_res_1696_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2(void){
_start:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1699_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2));
v___x_1700_ = lean_unsigned_to_nat(16u);
v___x_1701_ = lean_unsigned_to_nat(62u);
v___x_1702_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__1));
v___x_1703_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__0));
v___x_1704_ = l_mkPanicMessageWithDecl(v___x_1703_, v___x_1702_, v___x_1701_, v___x_1700_, v___x_1699_);
return v___x_1704_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(lean_object* v_xs_1705_, lean_object* v_e_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_){
_start:
{
lean_object* v_size_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; uint8_t v_debug_1717_; lean_object* v___x_1718_; lean_object* v___f_1719_; lean_object* v___x_1720_; lean_object* v_env_1721_; uint8_t v___x_1722_; lean_object* v___x_1723_; lean_object* v___y_1724_; uint8_t v___y_1725_; 
v_size_1714_ = lean_ctor_get(v_xs_1705_, 2);
lean_inc(v_size_1714_);
v___x_1715_ = l_Lean_instInhabitedExpr;
v___x_1716_ = lean_st_ref_get(v_a_1708_);
v_debug_1717_ = lean_ctor_get_uint8(v___x_1716_, sizeof(void*)*13);
lean_dec(v___x_1716_);
v___x_1718_ = lean_box(v_debug_1717_);
v___f_1719_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___boxed), 7, 5);
lean_closure_set(v___f_1719_, 0, v_e_1706_);
lean_closure_set(v___f_1719_, 1, v_size_1714_);
lean_closure_set(v___f_1719_, 2, v___x_1715_);
lean_closure_set(v___f_1719_, 3, v_xs_1705_);
lean_closure_set(v___f_1719_, 4, v___x_1718_);
v___x_1720_ = lean_st_ref_get(v_a_1712_);
v_env_1721_ = lean_ctor_get(v___x_1720_, 0);
lean_inc_ref(v_env_1721_);
lean_dec(v___x_1720_);
v___x_1722_ = 0;
v___x_1723_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1723_, 0, v_env_1721_);
lean_ctor_set_uint8(v___x_1723_, sizeof(void*)*1, v___x_1722_);
lean_ctor_set_uint8(v___x_1723_, sizeof(void*)*1 + 1, v___x_1722_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_1719_, v___x_1723_, v_a_1708_);
v___y_1724_ = _res.v0;
v___y_1725_ = _res.v1;
}
if (v___y_1725_ == 0)
{
if (lean_obj_tag(v___y_1724_) == 0)
{
lean_object* v___x_1726_; 
lean_dec_ref_known(v___y_1724_, 1);
v___x_1726_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v___x_1726_, v_a_1707_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_);
}
else
{
lean_object* v_a_1729_; uint8_t v_tag_1730_; 
v_a_1729_ = lean_ctor_get(v___y_1724_, 0);
lean_inc(v_a_1729_);
lean_dec_ref_known(v___y_1724_, 1);
v_tag_1730_ = 0;
struct lean_results_1 _res = {v_a_1729_, v_tag_1730_};
return _res;
}
}
else
{
uint8_t v_tag_1731_; 
v_tag_1731_ = 1;
struct lean_results_1 _res = {v___y_1724_, v_tag_1731_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___boxed(lean_object* v_xs_1732_, lean_object* v_e_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_){
_start:
{
lean_object* v_res_1741_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(v_xs_1732_, v_e_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
v_res_1741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1741_, 0, _res.v0);
}
lean_dec(v_a_1739_);
lean_dec_ref(v_a_1738_);
lean_dec(v_a_1737_);
lean_dec_ref(v_a_1736_);
lean_dec(v_a_1735_);
lean_dec_ref(v_a_1734_);
return v_res_1741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv(lean_object* v_xs_1742_, lean_object* v_e_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_){
_start:
{
return l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(v_xs_1742_, v_e_1743_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___boxed(lean_object* v_xs_1754_, lean_object* v_e_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_){
_start:
{
lean_object* v_res_1764_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv(v_xs_1754_, v_e_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_);
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
lean_dec(v_a_1762_);
lean_dec_ref(v_a_1761_);
lean_dec(v_a_1760_);
lean_dec_ref(v_a_1759_);
lean_dec(v_a_1758_);
lean_dec_ref(v_a_1757_);
lean_dec(v_a_1756_);
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1765_, lean_object* v_m_1766_, lean_object* v_a_1767_){
_start:
{
lean_object* v___x_1768_; 
v___x_1768_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_m_1766_, v_a_1767_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1769_, lean_object* v_m_1770_, lean_object* v_a_1771_){
_start:
{
lean_object* v_res_1772_; 
v_res_1772_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2(v_00_u03b2_1769_, v_m_1770_, v_a_1771_);
lean_dec_ref(v_a_1771_);
lean_dec_ref(v_m_1770_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10(lean_object* v_00_u03b2_1773_, lean_object* v_a_1774_, lean_object* v_x_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1774_, v_x_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___boxed(lean_object* v_00_u03b2_1777_, lean_object* v_a_1778_, lean_object* v_x_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10(v_00_u03b2_1777_, v_a_1778_, v_x_1779_);
lean_dec(v_x_1779_);
lean_dec_ref(v_a_1778_);
return v_res_1780_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1781_; 
v___x_1781_ = l_instMonadEIO___redArg();
return v___x_1781_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(lean_object* v_msg_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_){
_start:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v_toApplicative_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1861_; 
v___x_1795_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0);
v___x_1796_ = l_StateRefT_x27_instMonad___redArg(v___x_1795_);
v_toApplicative_1797_ = lean_ctor_get(v___x_1796_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v___x_1796_);
if (v_isSharedCheck_1861_ == 0)
{
lean_object* v_unused_1862_; 
v_unused_1862_ = lean_ctor_get(v___x_1796_, 1);
lean_dec(v_unused_1862_);
v___x_1799_ = v___x_1796_;
v_isShared_1800_ = v_isSharedCheck_1861_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_toApplicative_1797_);
lean_dec(v___x_1796_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1861_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v_toFunctor_1801_; lean_object* v_toSeq_1802_; lean_object* v_toSeqLeft_1803_; lean_object* v_toSeqRight_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1859_; 
v_toFunctor_1801_ = lean_ctor_get(v_toApplicative_1797_, 0);
v_toSeq_1802_ = lean_ctor_get(v_toApplicative_1797_, 2);
v_toSeqLeft_1803_ = lean_ctor_get(v_toApplicative_1797_, 3);
v_toSeqRight_1804_ = lean_ctor_get(v_toApplicative_1797_, 4);
v_isSharedCheck_1859_ = !lean_is_exclusive(v_toApplicative_1797_);
if (v_isSharedCheck_1859_ == 0)
{
lean_object* v_unused_1860_; 
v_unused_1860_ = lean_ctor_get(v_toApplicative_1797_, 1);
lean_dec(v_unused_1860_);
v___x_1806_ = v_toApplicative_1797_;
v_isShared_1807_ = v_isSharedCheck_1859_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_toSeqRight_1804_);
lean_inc(v_toSeqLeft_1803_);
lean_inc(v_toSeq_1802_);
lean_inc(v_toFunctor_1801_);
lean_dec(v_toApplicative_1797_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1859_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___f_1810_; lean_object* v___f_1811_; lean_object* v___x_1812_; lean_object* v___f_1813_; lean_object* v___f_1814_; lean_object* v___f_1815_; lean_object* v___x_1817_; 
v___f_1808_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__1));
v___f_1809_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1801_);
v___f_1810_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1810_, 0, v_toFunctor_1801_);
v___f_1811_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1811_, 0, v_toFunctor_1801_);
v___x_1812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1812_, 0, v___f_1810_);
lean_ctor_set(v___x_1812_, 1, v___f_1811_);
v___f_1813_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1813_, 0, v_toSeqRight_1804_);
v___f_1814_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1814_, 0, v_toSeqLeft_1803_);
v___f_1815_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1815_, 0, v_toSeq_1802_);
if (v_isShared_1807_ == 0)
{
lean_ctor_set(v___x_1806_, 4, v___f_1813_);
lean_ctor_set(v___x_1806_, 3, v___f_1814_);
lean_ctor_set(v___x_1806_, 2, v___f_1815_);
lean_ctor_set(v___x_1806_, 1, v___f_1808_);
lean_ctor_set(v___x_1806_, 0, v___x_1812_);
v___x_1817_ = v___x_1806_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v___x_1812_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v___f_1808_);
lean_ctor_set(v_reuseFailAlloc_1858_, 2, v___f_1815_);
lean_ctor_set(v_reuseFailAlloc_1858_, 3, v___f_1814_);
lean_ctor_set(v_reuseFailAlloc_1858_, 4, v___f_1813_);
v___x_1817_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
lean_object* v___x_1819_; 
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 1, v___f_1809_);
lean_ctor_set(v___x_1799_, 0, v___x_1817_);
v___x_1819_ = v___x_1799_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v___x_1817_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v___f_1809_);
v___x_1819_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
lean_object* v___x_1820_; lean_object* v_toApplicative_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1855_; 
v___x_1820_ = l_StateRefT_x27_instMonad___redArg(v___x_1819_);
v_toApplicative_1821_ = lean_ctor_get(v___x_1820_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1855_ == 0)
{
lean_object* v_unused_1856_; 
v_unused_1856_ = lean_ctor_get(v___x_1820_, 1);
lean_dec(v_unused_1856_);
v___x_1823_ = v___x_1820_;
v_isShared_1824_ = v_isSharedCheck_1855_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_toApplicative_1821_);
lean_dec(v___x_1820_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1855_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v_toFunctor_1825_; lean_object* v_toSeq_1826_; lean_object* v_toSeqLeft_1827_; lean_object* v_toSeqRight_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1853_; 
v_toFunctor_1825_ = lean_ctor_get(v_toApplicative_1821_, 0);
v_toSeq_1826_ = lean_ctor_get(v_toApplicative_1821_, 2);
v_toSeqLeft_1827_ = lean_ctor_get(v_toApplicative_1821_, 3);
v_toSeqRight_1828_ = lean_ctor_get(v_toApplicative_1821_, 4);
v_isSharedCheck_1853_ = !lean_is_exclusive(v_toApplicative_1821_);
if (v_isSharedCheck_1853_ == 0)
{
lean_object* v_unused_1854_; 
v_unused_1854_ = lean_ctor_get(v_toApplicative_1821_, 1);
lean_dec(v_unused_1854_);
v___x_1830_ = v_toApplicative_1821_;
v_isShared_1831_ = v_isSharedCheck_1853_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_toSeqRight_1828_);
lean_inc(v_toSeqLeft_1827_);
lean_inc(v_toSeq_1826_);
lean_inc(v_toFunctor_1825_);
lean_dec(v_toApplicative_1821_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1853_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___f_1832_; lean_object* v___f_1833_; lean_object* v___f_1834_; lean_object* v___f_1835_; lean_object* v___x_1836_; lean_object* v___f_1837_; lean_object* v___f_1838_; lean_object* v___f_1839_; lean_object* v___x_1841_; 
v___f_1832_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__3));
v___f_1833_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1825_);
v___f_1834_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1834_, 0, v_toFunctor_1825_);
v___f_1835_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1835_, 0, v_toFunctor_1825_);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___f_1834_);
lean_ctor_set(v___x_1836_, 1, v___f_1835_);
v___f_1837_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1837_, 0, v_toSeqRight_1828_);
v___f_1838_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1838_, 0, v_toSeqLeft_1827_);
v___f_1839_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1839_, 0, v_toSeq_1826_);
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 4, v___f_1837_);
lean_ctor_set(v___x_1830_, 3, v___f_1838_);
lean_ctor_set(v___x_1830_, 2, v___f_1839_);
lean_ctor_set(v___x_1830_, 1, v___f_1832_);
lean_ctor_set(v___x_1830_, 0, v___x_1836_);
v___x_1841_ = v___x_1830_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v___x_1836_);
lean_ctor_set(v_reuseFailAlloc_1852_, 1, v___f_1832_);
lean_ctor_set(v_reuseFailAlloc_1852_, 2, v___f_1839_);
lean_ctor_set(v_reuseFailAlloc_1852_, 3, v___f_1838_);
lean_ctor_set(v_reuseFailAlloc_1852_, 4, v___f_1837_);
v___x_1841_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
lean_object* v___x_1843_; 
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 1, v___f_1833_);
lean_ctor_set(v___x_1823_, 0, v___x_1841_);
v___x_1843_ = v___x_1823_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1851_; 
v_reuseFailAlloc_1851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1851_, 0, v___x_1841_);
lean_ctor_set(v_reuseFailAlloc_1851_, 1, v___f_1833_);
v___x_1843_ = v_reuseFailAlloc_1851_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_12147__overap_1849_; lean_object* v___x_1850_; 
v___x_1844_ = l_StateRefT_x27_instMonad___redArg(v___x_1843_);
v___x_1845_ = l_ReaderT_instMonad___redArg(v___x_1844_);
v___x_1846_ = l_StateRefT_x27_instMonad___redArg(v___x_1845_);
v___x_1847_ = l_Lean_instInhabitedExpr;
v___x_1848_ = l_instInhabitedOfMonad___redArg(v___x_1846_, v___x_1847_);
v___x_12147__overap_1849_ = lean_panic_fn_borrowed(v___x_1848_, v_msg_1786_);
lean_dec(v___x_1848_);
lean_inc(v___y_1793_);
lean_inc_ref(v___y_1792_);
lean_inc(v___y_1791_);
lean_inc_ref(v___y_1790_);
lean_inc(v___y_1789_);
lean_inc_ref(v___y_1788_);
lean_inc(v___y_1787_);
v___x_1850_ = lean_apply_8(v___x_12147__overap_1849_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1850_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1850_);
lean_dec_ref(v___x_1850_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___boxed(lean_object* v_msg_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
lean_object* v_res_1872_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v_msg_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
v_res_1872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1872_, 0, _res.v0);
}
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec_ref(v___y_1867_);
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
lean_dec(v___y_1864_);
return v_res_1872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(lean_object* v_f_1873_, lean_object* v_a_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_){
_start:
{
lean_object* v___y_1883_; lean_object* v___x_1887_; uint8_t v_debug_1888_; 
v___x_1887_ = lean_st_ref_get(v___y_1876_);
v_debug_1888_ = lean_ctor_get_uint8(v___x_1887_, sizeof(void*)*13);
lean_dec(v___x_1887_);
if (v_debug_1888_ == 0)
{
v___y_1883_ = v___y_1876_;
goto v___jp_1882_;
}
else
{
lean_object* v___y_1889_; uint8_t v___y_1890_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_1873_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1889_ = _res.v0;
v___y_1890_ = _res.v1;
}
if (v___y_1890_ == 0)
{
lean_object* v___y_1891_; uint8_t v___y_1892_; 
lean_dec(v___y_1889_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
lean_dec(v___y_1891_);
v___y_1883_ = v___y_1876_;
goto v___jp_1882_;
}
else
{
uint8_t v_tag_1893_; 
lean_dec_ref(v_a_1874_);
lean_dec_ref(v_f_1873_);
v_tag_1893_ = 1;
struct lean_results_1 _res = {v___y_1891_, v_tag_1893_};
return _res;
}
}
else
{
uint8_t v_tag_1894_; 
lean_dec_ref(v_a_1874_);
lean_dec_ref(v_f_1873_);
v_tag_1894_ = 1;
struct lean_results_1 _res = {v___y_1889_, v_tag_1894_};
return _res;
}
}
v___jp_1882_:
{
lean_object* v___x_1884_; 
v___x_1884_ = l_Lean_Expr_app___override(v_f_1873_, v_a_1874_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1884_, v___y_1883_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg___boxed(lean_object* v_f_1895_, lean_object* v_a_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_){
_start:
{
lean_object* v_res_1904_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v_f_1895_, v_a_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_);
v_res_1904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1904_, 0, _res.v0);
}
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec(v___y_1900_);
lean_dec_ref(v___y_1899_);
lean_dec(v___y_1898_);
lean_dec_ref(v___y_1897_);
return v_res_1904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1(lean_object* v_f_1905_, lean_object* v_a_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v_f_1905_, v_a_1906_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___boxed(lean_object* v_f_1917_, lean_object* v_a_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_){
_start:
{
lean_object* v_res_1927_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1(v_f_1917_, v_a_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_);
v_res_1927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1927_, 0, _res.v0);
}
lean_dec(v___y_1925_);
lean_dec_ref(v___y_1924_);
lean_dec(v___y_1923_);
lean_dec_ref(v___y_1922_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v___y_1919_);
return v_res_1927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(lean_object* v_d_1928_, lean_object* v_e_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_){
_start:
{
lean_object* v___y_1938_; lean_object* v___x_1942_; uint8_t v_debug_1943_; 
v___x_1942_ = lean_st_ref_get(v___y_1931_);
v_debug_1943_ = lean_ctor_get_uint8(v___x_1942_, sizeof(void*)*13);
lean_dec(v___x_1942_);
if (v_debug_1943_ == 0)
{
v___y_1938_ = v___y_1931_;
goto v___jp_1937_;
}
else
{
lean_object* v___y_1944_; uint8_t v___y_1945_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_e_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v___y_1944_ = _res.v0;
v___y_1945_ = _res.v1;
}
if (v___y_1945_ == 0)
{
lean_dec(v___y_1944_);
v___y_1938_ = v___y_1931_;
goto v___jp_1937_;
}
else
{
uint8_t v_tag_1946_; 
lean_dec_ref(v_e_1929_);
lean_dec(v_d_1928_);
v_tag_1946_ = 1;
struct lean_results_1 _res = {v___y_1944_, v_tag_1946_};
return _res;
}
}
v___jp_1937_:
{
lean_object* v___x_1939_; 
v___x_1939_ = l_Lean_Expr_mdata___override(v_d_1928_, v_e_1929_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1939_, v___y_1938_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg___boxed(lean_object* v_d_1947_, lean_object* v_e_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v_res_1956_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(v_d_1947_, v_e_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_);
v_res_1956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1956_, 0, _res.v0);
}
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
return v_res_1956_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2(lean_object* v_d_1957_, lean_object* v_e_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(v_d_1957_, v_e_1958_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___boxed(lean_object* v_d_1969_, lean_object* v_e_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_){
_start:
{
lean_object* v_res_1979_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2(v_d_1969_, v_e_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_);
v_res_1979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1979_, 0, _res.v0);
}
lean_dec(v___y_1977_);
lean_dec_ref(v___y_1976_);
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec(v___y_1971_);
return v_res_1979_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(lean_object* v_structName_1980_, lean_object* v_idx_1981_, lean_object* v_struct_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v___y_1991_; lean_object* v___x_1995_; uint8_t v_debug_1996_; 
v___x_1995_ = lean_st_ref_get(v___y_1984_);
v_debug_1996_ = lean_ctor_get_uint8(v___x_1995_, sizeof(void*)*13);
lean_dec(v___x_1995_);
if (v_debug_1996_ == 0)
{
v___y_1991_ = v___y_1984_;
goto v___jp_1990_;
}
else
{
lean_object* v___y_1997_; uint8_t v___y_1998_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_struct_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_);
v___y_1997_ = _res.v0;
v___y_1998_ = _res.v1;
}
if (v___y_1998_ == 0)
{
lean_dec(v___y_1997_);
v___y_1991_ = v___y_1984_;
goto v___jp_1990_;
}
else
{
uint8_t v_tag_1999_; 
lean_dec_ref(v_struct_1982_);
lean_dec(v_idx_1981_);
lean_dec(v_structName_1980_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1997_, v_tag_1999_};
return _res;
}
}
v___jp_1990_:
{
lean_object* v___x_1992_; 
v___x_1992_ = l_Lean_Expr_proj___override(v_structName_1980_, v_idx_1981_, v_struct_1982_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1992_, v___y_1991_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg___boxed(lean_object* v_structName_2000_, lean_object* v_idx_2001_, lean_object* v_struct_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_){
_start:
{
lean_object* v_res_2010_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(v_structName_2000_, v_idx_2001_, v_struct_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_);
v_res_2010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2010_, 0, _res.v0);
}
lean_dec(v___y_2008_);
lean_dec_ref(v___y_2007_);
lean_dec(v___y_2006_);
lean_dec_ref(v___y_2005_);
lean_dec(v___y_2004_);
lean_dec_ref(v___y_2003_);
return v_res_2010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3(lean_object* v_structName_2011_, lean_object* v_idx_2012_, lean_object* v_struct_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(v_structName_2011_, v_idx_2012_, v_struct_2013_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___boxed(lean_object* v_structName_2024_, lean_object* v_idx_2025_, lean_object* v_struct_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_){
_start:
{
lean_object* v_res_2035_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3(v_structName_2024_, v_idx_2025_, v_struct_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
v_res_2035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2035_, 0, _res.v0);
}
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec_ref(v___y_2030_);
lean_dec(v___y_2029_);
lean_dec_ref(v___y_2028_);
lean_dec(v___y_2027_);
return v_res_2035_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(lean_object* v_msgData_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_){
_start:
{
lean_object* v___x_2042_; lean_object* v_env_2043_; uint8_t v___x_2044_; lean_object* v_env_2045_; lean_object* v___x_2046_; lean_object* v_toCold_2047_; lean_object* v_mctx_2048_; lean_object* v_lctx_2049_; lean_object* v_options_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; uint8_t v_tag_2053_; 
v___x_2042_ = lean_st_ref_get(v___y_2040_);
v_env_2043_ = lean_ctor_get(v___x_2042_, 0);
lean_inc_ref(v_env_2043_);
lean_dec(v___x_2042_);
v___x_2044_ = 0;
v_env_2045_ = l_Lean_Environment_setRecordingDeps(v_env_2043_, v___x_2044_);
v___x_2046_ = lean_st_ref_get(v___y_2038_);
v_toCold_2047_ = lean_ctor_get(v___y_2039_, 0);
v_mctx_2048_ = lean_ctor_get(v___x_2046_, 0);
lean_inc_ref(v_mctx_2048_);
lean_dec(v___x_2046_);
v_lctx_2049_ = lean_ctor_get(v___y_2037_, 2);
v_options_2050_ = lean_ctor_get(v_toCold_2047_, 2);
lean_inc_ref(v_options_2050_);
lean_inc_ref(v_lctx_2049_);
v___x_2051_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2051_, 0, v_env_2045_);
lean_ctor_set(v___x_2051_, 1, v_mctx_2048_);
lean_ctor_set(v___x_2051_, 2, v_lctx_2049_);
lean_ctor_set(v___x_2051_, 3, v_options_2050_);
v___x_2052_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
lean_ctor_set(v___x_2052_, 1, v_msgData_2036_);
v_tag_2053_ = 0;
struct lean_results_1 _res = {v___x_2052_, v_tag_2053_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5___boxed(lean_object* v_msgData_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_){
_start:
{
lean_object* v_res_2060_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(v_msgData_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
v_res_2060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2060_, 0, _res.v0);
}
lean_dec(v___y_2058_);
lean_dec_ref(v___y_2057_);
lean_dec(v___y_2056_);
lean_dec_ref(v___y_2055_);
return v_res_2060_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(lean_object* v_msg_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_){
_start:
{
lean_object* v_ref_2067_; lean_object* v___y_2068_; uint8_t v___y_2069_; lean_object* v___x_2070_; uint8_t v_tag_2071_; 
v_ref_2067_ = lean_ctor_get(v___y_2064_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(v_msg_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_);
v___y_2068_ = _res.v0;
v___y_2069_ = _res.v1;
}
lean_inc(v_ref_2067_);
v___x_2070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2070_, 0, v_ref_2067_);
lean_ctor_set(v___x_2070_, 1, v___y_2068_);
v_tag_2071_ = 1;
struct lean_results_1 _res = {v___x_2070_, v_tag_2071_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg___boxed(lean_object* v_msg_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
lean_object* v_res_2078_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(v_msg_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
return v_res_2078_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(lean_object* v_a_2079_, lean_object* v_x_2080_){
_start:
{
if (!lean_is_scalar(v_x_2080_))
{
lean_object* v_key_2082_; lean_object* v_value_2083_; lean_object* v_tail_2084_; lean_object* v_fst_2085_; lean_object* v_snd_2086_; lean_object* v_fst_2087_; lean_object* v_snd_2088_; size_t v___x_2089_; size_t v___x_2090_; uint8_t v___x_2091_; 
v_key_2082_ = lean_ctor_get(v_x_2080_, 0);
v_value_2083_ = lean_ctor_get(v_x_2080_, 1);
v_tail_2084_ = lean_ctor_get(v_x_2080_, 2);
v_fst_2085_ = lean_ctor_get(v_key_2082_, 0);
v_snd_2086_ = lean_ctor_get(v_key_2082_, 1);
v_fst_2087_ = lean_ctor_get(v_a_2079_, 0);
v_snd_2088_ = lean_ctor_get(v_a_2079_, 1);
v___x_2089_ = lean_ptr_addr(v_fst_2085_);
v___x_2090_ = lean_ptr_addr(v_fst_2087_);
v___x_2091_ = lean_usize_dec_eq(v___x_2089_, v___x_2090_);
if (v___x_2091_ == 0)
{
v_x_2080_ = v_tail_2084_;
goto _start;
}
else
{
size_t v___x_2093_; size_t v___x_2094_; uint8_t v___x_2095_; 
v___x_2093_ = lean_ptr_addr(v_snd_2086_);
v___x_2094_ = lean_ptr_addr(v_snd_2088_);
v___x_2095_ = lean_usize_dec_eq(v___x_2093_, v___x_2094_);
if (v___x_2095_ == 0)
{
v_x_2080_ = v_tail_2084_;
goto _start;
}
else
{
lean_object* v___x_2097_; 
lean_inc(v_value_2083_);
v___x_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2097_, 0, v_value_2083_);
return v___x_2097_;
}
}
}
else
{
lean_object* v___x_2081_; 
v___x_2081_ = lean_box(0);
return v___x_2081_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg___boxed(lean_object* v_a_2098_, lean_object* v_x_2099_){
_start:
{
lean_object* v_res_2100_; 
v_res_2100_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(v_a_2098_, v_x_2099_);
lean_dec(v_x_2099_);
lean_dec_ref(v_a_2098_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(lean_object* v_m_2101_, lean_object* v_a_2102_){
_start:
{
lean_object* v_buckets_2103_; lean_object* v_fst_2104_; lean_object* v_snd_2105_; lean_object* v___x_2106_; size_t v___x_2107_; size_t v___x_2108_; size_t v___x_2109_; uint64_t v___x_2110_; size_t v___x_2111_; size_t v___x_2112_; uint64_t v___x_2113_; uint64_t v___x_2114_; uint64_t v___x_2115_; uint64_t v___x_2116_; uint64_t v_fold_2117_; uint64_t v___x_2118_; uint64_t v___x_2119_; uint64_t v___x_2120_; size_t v___x_2121_; size_t v___x_2122_; size_t v___x_2123_; size_t v___x_2124_; size_t v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v_buckets_2103_ = lean_ctor_get(v_m_2101_, 1);
v_fst_2104_ = lean_ctor_get(v_a_2102_, 0);
v_snd_2105_ = lean_ctor_get(v_a_2102_, 1);
v___x_2106_ = lean_array_get_size(v_buckets_2103_);
v___x_2107_ = lean_ptr_addr(v_fst_2104_);
v___x_2108_ = ((size_t)3ULL);
v___x_2109_ = lean_usize_shift_right(v___x_2107_, v___x_2108_);
v___x_2110_ = lean_usize_to_uint64(v___x_2109_);
v___x_2111_ = lean_ptr_addr(v_snd_2105_);
v___x_2112_ = lean_usize_shift_right(v___x_2111_, v___x_2108_);
v___x_2113_ = lean_usize_to_uint64(v___x_2112_);
v___x_2114_ = lean_uint64_mix_hash(v___x_2110_, v___x_2113_);
v___x_2115_ = 32ULL;
v___x_2116_ = lean_uint64_shift_right(v___x_2114_, v___x_2115_);
v_fold_2117_ = lean_uint64_xor(v___x_2114_, v___x_2116_);
v___x_2118_ = 16ULL;
v___x_2119_ = lean_uint64_shift_right(v_fold_2117_, v___x_2118_);
v___x_2120_ = lean_uint64_xor(v_fold_2117_, v___x_2119_);
v___x_2121_ = lean_uint64_to_usize(v___x_2120_);
v___x_2122_ = lean_usize_of_nat(v___x_2106_);
v___x_2123_ = ((size_t)1ULL);
v___x_2124_ = lean_usize_sub(v___x_2122_, v___x_2123_);
v___x_2125_ = lean_usize_land(v___x_2121_, v___x_2124_);
v___x_2126_ = lean_array_uget_borrowed(v_buckets_2103_, v___x_2125_);
v___x_2127_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(v_a_2102_, v___x_2126_);
return v___x_2127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg___boxed(lean_object* v_m_2128_, lean_object* v_a_2129_){
_start:
{
lean_object* v_res_2130_; 
v_res_2130_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(v_m_2128_, v_a_2129_);
lean_dec_ref(v_a_2129_);
lean_dec_ref(v_m_2128_);
return v_res_2130_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(lean_object* v_a_2131_, lean_object* v_x_2132_){
_start:
{
if (!lean_is_scalar(v_x_2132_))
{
lean_object* v_key_2134_; lean_object* v_tail_2135_; lean_object* v_fst_2136_; lean_object* v_snd_2137_; lean_object* v_fst_2138_; lean_object* v_snd_2139_; size_t v___x_2140_; size_t v___x_2141_; uint8_t v___x_2142_; 
v_key_2134_ = lean_ctor_get(v_x_2132_, 0);
v_tail_2135_ = lean_ctor_get(v_x_2132_, 2);
v_fst_2136_ = lean_ctor_get(v_key_2134_, 0);
v_snd_2137_ = lean_ctor_get(v_key_2134_, 1);
v_fst_2138_ = lean_ctor_get(v_a_2131_, 0);
v_snd_2139_ = lean_ctor_get(v_a_2131_, 1);
v___x_2140_ = lean_ptr_addr(v_fst_2136_);
v___x_2141_ = lean_ptr_addr(v_fst_2138_);
v___x_2142_ = lean_usize_dec_eq(v___x_2140_, v___x_2141_);
if (v___x_2142_ == 0)
{
v_x_2132_ = v_tail_2135_;
goto _start;
}
else
{
size_t v___x_2144_; size_t v___x_2145_; uint8_t v___x_2146_; 
v___x_2144_ = lean_ptr_addr(v_snd_2137_);
v___x_2145_ = lean_ptr_addr(v_snd_2139_);
v___x_2146_ = lean_usize_dec_eq(v___x_2144_, v___x_2145_);
if (v___x_2146_ == 0)
{
v_x_2132_ = v_tail_2135_;
goto _start;
}
else
{
return v___x_2146_;
}
}
}
else
{
uint8_t v___x_2133_; 
v___x_2133_ = 0;
return v___x_2133_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg___boxed(lean_object* v_a_2148_, lean_object* v_x_2149_){
_start:
{
uint8_t v_res_2150_; lean_object* v_r_2151_; 
v_res_2150_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(v_a_2148_, v_x_2149_);
lean_dec(v_x_2149_);
lean_dec_ref(v_a_2148_);
v_r_2151_ = lean_box(v_res_2150_);
return v_r_2151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(lean_object* v_a_2152_, lean_object* v_b_2153_, lean_object* v_x_2154_){
_start:
{
if (!lean_is_scalar(v_x_2154_))
{
lean_object* v_key_2155_; lean_object* v_value_2156_; lean_object* v_tail_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2177_; 
v_key_2155_ = lean_ctor_get(v_x_2154_, 0);
v_value_2156_ = lean_ctor_get(v_x_2154_, 1);
v_tail_2157_ = lean_ctor_get(v_x_2154_, 2);
v_isSharedCheck_2177_ = !lean_is_exclusive(v_x_2154_);
if (v_isSharedCheck_2177_ == 0)
{
v___x_2159_ = v_x_2154_;
v_isShared_2160_ = v_isSharedCheck_2177_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_tail_2157_);
lean_inc(v_value_2156_);
lean_inc(v_key_2155_);
lean_dec(v_x_2154_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2177_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v_fst_2166_; lean_object* v_snd_2167_; lean_object* v_fst_2168_; lean_object* v_snd_2169_; size_t v___x_2170_; size_t v___x_2171_; uint8_t v___x_2172_; 
v_fst_2166_ = lean_ctor_get(v_key_2155_, 0);
v_snd_2167_ = lean_ctor_get(v_key_2155_, 1);
v_fst_2168_ = lean_ctor_get(v_a_2152_, 0);
v_snd_2169_ = lean_ctor_get(v_a_2152_, 1);
v___x_2170_ = lean_ptr_addr(v_fst_2166_);
v___x_2171_ = lean_ptr_addr(v_fst_2168_);
v___x_2172_ = lean_usize_dec_eq(v___x_2170_, v___x_2171_);
if (v___x_2172_ == 0)
{
goto v___jp_2161_;
}
else
{
size_t v___x_2173_; size_t v___x_2174_; uint8_t v___x_2175_; 
v___x_2173_ = lean_ptr_addr(v_snd_2167_);
v___x_2174_ = lean_ptr_addr(v_snd_2169_);
v___x_2175_ = lean_usize_dec_eq(v___x_2173_, v___x_2174_);
if (v___x_2175_ == 0)
{
goto v___jp_2161_;
}
else
{
lean_object* v___x_2176_; 
lean_del_object(v___x_2159_);
lean_dec(v_value_2156_);
lean_dec(v_key_2155_);
v___x_2176_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2176_, 0, v_a_2152_);
lean_ctor_set(v___x_2176_, 1, v_b_2153_);
lean_ctor_set(v___x_2176_, 2, v_tail_2157_);
return v___x_2176_;
}
}
v___jp_2161_:
{
lean_object* v___x_2162_; lean_object* v___x_2164_; 
v___x_2162_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(v_a_2152_, v_b_2153_, v_tail_2157_);
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 2, v___x_2162_);
v___x_2164_ = v___x_2159_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v_key_2155_);
lean_ctor_set(v_reuseFailAlloc_2165_, 1, v_value_2156_);
lean_ctor_set(v_reuseFailAlloc_2165_, 2, v___x_2162_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
}
}
else
{
lean_dec(v_b_2153_);
lean_dec_ref(v_a_2152_);
return v_x_2154_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12___redArg(lean_object* v_x_2178_, lean_object* v_x_2179_){
_start:
{
if (!lean_is_scalar(v_x_2179_))
{
lean_object* v_key_2180_; lean_object* v_value_2181_; lean_object* v_tail_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2214_; 
v_key_2180_ = lean_ctor_get(v_x_2179_, 0);
v_value_2181_ = lean_ctor_get(v_x_2179_, 1);
v_tail_2182_ = lean_ctor_get(v_x_2179_, 2);
v_isSharedCheck_2214_ = !lean_is_exclusive(v_x_2179_);
if (v_isSharedCheck_2214_ == 0)
{
v___x_2184_ = v_x_2179_;
v_isShared_2185_ = v_isSharedCheck_2214_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_tail_2182_);
lean_inc(v_value_2181_);
lean_inc(v_key_2180_);
lean_dec(v_x_2179_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2214_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v_fst_2186_; lean_object* v_snd_2187_; lean_object* v___x_2188_; size_t v___x_2189_; size_t v___x_2190_; size_t v___x_2191_; uint64_t v___x_2192_; size_t v___x_2193_; size_t v___x_2194_; uint64_t v___x_2195_; uint64_t v___x_2196_; uint64_t v___x_2197_; uint64_t v___x_2198_; uint64_t v_fold_2199_; uint64_t v___x_2200_; uint64_t v___x_2201_; uint64_t v___x_2202_; size_t v___x_2203_; size_t v___x_2204_; size_t v___x_2205_; size_t v___x_2206_; size_t v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2210_; 
v_fst_2186_ = lean_ctor_get(v_key_2180_, 0);
v_snd_2187_ = lean_ctor_get(v_key_2180_, 1);
v___x_2188_ = lean_array_get_size(v_x_2178_);
v___x_2189_ = lean_ptr_addr(v_fst_2186_);
v___x_2190_ = ((size_t)3ULL);
v___x_2191_ = lean_usize_shift_right(v___x_2189_, v___x_2190_);
v___x_2192_ = lean_usize_to_uint64(v___x_2191_);
v___x_2193_ = lean_ptr_addr(v_snd_2187_);
v___x_2194_ = lean_usize_shift_right(v___x_2193_, v___x_2190_);
v___x_2195_ = lean_usize_to_uint64(v___x_2194_);
v___x_2196_ = lean_uint64_mix_hash(v___x_2192_, v___x_2195_);
v___x_2197_ = 32ULL;
v___x_2198_ = lean_uint64_shift_right(v___x_2196_, v___x_2197_);
v_fold_2199_ = lean_uint64_xor(v___x_2196_, v___x_2198_);
v___x_2200_ = 16ULL;
v___x_2201_ = lean_uint64_shift_right(v_fold_2199_, v___x_2200_);
v___x_2202_ = lean_uint64_xor(v_fold_2199_, v___x_2201_);
v___x_2203_ = lean_uint64_to_usize(v___x_2202_);
v___x_2204_ = lean_usize_of_nat(v___x_2188_);
v___x_2205_ = ((size_t)1ULL);
v___x_2206_ = lean_usize_sub(v___x_2204_, v___x_2205_);
v___x_2207_ = lean_usize_land(v___x_2203_, v___x_2206_);
v___x_2208_ = lean_array_uget_borrowed(v_x_2178_, v___x_2207_);
lean_inc(v___x_2208_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 2, v___x_2208_);
v___x_2210_ = v___x_2184_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v_key_2180_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v_value_2181_);
lean_ctor_set(v_reuseFailAlloc_2213_, 2, v___x_2208_);
v___x_2210_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
lean_object* v___x_2211_; 
v___x_2211_ = lean_array_uset(v_x_2178_, v___x_2207_, v___x_2210_);
v_x_2178_ = v___x_2211_;
v_x_2179_ = v_tail_2182_;
goto _start;
}
}
}
else
{
return v_x_2178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11___redArg(lean_object* v_i_2215_, lean_object* v_source_2216_, lean_object* v_target_2217_){
_start:
{
lean_object* v___x_2218_; uint8_t v___x_2219_; 
v___x_2218_ = lean_array_get_size(v_source_2216_);
v___x_2219_ = lean_nat_dec_lt(v_i_2215_, v___x_2218_);
if (v___x_2219_ == 0)
{
lean_dec_ref(v_source_2216_);
lean_dec(v_i_2215_);
return v_target_2217_;
}
else
{
lean_object* v_xs_2220_; lean_object* v_es_2221_; lean_object* v___x_2222_; lean_object* v_source_2223_; lean_object* v_target_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; 
v_xs_2220_ = lean_ensure_exclusive_array(v_source_2216_);
v_es_2221_ = lean_array_fget_borrowed(v_xs_2220_, v_i_2215_);
v___x_2222_ = lean_box(0);
v_source_2223_ = lean_array_fset_exclusive_no_dec(v_xs_2220_, v_i_2215_, v___x_2222_);
v_target_2224_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12___redArg(v_target_2217_, v_es_2221_);
v___x_2225_ = lean_unsigned_to_nat(1u);
v___x_2226_ = lean_nat_add(v_i_2215_, v___x_2225_);
lean_dec(v_i_2215_);
v_i_2215_ = v___x_2226_;
v_source_2216_ = v_source_2223_;
v_target_2217_ = v_target_2224_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10___redArg(lean_object* v_data_2228_){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v_nbuckets_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2229_ = lean_array_get_size(v_data_2228_);
v___x_2230_ = lean_unsigned_to_nat(2u);
v_nbuckets_2231_ = lean_nat_mul(v___x_2229_, v___x_2230_);
v___x_2232_ = lean_unsigned_to_nat(0u);
v___x_2233_ = lean_box(0);
v___x_2234_ = lean_mk_array(v_nbuckets_2231_, v___x_2233_);
v___x_2235_ = lean_array_propagate_mark(v_data_2228_, v___x_2234_);
v___x_2236_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11___redArg(v___x_2232_, v_data_2228_, v___x_2235_);
return v___x_2236_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7___redArg(lean_object* v_m_2237_, lean_object* v_a_2238_, lean_object* v_b_2239_){
_start:
{
lean_object* v_size_2240_; lean_object* v_buckets_2241_; lean_object* v___x_2243_; uint8_t v_isShared_2244_; uint8_t v_isSharedCheck_2293_; 
v_size_2240_ = lean_ctor_get(v_m_2237_, 0);
v_buckets_2241_ = lean_ctor_get(v_m_2237_, 1);
v_isSharedCheck_2293_ = !lean_is_exclusive(v_m_2237_);
if (v_isSharedCheck_2293_ == 0)
{
v___x_2243_ = v_m_2237_;
v_isShared_2244_ = v_isSharedCheck_2293_;
goto v_resetjp_2242_;
}
else
{
lean_inc(v_buckets_2241_);
lean_inc(v_size_2240_);
lean_dec(v_m_2237_);
v___x_2243_ = lean_box(0);
v_isShared_2244_ = v_isSharedCheck_2293_;
goto v_resetjp_2242_;
}
v_resetjp_2242_:
{
lean_object* v_fst_2245_; lean_object* v_snd_2246_; lean_object* v___x_2247_; size_t v___x_2248_; size_t v___x_2249_; size_t v___x_2250_; uint64_t v___x_2251_; size_t v___x_2252_; size_t v___x_2253_; uint64_t v___x_2254_; uint64_t v___x_2255_; uint64_t v___x_2256_; uint64_t v___x_2257_; uint64_t v_fold_2258_; uint64_t v___x_2259_; uint64_t v___x_2260_; uint64_t v___x_2261_; size_t v___x_2262_; size_t v___x_2263_; size_t v___x_2264_; size_t v___x_2265_; size_t v___x_2266_; lean_object* v_bkt_2267_; uint8_t v___x_2268_; 
v_fst_2245_ = lean_ctor_get(v_a_2238_, 0);
v_snd_2246_ = lean_ctor_get(v_a_2238_, 1);
v___x_2247_ = lean_array_get_size(v_buckets_2241_);
v___x_2248_ = lean_ptr_addr(v_fst_2245_);
v___x_2249_ = ((size_t)3ULL);
v___x_2250_ = lean_usize_shift_right(v___x_2248_, v___x_2249_);
v___x_2251_ = lean_usize_to_uint64(v___x_2250_);
v___x_2252_ = lean_ptr_addr(v_snd_2246_);
v___x_2253_ = lean_usize_shift_right(v___x_2252_, v___x_2249_);
v___x_2254_ = lean_usize_to_uint64(v___x_2253_);
v___x_2255_ = lean_uint64_mix_hash(v___x_2251_, v___x_2254_);
v___x_2256_ = 32ULL;
v___x_2257_ = lean_uint64_shift_right(v___x_2255_, v___x_2256_);
v_fold_2258_ = lean_uint64_xor(v___x_2255_, v___x_2257_);
v___x_2259_ = 16ULL;
v___x_2260_ = lean_uint64_shift_right(v_fold_2258_, v___x_2259_);
v___x_2261_ = lean_uint64_xor(v_fold_2258_, v___x_2260_);
v___x_2262_ = lean_uint64_to_usize(v___x_2261_);
v___x_2263_ = lean_usize_of_nat(v___x_2247_);
v___x_2264_ = ((size_t)1ULL);
v___x_2265_ = lean_usize_sub(v___x_2263_, v___x_2264_);
v___x_2266_ = lean_usize_land(v___x_2262_, v___x_2265_);
v_bkt_2267_ = lean_array_uget_borrowed(v_buckets_2241_, v___x_2266_);
v___x_2268_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(v_a_2238_, v_bkt_2267_);
if (v___x_2268_ == 0)
{
lean_object* v___x_2269_; lean_object* v_size_x27_2270_; lean_object* v___x_2271_; lean_object* v_buckets_x27_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; uint8_t v___x_2278_; 
v___x_2269_ = lean_unsigned_to_nat(1u);
v_size_x27_2270_ = lean_nat_add(v_size_2240_, v___x_2269_);
lean_dec(v_size_2240_);
lean_inc(v_bkt_2267_);
v___x_2271_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2271_, 0, v_a_2238_);
lean_ctor_set(v___x_2271_, 1, v_b_2239_);
lean_ctor_set(v___x_2271_, 2, v_bkt_2267_);
v_buckets_x27_2272_ = lean_array_uset(v_buckets_2241_, v___x_2266_, v___x_2271_);
v___x_2273_ = lean_unsigned_to_nat(4u);
v___x_2274_ = lean_nat_mul(v_size_x27_2270_, v___x_2273_);
v___x_2275_ = lean_unsigned_to_nat(3u);
v___x_2276_ = lean_nat_div(v___x_2274_, v___x_2275_);
lean_dec(v___x_2274_);
v___x_2277_ = lean_array_get_size(v_buckets_x27_2272_);
v___x_2278_ = lean_nat_dec_le(v___x_2276_, v___x_2277_);
lean_dec(v___x_2276_);
if (v___x_2278_ == 0)
{
lean_object* v_val_2279_; lean_object* v___x_2281_; 
v_val_2279_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10___redArg(v_buckets_x27_2272_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 1, v_val_2279_);
lean_ctor_set(v___x_2243_, 0, v_size_x27_2270_);
v___x_2281_ = v___x_2243_;
goto v_reusejp_2280_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v_size_x27_2270_);
lean_ctor_set(v_reuseFailAlloc_2282_, 1, v_val_2279_);
v___x_2281_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2280_;
}
v_reusejp_2280_:
{
return v___x_2281_;
}
}
else
{
lean_object* v___x_2284_; 
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 1, v_buckets_x27_2272_);
lean_ctor_set(v___x_2243_, 0, v_size_x27_2270_);
v___x_2284_ = v___x_2243_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2285_; 
v_reuseFailAlloc_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2285_, 0, v_size_x27_2270_);
lean_ctor_set(v_reuseFailAlloc_2285_, 1, v_buckets_x27_2272_);
v___x_2284_ = v_reuseFailAlloc_2285_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
return v___x_2284_;
}
}
}
else
{
lean_object* v___x_2286_; lean_object* v_buckets_x27_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2291_; 
lean_inc(v_bkt_2267_);
v___x_2286_ = lean_box(0);
v_buckets_x27_2287_ = lean_array_uset(v_buckets_2241_, v___x_2266_, v___x_2286_);
v___x_2288_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(v_a_2238_, v_b_2239_, v_bkt_2267_);
v___x_2289_ = lean_array_uset(v_buckets_x27_2287_, v___x_2266_, v___x_2288_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 1, v___x_2289_);
v___x_2291_ = v___x_2243_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v_size_2240_);
lean_ctor_set(v_reuseFailAlloc_2292_, 1, v___x_2289_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1(void){
_start:
{
lean_object* v___x_2295_; lean_object* v___x_2296_; 
v___x_2295_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__0));
v___x_2296_ = l_Lean_stringToMessageData(v___x_2295_);
return v___x_2296_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2(void){
_start:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
v___x_2297_ = lean_unsigned_to_nat(32u);
v___x_2298_ = lean_mk_empty_array_with_capacity(v___x_2297_);
v___x_2299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2298_);
return v___x_2299_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3(void){
_start:
{
size_t v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; 
v___x_2300_ = ((size_t)5ULL);
v___x_2301_ = lean_unsigned_to_nat(0u);
v___x_2302_ = lean_unsigned_to_nat(32u);
v___x_2303_ = lean_mk_empty_array_with_capacity(v___x_2302_);
v___x_2304_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2);
v___x_2305_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2305_, 0, v___x_2304_);
lean_ctor_set(v___x_2305_, 1, v___x_2303_);
lean_ctor_set(v___x_2305_, 2, v___x_2301_);
lean_ctor_set(v___x_2305_, 3, v___x_2301_);
lean_ctor_set_usize(v___x_2305_, 4, v___x_2300_);
return v___x_2305_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2(void){
_start:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; 
v___x_2308_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2));
v___x_2309_ = lean_unsigned_to_nat(73u);
v___x_2310_ = lean_unsigned_to_nat(213u);
v___x_2311_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__1));
v___x_2312_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__0));
v___x_2313_ = l_mkPanicMessageWithDecl(v___x_2312_, v___x_2311_, v___x_2310_, v___x_2309_, v___x_2308_);
return v___x_2313_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(lean_object* v_xs_2314_, lean_object* v_e_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_){
_start:
{
switch(lean_ptr_tag(v_e_2315_))
{
case 0:
{
lean_object* v___x_2324_; 
lean_dec_ref_known(v_e_2315_, 1);
lean_dec_ref(v_xs_2314_);
v___x_2324_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2324_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
case 1:
{
lean_object* v___x_2327_; 
lean_dec_ref_known(v_e_2315_, 1);
lean_dec_ref(v_xs_2314_);
v___x_2327_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2327_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
case 2:
{
lean_object* v___x_2330_; 
lean_dec_ref_known(v_e_2315_, 1);
lean_dec_ref(v_xs_2314_);
v___x_2330_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2330_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
case 3:
{
lean_object* v___x_2333_; 
lean_dec_ref_known(v_e_2315_, 1);
lean_dec_ref(v_xs_2314_);
v___x_2333_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2333_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
case 4:
{
lean_object* v___x_2336_; 
lean_dec_ref_known(v_e_2315_, 2);
lean_dec_ref(v_xs_2314_);
v___x_2336_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2336_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
case 5:
{
lean_object* v_fn_2339_; lean_object* v_arg_2340_; lean_object* v___y_2341_; uint8_t v___y_2342_; 
v_fn_2339_ = lean_ctor_get(v_e_2315_, 0);
v_arg_2340_ = lean_ctor_get(v_e_2315_, 1);
lean_inc_ref(v_fn_2339_);
lean_inc_ref(v_xs_2314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2314_, v_fn_2339_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v___y_2341_ = _res.v0;
v___y_2342_ = _res.v1;
}
if (v___y_2342_ == 0)
{
lean_object* v___y_2343_; uint8_t v___y_2344_; 
lean_inc_ref(v_arg_2340_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2314_, v_arg_2340_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v___y_2343_ = _res.v0;
v___y_2344_ = _res.v1;
}
if (v___y_2344_ == 0)
{
size_t v___x_2345_; size_t v___x_2346_; uint8_t v___x_2347_; 
v___x_2345_ = lean_ptr_addr(v_fn_2339_);
v___x_2346_ = lean_ptr_addr(v___y_2341_);
v___x_2347_ = lean_usize_dec_eq(v___x_2345_, v___x_2346_);
if (v___x_2347_ == 0)
{
lean_dec_ref_known(v_e_2315_, 2);
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v___y_2341_, v___y_2343_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
else
{
size_t v___x_2350_; size_t v___x_2351_; uint8_t v___x_2352_; 
v___x_2350_ = lean_ptr_addr(v_arg_2340_);
v___x_2351_ = lean_ptr_addr(v___y_2343_);
v___x_2352_ = lean_usize_dec_eq(v___x_2350_, v___x_2351_);
if (v___x_2352_ == 0)
{
lean_dec_ref_known(v_e_2315_, 2);
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v___y_2341_, v___y_2343_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
else
{
uint8_t v_tag_2355_; 
lean_dec(v___y_2343_);
lean_dec(v___y_2341_);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v_e_2315_, v_tag_2355_};
return _res;
}
}
}
else
{
lean_dec(v___y_2341_);
lean_dec_ref_known(v_e_2315_, 2);
struct lean_results_1 _res = {v___y_2343_, v___y_2344_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2315_, 2);
lean_dec_ref(v_xs_2314_);
struct lean_results_1 _res = {v___y_2341_, v___y_2342_};
return _res;
}
}
case 8:
{
lean_object* v_declName_2356_; lean_object* v_type_2357_; lean_object* v_value_2358_; lean_object* v_body_2359_; uint8_t v_nondep_2360_; lean_object* v___y_2361_; uint8_t v___y_2362_; 
v_declName_2356_ = lean_ctor_get(v_e_2315_, 0);
lean_inc(v_declName_2356_);
v_type_2357_ = lean_ctor_get(v_e_2315_, 1);
lean_inc_ref(v_type_2357_);
v_value_2358_ = lean_ctor_get(v_e_2315_, 2);
lean_inc_ref(v_value_2358_);
v_body_2359_ = lean_ctor_get(v_e_2315_, 3);
lean_inc_ref(v_body_2359_);
v_nondep_2360_ = lean_ctor_get_uint8(v_e_2315_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2315_, 4);
lean_inc_ref(v_xs_2314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2314_, v_type_2357_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v___y_2361_ = _res.v0;
v___y_2362_ = _res.v1;
}
if (v___y_2362_ == 0)
{
lean_object* v___y_2363_; uint8_t v___y_2364_; 
lean_inc_ref(v_xs_2314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2314_, v_value_2358_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v___y_2363_ = _res.v0;
v___y_2364_ = _res.v1;
}
if (v___y_2364_ == 0)
{
lean_object* v___y_2365_; uint8_t v___y_2366_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(v_declName_2356_, v___y_2361_, v___y_2363_, v_nondep_2360_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v___y_2365_ = _res.v0;
v___y_2366_ = _res.v1;
}
if (v___y_2366_ == 0)
{
lean_object* v___x_2367_; 
v___x_2367_ = l_Lean_PersistentArray_push___redArg(v_xs_2314_, v___y_2365_);
return l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v___x_2367_, v_body_2359_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
else
{
lean_dec_ref(v_body_2359_);
lean_dec_ref(v_xs_2314_);
struct lean_results_1 _res = {v___y_2365_, v___y_2366_};
return _res;
}
}
else
{
lean_dec(v___y_2361_);
lean_dec_ref(v_body_2359_);
lean_dec(v_declName_2356_);
lean_dec_ref(v_xs_2314_);
struct lean_results_1 _res = {v___y_2363_, v___y_2364_};
return _res;
}
}
else
{
lean_dec_ref(v_body_2359_);
lean_dec_ref(v_value_2358_);
lean_dec(v_declName_2356_);
lean_dec_ref(v_xs_2314_);
struct lean_results_1 _res = {v___y_2361_, v___y_2362_};
return _res;
}
}
case 9:
{
lean_object* v___x_2370_; 
lean_dec_ref_known(v_e_2315_, 1);
lean_dec_ref(v_xs_2314_);
v___x_2370_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2370_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
case 10:
{
lean_object* v_data_2373_; lean_object* v_expr_2374_; lean_object* v___y_2375_; uint8_t v___y_2376_; 
v_data_2373_ = lean_ctor_get(v_e_2315_, 0);
v_expr_2374_ = lean_ctor_get(v_e_2315_, 1);
lean_inc_ref(v_expr_2374_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2314_, v_expr_2374_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v___y_2375_ = _res.v0;
v___y_2376_ = _res.v1;
}
if (v___y_2376_ == 0)
{
size_t v___x_2377_; size_t v___x_2378_; uint8_t v___x_2379_; 
v___x_2377_ = lean_ptr_addr(v_expr_2374_);
v___x_2378_ = lean_ptr_addr(v___y_2375_);
v___x_2379_ = lean_usize_dec_eq(v___x_2377_, v___x_2378_);
if (v___x_2379_ == 0)
{
lean_inc(v_data_2373_);
lean_dec_ref_known(v_e_2315_, 2);
return l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(v_data_2373_, v___y_2375_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
else
{
uint8_t v_tag_2382_; 
lean_dec(v___y_2375_);
v_tag_2382_ = 0;
struct lean_results_1 _res = {v_e_2315_, v_tag_2382_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2315_, 2);
struct lean_results_1 _res = {v___y_2375_, v___y_2376_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2383_; lean_object* v_idx_2384_; lean_object* v_struct_2385_; lean_object* v___y_2386_; uint8_t v___y_2387_; 
v_typeName_2383_ = lean_ctor_get(v_e_2315_, 0);
v_idx_2384_ = lean_ctor_get(v_e_2315_, 1);
v_struct_2385_ = lean_ctor_get(v_e_2315_, 2);
lean_inc_ref(v_struct_2385_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2314_, v_struct_2385_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
if (v___y_2387_ == 0)
{
size_t v___x_2388_; size_t v___x_2389_; uint8_t v___x_2390_; 
v___x_2388_ = lean_ptr_addr(v_struct_2385_);
v___x_2389_ = lean_ptr_addr(v___y_2386_);
v___x_2390_ = lean_usize_dec_eq(v___x_2388_, v___x_2389_);
if (v___x_2390_ == 0)
{
lean_inc(v_idx_2384_);
lean_inc(v_typeName_2383_);
lean_dec_ref_known(v_e_2315_, 3);
return l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(v_typeName_2383_, v_idx_2384_, v___y_2386_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
else
{
uint8_t v_tag_2393_; 
lean_dec(v___y_2386_);
v_tag_2393_ = 0;
struct lean_results_1 _res = {v_e_2315_, v_tag_2393_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2315_, 3);
struct lean_results_1 _res = {v___y_2386_, v___y_2387_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(v_xs_2314_, v_e_2315_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(lean_object* v_xs_2396_, lean_object* v_e_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_){
_start:
{
switch(lean_ptr_tag(v_e_2397_))
{
case 0:
{
lean_object* v_deBruijnIndex_2406_; lean_object* v_size_2407_; uint8_t v___x_2408_; 
v_deBruijnIndex_2406_ = lean_ctor_get(v_e_2397_, 0);
lean_inc(v_deBruijnIndex_2406_);
lean_dec_ref_known(v_e_2397_, 1);
v_size_2407_ = lean_ctor_get(v_xs_2396_, 2);
v___x_2408_ = lean_nat_dec_lt(v_deBruijnIndex_2406_, v_size_2407_);
if (v___x_2408_ == 0)
{
lean_object* v___x_2409_; 
lean_dec(v_deBruijnIndex_2406_);
lean_dec_ref(v_xs_2396_);
v___x_2409_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(v___x_2409_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_);
}
else
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint8_t v_tag_2417_; 
v___x_2412_ = l_Lean_instInhabitedExpr;
v___x_2413_ = lean_nat_sub(v_size_2407_, v_deBruijnIndex_2406_);
lean_dec(v_deBruijnIndex_2406_);
v___x_2414_ = lean_unsigned_to_nat(1u);
v___x_2415_ = lean_nat_sub(v___x_2413_, v___x_2414_);
lean_dec(v___x_2413_);
v___x_2416_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2412_, v_xs_2396_, v___x_2415_);
lean_dec(v___x_2415_);
lean_dec_ref(v_xs_2396_);
v_tag_2417_ = 0;
struct lean_results_1 _res = {v___x_2416_, v_tag_2417_};
return _res;
}
}
case 1:
{
uint8_t v_tag_2418_; 
lean_dec_ref(v_xs_2396_);
v_tag_2418_ = 0;
struct lean_results_1 _res = {v_e_2397_, v_tag_2418_};
return _res;
}
case 2:
{
uint8_t v_tag_2419_; 
lean_dec_ref(v_xs_2396_);
v_tag_2419_ = 0;
struct lean_results_1 _res = {v_e_2397_, v_tag_2419_};
return _res;
}
case 3:
{
uint8_t v_tag_2420_; 
lean_dec_ref(v_xs_2396_);
v_tag_2420_ = 0;
struct lean_results_1 _res = {v_e_2397_, v_tag_2420_};
return _res;
}
case 4:
{
uint8_t v_tag_2421_; 
lean_dec_ref(v_xs_2396_);
v_tag_2421_ = 0;
struct lean_results_1 _res = {v_e_2397_, v_tag_2421_};
return _res;
}
case 9:
{
uint8_t v_tag_2422_; 
lean_dec_ref(v_xs_2396_);
v_tag_2422_ = 0;
struct lean_results_1 _res = {v_e_2397_, v_tag_2422_};
return _res;
}
default: 
{
uint8_t v___x_2423_; 
v___x_2423_ = l_Lean_Expr_hasLooseBVars(v_e_2397_);
if (v___x_2423_ == 0)
{
lean_object* v___y_2424_; uint8_t v___y_2425_; 
lean_dec_ref(v_xs_2396_);
lean_inc_ref(v_e_2397_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_e_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_);
v___y_2424_ = _res.v0;
v___y_2425_ = _res.v1;
}
if (v___y_2425_ == 0)
{
uint8_t v___x_2426_; 
v___x_2426_ = lean_unbox(v___y_2424_);
lean_dec(v___y_2424_);
if (v___x_2426_ == 0)
{
uint8_t v_tag_2427_; 
v_tag_2427_ = 0;
struct lean_results_1 _res = {v_e_2397_, v_tag_2427_};
return _res;
}
else
{
lean_object* v___x_2428_; lean_object* v_cacheClosed_2429_; lean_object* v___x_2430_; 
v___x_2428_ = lean_st_ref_get(v_a_2398_);
v_cacheClosed_2429_ = lean_ctor_get(v___x_2428_, 1);
lean_inc_ref(v_cacheClosed_2429_);
lean_dec(v___x_2428_);
v___x_2430_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(v_cacheClosed_2429_, v_e_2397_);
lean_dec_ref(v_cacheClosed_2429_);
if (lean_obj_tag(v___x_2430_) == 1)
{
lean_object* v_val_2431_; uint8_t v_tag_2432_; 
lean_dec_ref(v_e_2397_);
v_val_2431_ = lean_ctor_get(v___x_2430_, 0);
lean_inc(v_val_2431_);
lean_dec_ref_known(v___x_2430_, 1);
v_tag_2432_ = 0;
struct lean_results_1 _res = {v_val_2431_, v_tag_2432_};
return _res;
}
else
{
lean_object* v___x_2433_; lean_object* v___y_2434_; uint8_t v___y_2435_; 
lean_dec(v___x_2430_);
v___x_2433_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3);
lean_inc_ref(v_e_2397_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(v___x_2433_, v_e_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_);
v___y_2434_ = _res.v0;
v___y_2435_ = _res.v1;
}
if (v___y_2435_ == 0)
{
lean_object* v___x_2436_; lean_object* v_cache_2437_; lean_object* v_cacheClosed_2438_; lean_object* v_hasLetCache_2439_; lean_object* v_decls_2440_; lean_object* v_valueMap_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2451_; 
v___x_2436_ = lean_st_ref_take(v_a_2398_);
v_cache_2437_ = lean_ctor_get(v___x_2436_, 0);
v_cacheClosed_2438_ = lean_ctor_get(v___x_2436_, 1);
v_hasLetCache_2439_ = lean_ctor_get(v___x_2436_, 2);
v_decls_2440_ = lean_ctor_get(v___x_2436_, 3);
v_valueMap_2441_ = lean_ctor_get(v___x_2436_, 4);
v_isSharedCheck_2451_ = !lean_is_exclusive(v___x_2436_);
if (v_isSharedCheck_2451_ == 0)
{
v___x_2443_ = v___x_2436_;
v_isShared_2444_ = v_isSharedCheck_2451_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_valueMap_2441_);
lean_inc(v_decls_2440_);
lean_inc(v_hasLetCache_2439_);
lean_inc(v_cacheClosed_2438_);
lean_inc(v_cache_2437_);
lean_dec(v___x_2436_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2451_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v___x_2445_; lean_object* v___x_2447_; 
lean_inc(v___y_2434_);
v___x_2445_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(v_cacheClosed_2438_, v_e_2397_, v___y_2434_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 1, v___x_2445_);
v___x_2447_ = v___x_2443_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v_cache_2437_);
lean_ctor_set(v_reuseFailAlloc_2450_, 1, v___x_2445_);
lean_ctor_set(v_reuseFailAlloc_2450_, 2, v_hasLetCache_2439_);
lean_ctor_set(v_reuseFailAlloc_2450_, 3, v_decls_2440_);
lean_ctor_set(v_reuseFailAlloc_2450_, 4, v_valueMap_2441_);
v___x_2447_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
lean_object* v___x_2448_; uint8_t v_tag_2449_; 
v___x_2448_ = lean_st_ref_put(v_a_2398_, v___x_2447_);
v_tag_2449_ = 0;
struct lean_results_1 _res = {v___y_2434_, v_tag_2449_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_2397_);
struct lean_results_1 _res = {v___y_2434_, v___y_2435_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2452_; 
lean_dec_ref(v_e_2397_);
v_tag_2452_ = 1;
struct lean_results_1 _res = {v___y_2424_, v_tag_2452_};
return _res;
}
}
else
{
lean_object* v_key_2453_; lean_object* v___x_2454_; lean_object* v_cache_2455_; lean_object* v___x_2456_; 
lean_inc_ref(v_e_2397_);
lean_inc_ref(v_xs_2396_);
v_key_2453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_2453_, 0, v_xs_2396_);
lean_ctor_set(v_key_2453_, 1, v_e_2397_);
v___x_2454_ = lean_st_ref_get(v_a_2398_);
v_cache_2455_ = lean_ctor_get(v___x_2454_, 0);
lean_inc_ref(v_cache_2455_);
lean_dec(v___x_2454_);
v___x_2456_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(v_cache_2455_, v_key_2453_);
lean_dec_ref(v_cache_2455_);
if (lean_obj_tag(v___x_2456_) == 1)
{
lean_object* v_val_2457_; uint8_t v_tag_2458_; 
lean_dec_ref_known(v_key_2453_, 2);
lean_dec_ref(v_e_2397_);
lean_dec_ref(v_xs_2396_);
v_val_2457_ = lean_ctor_get(v___x_2456_, 0);
lean_inc(v_val_2457_);
lean_dec_ref_known(v___x_2456_, 1);
v_tag_2458_ = 0;
struct lean_results_1 _res = {v_val_2457_, v_tag_2458_};
return _res;
}
else
{
lean_object* v___y_2459_; uint8_t v___y_2460_; 
lean_dec(v___x_2456_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(v_xs_2396_, v_e_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_);
v___y_2459_ = _res.v0;
v___y_2460_ = _res.v1;
}
if (v___y_2460_ == 0)
{
lean_object* v___x_2461_; lean_object* v_cache_2462_; lean_object* v_cacheClosed_2463_; lean_object* v_hasLetCache_2464_; lean_object* v_decls_2465_; lean_object* v_valueMap_2466_; lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2476_; 
v___x_2461_ = lean_st_ref_take(v_a_2398_);
v_cache_2462_ = lean_ctor_get(v___x_2461_, 0);
v_cacheClosed_2463_ = lean_ctor_get(v___x_2461_, 1);
v_hasLetCache_2464_ = lean_ctor_get(v___x_2461_, 2);
v_decls_2465_ = lean_ctor_get(v___x_2461_, 3);
v_valueMap_2466_ = lean_ctor_get(v___x_2461_, 4);
v_isSharedCheck_2476_ = !lean_is_exclusive(v___x_2461_);
if (v_isSharedCheck_2476_ == 0)
{
v___x_2468_ = v___x_2461_;
v_isShared_2469_ = v_isSharedCheck_2476_;
goto v_resetjp_2467_;
}
else
{
lean_inc(v_valueMap_2466_);
lean_inc(v_decls_2465_);
lean_inc(v_hasLetCache_2464_);
lean_inc(v_cacheClosed_2463_);
lean_inc(v_cache_2462_);
lean_dec(v___x_2461_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2476_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v___x_2470_; lean_object* v___x_2472_; 
lean_inc(v___y_2459_);
v___x_2470_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7___redArg(v_cache_2462_, v_key_2453_, v___y_2459_);
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 0, v___x_2470_);
v___x_2472_ = v___x_2468_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v___x_2470_);
lean_ctor_set(v_reuseFailAlloc_2475_, 1, v_cacheClosed_2463_);
lean_ctor_set(v_reuseFailAlloc_2475_, 2, v_hasLetCache_2464_);
lean_ctor_set(v_reuseFailAlloc_2475_, 3, v_decls_2465_);
lean_ctor_set(v_reuseFailAlloc_2475_, 4, v_valueMap_2466_);
v___x_2472_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
lean_object* v___x_2473_; uint8_t v_tag_2474_; 
v___x_2473_ = lean_st_ref_put(v_a_2398_, v___x_2472_);
v_tag_2474_ = 0;
struct lean_results_1 _res = {v___y_2459_, v_tag_2474_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_key_2453_, 2);
struct lean_results_1 _res = {v___y_2459_, v___y_2460_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___boxed(lean_object* v_xs_2477_, lean_object* v_e_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_){
_start:
{
lean_object* v_res_2487_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2477_, v_e_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_);
v_res_2487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2487_, 0, _res.v0);
}
lean_dec(v_a_2485_);
lean_dec_ref(v_a_2484_);
lean_dec(v_a_2483_);
lean_dec_ref(v_a_2482_);
lean_dec(v_a_2481_);
lean_dec_ref(v_a_2480_);
lean_dec(v_a_2479_);
return v_res_2487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___boxed(lean_object* v_xs_2488_, lean_object* v_e_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_){
_start:
{
lean_object* v_res_2498_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(v_xs_2488_, v_e_2489_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
v_res_2498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2498_, 0, _res.v0);
}
lean_dec(v_a_2496_);
lean_dec_ref(v_a_2495_);
lean_dec(v_a_2494_);
lean_dec_ref(v_a_2493_);
lean_dec(v_a_2492_);
lean_dec_ref(v_a_2491_);
lean_dec(v_a_2490_);
return v_res_2498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5(lean_object* v_00_u03b1_2499_, lean_object* v_msg_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(v_msg_2500_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___boxed(lean_object* v_00_u03b1_2511_, lean_object* v_msg_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_){
_start:
{
lean_object* v_res_2521_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5(v_00_u03b1_2511_, v_msg_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
v_res_2521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2521_, 0, _res.v0);
}
lean_dec(v___y_2519_);
lean_dec_ref(v___y_2518_);
lean_dec(v___y_2517_);
lean_dec_ref(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6(lean_object* v_00_u03b2_2522_, lean_object* v_m_2523_, lean_object* v_a_2524_){
_start:
{
lean_object* v___x_2525_; 
v___x_2525_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(v_m_2523_, v_a_2524_);
return v___x_2525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___boxed(lean_object* v_00_u03b2_2526_, lean_object* v_m_2527_, lean_object* v_a_2528_){
_start:
{
lean_object* v_res_2529_; 
v_res_2529_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6(v_00_u03b2_2526_, v_m_2527_, v_a_2528_);
lean_dec_ref(v_a_2528_);
lean_dec_ref(v_m_2527_);
return v_res_2529_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7(lean_object* v_00_u03b2_2530_, lean_object* v_m_2531_, lean_object* v_a_2532_, lean_object* v_b_2533_){
_start:
{
lean_object* v___x_2534_; 
v___x_2534_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7___redArg(v_m_2531_, v_a_2532_, v_b_2533_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7(lean_object* v_00_u03b2_2535_, lean_object* v_a_2536_, lean_object* v_x_2537_){
_start:
{
lean_object* v___x_2538_; 
v___x_2538_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(v_a_2536_, v_x_2537_);
return v___x_2538_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___boxed(lean_object* v_00_u03b2_2539_, lean_object* v_a_2540_, lean_object* v_x_2541_){
_start:
{
lean_object* v_res_2542_; 
v_res_2542_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7(v_00_u03b2_2539_, v_a_2540_, v_x_2541_);
lean_dec(v_x_2541_);
lean_dec_ref(v_a_2540_);
return v_res_2542_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9(lean_object* v_00_u03b2_2543_, lean_object* v_a_2544_, lean_object* v_x_2545_){
_start:
{
uint8_t v___x_2546_; 
v___x_2546_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(v_a_2544_, v_x_2545_);
return v___x_2546_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___boxed(lean_object* v_00_u03b2_2547_, lean_object* v_a_2548_, lean_object* v_x_2549_){
_start:
{
uint8_t v_res_2550_; lean_object* v_r_2551_; 
v_res_2550_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9(v_00_u03b2_2547_, v_a_2548_, v_x_2549_);
lean_dec(v_x_2549_);
lean_dec_ref(v_a_2548_);
v_r_2551_ = lean_box(v_res_2550_);
return v_r_2551_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10(lean_object* v_00_u03b2_2552_, lean_object* v_data_2553_){
_start:
{
lean_object* v___x_2554_; 
v___x_2554_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10___redArg(v_data_2553_);
return v___x_2554_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11(lean_object* v_00_u03b2_2555_, lean_object* v_a_2556_, lean_object* v_b_2557_, lean_object* v_x_2558_){
_start:
{
lean_object* v___x_2559_; 
v___x_2559_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(v_a_2556_, v_b_2557_, v_x_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11(lean_object* v_00_u03b2_2560_, lean_object* v_i_2561_, lean_object* v_source_2562_, lean_object* v_target_2563_){
_start:
{
lean_object* v___x_2564_; 
v___x_2564_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11___redArg(v_i_2561_, v_source_2562_, v_target_2563_);
return v___x_2564_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_2565_, lean_object* v_x_2566_, lean_object* v_x_2567_){
_start:
{
lean_object* v___x_2568_; 
v___x_2568_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12___redArg(v_x_2566_, v_x_2567_);
return v___x_2568_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2569_; 
v___x_2569_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2569_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(lean_object* v_msg_2570_, uint8_t v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
lean_object* v___x_2574_; lean_object* v___f_2575_; lean_object* v___f_2576_; lean_object* v___f_2577_; lean_object* v___x_8593__overap_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2574_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0);
v___f_2575_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2575_, 0, v___x_2574_);
v___f_2576_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2576_, 0, v___f_2575_);
v___f_2577_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2577_, 0, v___f_2576_);
v___x_8593__overap_2578_ = lean_panic_fn_borrowed(v___f_2577_, v_msg_2570_);
lean_dec_ref(v___f_2577_);
v___x_2579_ = lean_box(v___y_2571_);
lean_inc_ref(v___y_2572_);
v___x_2580_ = lean_apply_3(v___x_8593__overap_2578_, v___x_2579_, v___y_2572_, v___y_2573_);
return v___x_2580_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___boxed(lean_object* v_msg_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_){
_start:
{
uint8_t v___y_12889__boxed_2585_; lean_object* v_res_2586_; 
v___y_12889__boxed_2585_ = lean_unbox(v___y_2582_);
v_res_2586_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v_msg_2581_, v___y_12889__boxed_2585_, v___y_2583_, v___y_2584_);
lean_dec_ref(v___y_2583_);
return v_res_2586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(lean_object* v_idx_2587_, lean_object* v___y_2588_){
_start:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2589_ = l_Lean_Expr_bvar___override(v_idx_2587_);
v___x_2590_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_2589_, v___y_2588_);
return v___x_2590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4(lean_object* v_idx_2591_, uint8_t v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_){
_start:
{
lean_object* v___x_2595_; 
v___x_2595_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v_idx_2591_, v___y_2594_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___boxed(lean_object* v_idx_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_){
_start:
{
uint8_t v___y_12917__boxed_2600_; lean_object* v_res_2601_; 
v___y_12917__boxed_2600_ = lean_unbox(v___y_2597_);
v_res_2601_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4(v_idx_2596_, v___y_12917__boxed_2600_, v___y_2598_, v___y_2599_);
lean_dec_ref(v___y_2598_);
return v_res_2601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(lean_object* v_x_2602_, lean_object* v_t_2603_, lean_object* v_v_2604_, lean_object* v_b_2605_, uint8_t v_nondep_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_){
_start:
{
lean_object* v___y_2615_; lean_object* v___x_2619_; uint8_t v_debug_2620_; 
v___x_2619_ = lean_st_ref_get(v___y_2608_);
v_debug_2620_ = lean_ctor_get_uint8(v___x_2619_, sizeof(void*)*13);
lean_dec(v___x_2619_);
if (v_debug_2620_ == 0)
{
v___y_2615_ = v___y_2608_;
goto v___jp_2614_;
}
else
{
lean_object* v___y_2621_; uint8_t v___y_2622_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2603_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_);
v___y_2621_ = _res.v0;
v___y_2622_ = _res.v1;
}
if (v___y_2622_ == 0)
{
lean_object* v___y_2623_; uint8_t v___y_2624_; 
lean_dec(v___y_2621_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_v_2604_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_);
v___y_2623_ = _res.v0;
v___y_2624_ = _res.v1;
}
if (v___y_2624_ == 0)
{
lean_object* v___y_2625_; uint8_t v___y_2626_; 
lean_dec(v___y_2623_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2605_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_);
v___y_2625_ = _res.v0;
v___y_2626_ = _res.v1;
}
if (v___y_2626_ == 0)
{
lean_dec(v___y_2625_);
v___y_2615_ = v___y_2608_;
goto v___jp_2614_;
}
else
{
uint8_t v_tag_2627_; 
lean_dec_ref(v_b_2605_);
lean_dec_ref(v_v_2604_);
lean_dec_ref(v_t_2603_);
lean_dec(v_x_2602_);
v_tag_2627_ = 1;
struct lean_results_1 _res = {v___y_2625_, v_tag_2627_};
return _res;
}
}
else
{
uint8_t v_tag_2628_; 
lean_dec_ref(v_b_2605_);
lean_dec_ref(v_v_2604_);
lean_dec_ref(v_t_2603_);
lean_dec(v_x_2602_);
v_tag_2628_ = 1;
struct lean_results_1 _res = {v___y_2623_, v_tag_2628_};
return _res;
}
}
else
{
uint8_t v_tag_2629_; 
lean_dec_ref(v_b_2605_);
lean_dec_ref(v_v_2604_);
lean_dec_ref(v_t_2603_);
lean_dec(v_x_2602_);
v_tag_2629_ = 1;
struct lean_results_1 _res = {v___y_2621_, v_tag_2629_};
return _res;
}
}
v___jp_2614_:
{
lean_object* v___x_2616_; 
v___x_2616_ = l_Lean_Expr_letE___override(v_x_2602_, v_t_2603_, v_v_2604_, v_b_2605_, v_nondep_2606_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2616_, v___y_2615_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg___boxed(lean_object* v_x_2630_, lean_object* v_t_2631_, lean_object* v_v_2632_, lean_object* v_b_2633_, lean_object* v_nondep_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_){
_start:
{
uint8_t v_nondep_boxed_2642_; lean_object* v_res_2643_; 
v_nondep_boxed_2642_ = lean_unbox(v_nondep_2634_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_x_2630_, v_t_2631_, v_v_2632_, v_b_2633_, v_nondep_boxed_2642_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_);
v_res_2643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2643_, 0, _res.v0);
}
lean_dec(v___y_2640_);
lean_dec_ref(v___y_2639_);
lean_dec(v___y_2638_);
lean_dec_ref(v___y_2637_);
lean_dec(v___y_2636_);
lean_dec_ref(v___y_2635_);
return v_res_2643_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6(lean_object* v_x_2644_, lean_object* v_t_2645_, lean_object* v_v_2646_, lean_object* v_b_2647_, uint8_t v_nondep_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_x_2644_, v_t_2645_, v_v_2646_, v_b_2647_, v_nondep_2648_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___boxed(lean_object* v_x_2659_, lean_object* v_t_2660_, lean_object* v_v_2661_, lean_object* v_b_2662_, lean_object* v_nondep_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_){
_start:
{
uint8_t v_nondep_boxed_2672_; lean_object* v_res_2673_; 
v_nondep_boxed_2672_ = lean_unbox(v_nondep_2663_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6(v_x_2659_, v_t_2660_, v_v_2661_, v_b_2662_, v_nondep_boxed_2672_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_);
v_res_2673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2673_, 0, _res.v0);
}
lean_dec(v___y_2670_);
lean_dec_ref(v___y_2669_);
lean_dec(v___y_2668_);
lean_dec_ref(v___y_2667_);
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec(v___y_2664_);
return v_res_2673_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(lean_object* v_a_2674_, lean_object* v_x_2675_){
_start:
{
if (!lean_is_scalar(v_x_2675_))
{
lean_object* v_key_2677_; lean_object* v_value_2678_; lean_object* v_tail_2679_; uint8_t v___x_2680_; 
v_key_2677_ = lean_ctor_get(v_x_2675_, 0);
v_value_2678_ = lean_ctor_get(v_x_2675_, 1);
v_tail_2679_ = lean_ctor_get(v_x_2675_, 2);
v___x_2680_ = l_Lean_instBEqFVarId_beq(v_key_2677_, v_a_2674_);
if (v___x_2680_ == 0)
{
v_x_2675_ = v_tail_2679_;
goto _start;
}
else
{
lean_object* v___x_2682_; 
lean_inc(v_value_2678_);
v___x_2682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2682_, 0, v_value_2678_);
return v___x_2682_;
}
}
else
{
lean_object* v___x_2676_; 
v___x_2676_ = lean_box(0);
return v___x_2676_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg___boxed(lean_object* v_a_2683_, lean_object* v_x_2684_){
_start:
{
lean_object* v_res_2685_; 
v_res_2685_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(v_a_2683_, v_x_2684_);
lean_dec(v_x_2684_);
lean_dec(v_a_2683_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(lean_object* v_m_2686_, lean_object* v_a_2687_){
_start:
{
lean_object* v_buckets_2688_; lean_object* v___x_2689_; uint64_t v___x_2690_; uint64_t v___x_2691_; uint64_t v___x_2692_; uint64_t v_fold_2693_; uint64_t v___x_2694_; uint64_t v___x_2695_; uint64_t v___x_2696_; size_t v___x_2697_; size_t v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; size_t v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v_buckets_2688_ = lean_ctor_get(v_m_2686_, 1);
v___x_2689_ = lean_array_get_size(v_buckets_2688_);
v___x_2690_ = l_Lean_instHashableFVarId_hash(v_a_2687_);
v___x_2691_ = 32ULL;
v___x_2692_ = lean_uint64_shift_right(v___x_2690_, v___x_2691_);
v_fold_2693_ = lean_uint64_xor(v___x_2690_, v___x_2692_);
v___x_2694_ = 16ULL;
v___x_2695_ = lean_uint64_shift_right(v_fold_2693_, v___x_2694_);
v___x_2696_ = lean_uint64_xor(v_fold_2693_, v___x_2695_);
v___x_2697_ = lean_uint64_to_usize(v___x_2696_);
v___x_2698_ = lean_usize_of_nat(v___x_2689_);
v___x_2699_ = ((size_t)1ULL);
v___x_2700_ = lean_usize_sub(v___x_2698_, v___x_2699_);
v___x_2701_ = lean_usize_land(v___x_2697_, v___x_2700_);
v___x_2702_ = lean_array_uget_borrowed(v_buckets_2688_, v___x_2701_);
v___x_2703_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(v_a_2687_, v___x_2702_);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg___boxed(lean_object* v_m_2704_, lean_object* v_a_2705_){
_start:
{
lean_object* v_res_2706_; 
v_res_2706_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v_m_2704_, v_a_2705_);
lean_dec(v_a_2705_);
lean_dec_ref(v_m_2704_);
return v_res_2706_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2(void){
_start:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; 
v___x_2709_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__1));
v___x_2710_ = lean_unsigned_to_nat(10u);
v___x_2711_ = lean_unsigned_to_nat(236u);
v___x_2712_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__0));
v___x_2713_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__0));
v___x_2714_ = l_mkPanicMessageWithDecl(v___x_2713_, v___x_2712_, v___x_2711_, v___x_2710_, v___x_2709_);
return v___x_2714_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(lean_object* v___x_2715_, lean_object* v_i_2716_, lean_object* v_e_2717_, lean_object* v_offset_2718_, lean_object* v_a_2719_, uint8_t v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_){
_start:
{
switch(lean_ptr_tag(v_e_2717_))
{
case 5:
{
lean_object* v_fn_2723_; lean_object* v_arg_2724_; lean_object* v___x_2725_; 
v_fn_2723_ = lean_ctor_get(v_e_2717_, 0);
v_arg_2724_ = lean_ctor_get(v_e_2717_, 1);
lean_inc(v_offset_2718_);
lean_inc_ref(v_fn_2723_);
v___x_2725_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_fn_2723_, v_offset_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
if (lean_ptr_tag(v___x_2725_) == 0)
{
lean_object* v_a_2726_; lean_object* v_a_2727_; lean_object* v_fst_2728_; lean_object* v_snd_2729_; lean_object* v___x_2730_; 
v_a_2726_ = lean_ctor_get(v___x_2725_, 0);
lean_inc(v_a_2726_);
v_a_2727_ = lean_ctor_get(v___x_2725_, 1);
lean_inc(v_a_2727_);
lean_dec_ref_known(v___x_2725_, 2);
v_fst_2728_ = lean_ctor_get(v_a_2726_, 0);
lean_inc(v_fst_2728_);
v_snd_2729_ = lean_ctor_get(v_a_2726_, 1);
lean_inc(v_snd_2729_);
lean_dec(v_a_2726_);
lean_inc_ref(v_arg_2724_);
v___x_2730_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_arg_2724_, v_offset_2718_, v_snd_2729_, v_a_2720_, v_a_2721_, v_a_2727_);
if (lean_ptr_tag(v___x_2730_) == 0)
{
lean_object* v_a_2731_; lean_object* v_a_2732_; lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2756_; 
v_a_2731_ = lean_ctor_get(v___x_2730_, 0);
v_a_2732_ = lean_ctor_get(v___x_2730_, 1);
v_isSharedCheck_2756_ = !lean_is_exclusive(v___x_2730_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2734_ = v___x_2730_;
v_isShared_2735_ = v_isSharedCheck_2756_;
goto v_resetjp_2733_;
}
else
{
lean_inc(v_a_2732_);
lean_inc(v_a_2731_);
lean_dec(v___x_2730_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2756_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v_fst_2736_; lean_object* v_snd_2737_; lean_object* v___x_2739_; uint8_t v_isShared_2740_; uint8_t v_isSharedCheck_2755_; 
v_fst_2736_ = lean_ctor_get(v_a_2731_, 0);
v_snd_2737_ = lean_ctor_get(v_a_2731_, 1);
v_isSharedCheck_2755_ = !lean_is_exclusive(v_a_2731_);
if (v_isSharedCheck_2755_ == 0)
{
v___x_2739_ = v_a_2731_;
v_isShared_2740_ = v_isSharedCheck_2755_;
goto v_resetjp_2738_;
}
else
{
lean_inc(v_snd_2737_);
lean_inc(v_fst_2736_);
lean_dec(v_a_2731_);
v___x_2739_ = lean_box(0);
v_isShared_2740_ = v_isSharedCheck_2755_;
goto v_resetjp_2738_;
}
v_resetjp_2738_:
{
size_t v___x_2741_; size_t v___x_2742_; uint8_t v___x_2743_; 
v___x_2741_ = lean_ptr_addr(v_fn_2723_);
v___x_2742_ = lean_ptr_addr(v_fst_2728_);
v___x_2743_ = lean_usize_dec_eq(v___x_2741_, v___x_2742_);
if (v___x_2743_ == 0)
{
lean_object* v___x_2744_; 
lean_del_object(v___x_2739_);
lean_del_object(v___x_2734_);
lean_dec_ref_known(v_e_2717_, 2);
v___x_2744_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_2728_, v_fst_2736_, v_snd_2737_, v_a_2720_, v_a_2721_, v_a_2732_);
return v___x_2744_;
}
else
{
size_t v___x_2745_; size_t v___x_2746_; uint8_t v___x_2747_; 
v___x_2745_ = lean_ptr_addr(v_arg_2724_);
v___x_2746_ = lean_ptr_addr(v_fst_2736_);
v___x_2747_ = lean_usize_dec_eq(v___x_2745_, v___x_2746_);
if (v___x_2747_ == 0)
{
lean_object* v___x_2748_; 
lean_del_object(v___x_2739_);
lean_del_object(v___x_2734_);
lean_dec_ref_known(v_e_2717_, 2);
v___x_2748_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_2728_, v_fst_2736_, v_snd_2737_, v_a_2720_, v_a_2721_, v_a_2732_);
return v___x_2748_;
}
else
{
lean_object* v___x_2750_; 
lean_dec(v_fst_2736_);
lean_dec(v_fst_2728_);
if (v_isShared_2740_ == 0)
{
lean_ctor_set(v___x_2739_, 0, v_e_2717_);
v___x_2750_ = v___x_2739_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2754_; 
v_reuseFailAlloc_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2754_, 0, v_e_2717_);
lean_ctor_set(v_reuseFailAlloc_2754_, 1, v_snd_2737_);
v___x_2750_ = v_reuseFailAlloc_2754_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
lean_object* v___x_2752_; 
if (v_isShared_2735_ == 0)
{
lean_ctor_set(v___x_2734_, 0, v___x_2750_);
v___x_2752_ = v___x_2734_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v___x_2750_);
lean_ctor_set(v_reuseFailAlloc_2753_, 1, v_a_2732_);
v___x_2752_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
return v___x_2752_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2728_);
lean_dec_ref_known(v_e_2717_, 2);
return v___x_2730_;
}
}
else
{
lean_dec_ref_known(v_e_2717_, 2);
lean_dec(v_offset_2718_);
return v___x_2725_;
}
}
case 6:
{
lean_object* v_binderName_2757_; lean_object* v_binderType_2758_; lean_object* v_body_2759_; uint8_t v_binderInfo_2760_; lean_object* v___x_2761_; 
v_binderName_2757_ = lean_ctor_get(v_e_2717_, 0);
v_binderType_2758_ = lean_ctor_get(v_e_2717_, 1);
v_body_2759_ = lean_ctor_get(v_e_2717_, 2);
v_binderInfo_2760_ = lean_ctor_get_uint8(v_e_2717_, sizeof(void*)*3 + 8);
lean_inc(v_offset_2718_);
lean_inc_ref(v_binderType_2758_);
v___x_2761_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_binderType_2758_, v_offset_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
if (lean_ptr_tag(v___x_2761_) == 0)
{
lean_object* v_a_2762_; lean_object* v_a_2763_; lean_object* v_fst_2764_; lean_object* v_snd_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; 
v_a_2762_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_a_2762_);
v_a_2763_ = lean_ctor_get(v___x_2761_, 1);
lean_inc(v_a_2763_);
lean_dec_ref_known(v___x_2761_, 2);
v_fst_2764_ = lean_ctor_get(v_a_2762_, 0);
lean_inc(v_fst_2764_);
v_snd_2765_ = lean_ctor_get(v_a_2762_, 1);
lean_inc(v_snd_2765_);
lean_dec(v_a_2762_);
v___x_2766_ = lean_unsigned_to_nat(1u);
v___x_2767_ = lean_nat_add(v_offset_2718_, v___x_2766_);
lean_dec(v_offset_2718_);
lean_inc_ref(v_body_2759_);
v___x_2768_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_body_2759_, v___x_2767_, v_snd_2765_, v_a_2720_, v_a_2721_, v_a_2763_);
if (lean_ptr_tag(v___x_2768_) == 0)
{
lean_object* v_a_2769_; lean_object* v_a_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2794_; 
v_a_2769_ = lean_ctor_get(v___x_2768_, 0);
v_a_2770_ = lean_ctor_get(v___x_2768_, 1);
v_isSharedCheck_2794_ = !lean_is_exclusive(v___x_2768_);
if (v_isSharedCheck_2794_ == 0)
{
v___x_2772_ = v___x_2768_;
v_isShared_2773_ = v_isSharedCheck_2794_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_a_2770_);
lean_inc(v_a_2769_);
lean_dec(v___x_2768_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2794_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
lean_object* v_fst_2774_; lean_object* v_snd_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2793_; 
v_fst_2774_ = lean_ctor_get(v_a_2769_, 0);
v_snd_2775_ = lean_ctor_get(v_a_2769_, 1);
v_isSharedCheck_2793_ = !lean_is_exclusive(v_a_2769_);
if (v_isSharedCheck_2793_ == 0)
{
v___x_2777_ = v_a_2769_;
v_isShared_2778_ = v_isSharedCheck_2793_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_snd_2775_);
lean_inc(v_fst_2774_);
lean_dec(v_a_2769_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2793_;
goto v_resetjp_2776_;
}
v_resetjp_2776_:
{
size_t v___x_2779_; size_t v___x_2780_; uint8_t v___x_2781_; 
v___x_2779_ = lean_ptr_addr(v_binderType_2758_);
v___x_2780_ = lean_ptr_addr(v_fst_2764_);
v___x_2781_ = lean_usize_dec_eq(v___x_2779_, v___x_2780_);
if (v___x_2781_ == 0)
{
lean_object* v___x_2782_; 
lean_inc(v_binderName_2757_);
lean_del_object(v___x_2777_);
lean_del_object(v___x_2772_);
lean_dec_ref_known(v_e_2717_, 3);
v___x_2782_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_2757_, v_binderInfo_2760_, v_fst_2764_, v_fst_2774_, v_snd_2775_, v_a_2720_, v_a_2721_, v_a_2770_);
return v___x_2782_;
}
else
{
size_t v___x_2783_; size_t v___x_2784_; uint8_t v___x_2785_; 
v___x_2783_ = lean_ptr_addr(v_body_2759_);
v___x_2784_ = lean_ptr_addr(v_fst_2774_);
v___x_2785_ = lean_usize_dec_eq(v___x_2783_, v___x_2784_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; 
lean_inc(v_binderName_2757_);
lean_del_object(v___x_2777_);
lean_del_object(v___x_2772_);
lean_dec_ref_known(v_e_2717_, 3);
v___x_2786_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_2757_, v_binderInfo_2760_, v_fst_2764_, v_fst_2774_, v_snd_2775_, v_a_2720_, v_a_2721_, v_a_2770_);
return v___x_2786_;
}
else
{
lean_object* v___x_2788_; 
lean_dec(v_fst_2774_);
lean_dec(v_fst_2764_);
if (v_isShared_2778_ == 0)
{
lean_ctor_set(v___x_2777_, 0, v_e_2717_);
v___x_2788_ = v___x_2777_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2792_; 
v_reuseFailAlloc_2792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2792_, 0, v_e_2717_);
lean_ctor_set(v_reuseFailAlloc_2792_, 1, v_snd_2775_);
v___x_2788_ = v_reuseFailAlloc_2792_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
lean_object* v___x_2790_; 
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 0, v___x_2788_);
v___x_2790_ = v___x_2772_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2791_; 
v_reuseFailAlloc_2791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2791_, 0, v___x_2788_);
lean_ctor_set(v_reuseFailAlloc_2791_, 1, v_a_2770_);
v___x_2790_ = v_reuseFailAlloc_2791_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
return v___x_2790_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2764_);
lean_dec_ref_known(v_e_2717_, 3);
return v___x_2768_;
}
}
else
{
lean_dec_ref_known(v_e_2717_, 3);
lean_dec(v_offset_2718_);
return v___x_2761_;
}
}
case 7:
{
lean_object* v_binderName_2795_; lean_object* v_binderType_2796_; lean_object* v_body_2797_; uint8_t v_binderInfo_2798_; lean_object* v___x_2799_; 
v_binderName_2795_ = lean_ctor_get(v_e_2717_, 0);
v_binderType_2796_ = lean_ctor_get(v_e_2717_, 1);
v_body_2797_ = lean_ctor_get(v_e_2717_, 2);
v_binderInfo_2798_ = lean_ctor_get_uint8(v_e_2717_, sizeof(void*)*3 + 8);
lean_inc(v_offset_2718_);
lean_inc_ref(v_binderType_2796_);
v___x_2799_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_binderType_2796_, v_offset_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
if (lean_ptr_tag(v___x_2799_) == 0)
{
lean_object* v_a_2800_; lean_object* v_a_2801_; lean_object* v_fst_2802_; lean_object* v_snd_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; 
v_a_2800_ = lean_ctor_get(v___x_2799_, 0);
lean_inc(v_a_2800_);
v_a_2801_ = lean_ctor_get(v___x_2799_, 1);
lean_inc(v_a_2801_);
lean_dec_ref_known(v___x_2799_, 2);
v_fst_2802_ = lean_ctor_get(v_a_2800_, 0);
lean_inc(v_fst_2802_);
v_snd_2803_ = lean_ctor_get(v_a_2800_, 1);
lean_inc(v_snd_2803_);
lean_dec(v_a_2800_);
v___x_2804_ = lean_unsigned_to_nat(1u);
v___x_2805_ = lean_nat_add(v_offset_2718_, v___x_2804_);
lean_dec(v_offset_2718_);
lean_inc_ref(v_body_2797_);
v___x_2806_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_body_2797_, v___x_2805_, v_snd_2803_, v_a_2720_, v_a_2721_, v_a_2801_);
if (lean_ptr_tag(v___x_2806_) == 0)
{
lean_object* v_a_2807_; lean_object* v_a_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2832_; 
v_a_2807_ = lean_ctor_get(v___x_2806_, 0);
v_a_2808_ = lean_ctor_get(v___x_2806_, 1);
v_isSharedCheck_2832_ = !lean_is_exclusive(v___x_2806_);
if (v_isSharedCheck_2832_ == 0)
{
v___x_2810_ = v___x_2806_;
v_isShared_2811_ = v_isSharedCheck_2832_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_a_2808_);
lean_inc(v_a_2807_);
lean_dec(v___x_2806_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2832_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
lean_object* v_fst_2812_; lean_object* v_snd_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2831_; 
v_fst_2812_ = lean_ctor_get(v_a_2807_, 0);
v_snd_2813_ = lean_ctor_get(v_a_2807_, 1);
v_isSharedCheck_2831_ = !lean_is_exclusive(v_a_2807_);
if (v_isSharedCheck_2831_ == 0)
{
v___x_2815_ = v_a_2807_;
v_isShared_2816_ = v_isSharedCheck_2831_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_snd_2813_);
lean_inc(v_fst_2812_);
lean_dec(v_a_2807_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2831_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
size_t v___x_2817_; size_t v___x_2818_; uint8_t v___x_2819_; 
v___x_2817_ = lean_ptr_addr(v_binderType_2796_);
v___x_2818_ = lean_ptr_addr(v_fst_2802_);
v___x_2819_ = lean_usize_dec_eq(v___x_2817_, v___x_2818_);
if (v___x_2819_ == 0)
{
lean_object* v___x_2820_; 
lean_inc(v_binderName_2795_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2810_);
lean_dec_ref_known(v_e_2717_, 3);
v___x_2820_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_2795_, v_binderInfo_2798_, v_fst_2802_, v_fst_2812_, v_snd_2813_, v_a_2720_, v_a_2721_, v_a_2808_);
return v___x_2820_;
}
else
{
size_t v___x_2821_; size_t v___x_2822_; uint8_t v___x_2823_; 
v___x_2821_ = lean_ptr_addr(v_body_2797_);
v___x_2822_ = lean_ptr_addr(v_fst_2812_);
v___x_2823_ = lean_usize_dec_eq(v___x_2821_, v___x_2822_);
if (v___x_2823_ == 0)
{
lean_object* v___x_2824_; 
lean_inc(v_binderName_2795_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2810_);
lean_dec_ref_known(v_e_2717_, 3);
v___x_2824_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_2795_, v_binderInfo_2798_, v_fst_2802_, v_fst_2812_, v_snd_2813_, v_a_2720_, v_a_2721_, v_a_2808_);
return v___x_2824_;
}
else
{
lean_object* v___x_2826_; 
lean_dec(v_fst_2812_);
lean_dec(v_fst_2802_);
if (v_isShared_2816_ == 0)
{
lean_ctor_set(v___x_2815_, 0, v_e_2717_);
v___x_2826_ = v___x_2815_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v_e_2717_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_snd_2813_);
v___x_2826_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
lean_object* v___x_2828_; 
if (v_isShared_2811_ == 0)
{
lean_ctor_set(v___x_2810_, 0, v___x_2826_);
v___x_2828_ = v___x_2810_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2826_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v_a_2808_);
v___x_2828_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
return v___x_2828_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2802_);
lean_dec_ref_known(v_e_2717_, 3);
return v___x_2806_;
}
}
else
{
lean_dec_ref_known(v_e_2717_, 3);
lean_dec(v_offset_2718_);
return v___x_2799_;
}
}
case 8:
{
lean_object* v_declName_2833_; lean_object* v_type_2834_; lean_object* v_value_2835_; lean_object* v_body_2836_; uint8_t v_nondep_2837_; lean_object* v___x_2838_; 
v_declName_2833_ = lean_ctor_get(v_e_2717_, 0);
v_type_2834_ = lean_ctor_get(v_e_2717_, 1);
v_value_2835_ = lean_ctor_get(v_e_2717_, 2);
v_body_2836_ = lean_ctor_get(v_e_2717_, 3);
v_nondep_2837_ = lean_ctor_get_uint8(v_e_2717_, sizeof(void*)*4 + 8);
lean_inc(v_offset_2718_);
lean_inc_ref(v_type_2834_);
v___x_2838_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_type_2834_, v_offset_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
if (lean_ptr_tag(v___x_2838_) == 0)
{
lean_object* v_a_2839_; lean_object* v_a_2840_; lean_object* v_fst_2841_; lean_object* v_snd_2842_; lean_object* v___x_2843_; 
v_a_2839_ = lean_ctor_get(v___x_2838_, 0);
lean_inc(v_a_2839_);
v_a_2840_ = lean_ctor_get(v___x_2838_, 1);
lean_inc(v_a_2840_);
lean_dec_ref_known(v___x_2838_, 2);
v_fst_2841_ = lean_ctor_get(v_a_2839_, 0);
lean_inc(v_fst_2841_);
v_snd_2842_ = lean_ctor_get(v_a_2839_, 1);
lean_inc(v_snd_2842_);
lean_dec(v_a_2839_);
lean_inc(v_offset_2718_);
lean_inc_ref(v_value_2835_);
v___x_2843_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_value_2835_, v_offset_2718_, v_snd_2842_, v_a_2720_, v_a_2721_, v_a_2840_);
if (lean_ptr_tag(v___x_2843_) == 0)
{
lean_object* v_a_2844_; lean_object* v_a_2845_; lean_object* v_fst_2846_; lean_object* v_snd_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; 
v_a_2844_ = lean_ctor_get(v___x_2843_, 0);
lean_inc(v_a_2844_);
v_a_2845_ = lean_ctor_get(v___x_2843_, 1);
lean_inc(v_a_2845_);
lean_dec_ref_known(v___x_2843_, 2);
v_fst_2846_ = lean_ctor_get(v_a_2844_, 0);
lean_inc(v_fst_2846_);
v_snd_2847_ = lean_ctor_get(v_a_2844_, 1);
lean_inc(v_snd_2847_);
lean_dec(v_a_2844_);
v___x_2848_ = lean_unsigned_to_nat(1u);
v___x_2849_ = lean_nat_add(v_offset_2718_, v___x_2848_);
lean_dec(v_offset_2718_);
lean_inc_ref(v_body_2836_);
v___x_2850_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_body_2836_, v___x_2849_, v_snd_2847_, v_a_2720_, v_a_2721_, v_a_2845_);
if (lean_ptr_tag(v___x_2850_) == 0)
{
lean_object* v_a_2851_; lean_object* v_a_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2880_; 
v_a_2851_ = lean_ctor_get(v___x_2850_, 0);
v_a_2852_ = lean_ctor_get(v___x_2850_, 1);
v_isSharedCheck_2880_ = !lean_is_exclusive(v___x_2850_);
if (v_isSharedCheck_2880_ == 0)
{
v___x_2854_ = v___x_2850_;
v_isShared_2855_ = v_isSharedCheck_2880_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_a_2852_);
lean_inc(v_a_2851_);
lean_dec(v___x_2850_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2880_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
lean_object* v_fst_2856_; lean_object* v_snd_2857_; lean_object* v___x_2859_; uint8_t v_isShared_2860_; uint8_t v_isSharedCheck_2879_; 
v_fst_2856_ = lean_ctor_get(v_a_2851_, 0);
v_snd_2857_ = lean_ctor_get(v_a_2851_, 1);
v_isSharedCheck_2879_ = !lean_is_exclusive(v_a_2851_);
if (v_isSharedCheck_2879_ == 0)
{
v___x_2859_ = v_a_2851_;
v_isShared_2860_ = v_isSharedCheck_2879_;
goto v_resetjp_2858_;
}
else
{
lean_inc(v_snd_2857_);
lean_inc(v_fst_2856_);
lean_dec(v_a_2851_);
v___x_2859_ = lean_box(0);
v_isShared_2860_ = v_isSharedCheck_2879_;
goto v_resetjp_2858_;
}
v_resetjp_2858_:
{
size_t v___x_2861_; size_t v___x_2862_; uint8_t v___x_2863_; 
v___x_2861_ = lean_ptr_addr(v_type_2834_);
v___x_2862_ = lean_ptr_addr(v_fst_2841_);
v___x_2863_ = lean_usize_dec_eq(v___x_2861_, v___x_2862_);
if (v___x_2863_ == 0)
{
lean_object* v___x_2864_; 
lean_inc(v_declName_2833_);
lean_del_object(v___x_2859_);
lean_del_object(v___x_2854_);
lean_dec_ref_known(v_e_2717_, 4);
v___x_2864_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_2833_, v_fst_2841_, v_fst_2846_, v_fst_2856_, v_nondep_2837_, v_snd_2857_, v_a_2720_, v_a_2721_, v_a_2852_);
return v___x_2864_;
}
else
{
size_t v___x_2865_; size_t v___x_2866_; uint8_t v___x_2867_; 
v___x_2865_ = lean_ptr_addr(v_value_2835_);
v___x_2866_ = lean_ptr_addr(v_fst_2846_);
v___x_2867_ = lean_usize_dec_eq(v___x_2865_, v___x_2866_);
if (v___x_2867_ == 0)
{
lean_object* v___x_2868_; 
lean_inc(v_declName_2833_);
lean_del_object(v___x_2859_);
lean_del_object(v___x_2854_);
lean_dec_ref_known(v_e_2717_, 4);
v___x_2868_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_2833_, v_fst_2841_, v_fst_2846_, v_fst_2856_, v_nondep_2837_, v_snd_2857_, v_a_2720_, v_a_2721_, v_a_2852_);
return v___x_2868_;
}
else
{
size_t v___x_2869_; size_t v___x_2870_; uint8_t v___x_2871_; 
v___x_2869_ = lean_ptr_addr(v_body_2836_);
v___x_2870_ = lean_ptr_addr(v_fst_2856_);
v___x_2871_ = lean_usize_dec_eq(v___x_2869_, v___x_2870_);
if (v___x_2871_ == 0)
{
lean_object* v___x_2872_; 
lean_inc(v_declName_2833_);
lean_del_object(v___x_2859_);
lean_del_object(v___x_2854_);
lean_dec_ref_known(v_e_2717_, 4);
v___x_2872_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_2833_, v_fst_2841_, v_fst_2846_, v_fst_2856_, v_nondep_2837_, v_snd_2857_, v_a_2720_, v_a_2721_, v_a_2852_);
return v___x_2872_;
}
else
{
lean_object* v___x_2874_; 
lean_dec(v_fst_2856_);
lean_dec(v_fst_2846_);
lean_dec(v_fst_2841_);
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 0, v_e_2717_);
v___x_2874_ = v___x_2859_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v_e_2717_);
lean_ctor_set(v_reuseFailAlloc_2878_, 1, v_snd_2857_);
v___x_2874_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
lean_object* v___x_2876_; 
if (v_isShared_2855_ == 0)
{
lean_ctor_set(v___x_2854_, 0, v___x_2874_);
v___x_2876_ = v___x_2854_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v___x_2874_);
lean_ctor_set(v_reuseFailAlloc_2877_, 1, v_a_2852_);
v___x_2876_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
return v___x_2876_;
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
lean_dec(v_fst_2846_);
lean_dec(v_fst_2841_);
lean_dec_ref_known(v_e_2717_, 4);
return v___x_2850_;
}
}
else
{
lean_dec(v_fst_2841_);
lean_dec_ref_known(v_e_2717_, 4);
lean_dec(v_offset_2718_);
return v___x_2843_;
}
}
else
{
lean_dec_ref_known(v_e_2717_, 4);
lean_dec(v_offset_2718_);
return v___x_2838_;
}
}
case 10:
{
lean_object* v_data_2881_; lean_object* v_expr_2882_; lean_object* v___x_2883_; 
v_data_2881_ = lean_ctor_get(v_e_2717_, 0);
v_expr_2882_ = lean_ctor_get(v_e_2717_, 1);
lean_inc_ref(v_expr_2882_);
v___x_2883_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_expr_2882_, v_offset_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
if (lean_ptr_tag(v___x_2883_) == 0)
{
lean_object* v_a_2884_; lean_object* v_a_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2905_; 
v_a_2884_ = lean_ctor_get(v___x_2883_, 0);
v_a_2885_ = lean_ctor_get(v___x_2883_, 1);
v_isSharedCheck_2905_ = !lean_is_exclusive(v___x_2883_);
if (v_isSharedCheck_2905_ == 0)
{
v___x_2887_ = v___x_2883_;
v_isShared_2888_ = v_isSharedCheck_2905_;
goto v_resetjp_2886_;
}
else
{
lean_inc(v_a_2885_);
lean_inc(v_a_2884_);
lean_dec(v___x_2883_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2905_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v_fst_2889_; lean_object* v_snd_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2904_; 
v_fst_2889_ = lean_ctor_get(v_a_2884_, 0);
v_snd_2890_ = lean_ctor_get(v_a_2884_, 1);
v_isSharedCheck_2904_ = !lean_is_exclusive(v_a_2884_);
if (v_isSharedCheck_2904_ == 0)
{
v___x_2892_ = v_a_2884_;
v_isShared_2893_ = v_isSharedCheck_2904_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_snd_2890_);
lean_inc(v_fst_2889_);
lean_dec(v_a_2884_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2904_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
size_t v___x_2894_; size_t v___x_2895_; uint8_t v___x_2896_; 
v___x_2894_ = lean_ptr_addr(v_expr_2882_);
v___x_2895_ = lean_ptr_addr(v_fst_2889_);
v___x_2896_ = lean_usize_dec_eq(v___x_2894_, v___x_2895_);
if (v___x_2896_ == 0)
{
lean_object* v___x_2897_; 
lean_inc(v_data_2881_);
lean_del_object(v___x_2892_);
lean_del_object(v___x_2887_);
lean_dec_ref_known(v_e_2717_, 2);
v___x_2897_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(v_data_2881_, v_fst_2889_, v_snd_2890_, v_a_2720_, v_a_2721_, v_a_2885_);
return v___x_2897_;
}
else
{
lean_object* v___x_2899_; 
lean_dec(v_fst_2889_);
if (v_isShared_2893_ == 0)
{
lean_ctor_set(v___x_2892_, 0, v_e_2717_);
v___x_2899_ = v___x_2892_;
goto v_reusejp_2898_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v_e_2717_);
lean_ctor_set(v_reuseFailAlloc_2903_, 1, v_snd_2890_);
v___x_2899_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2898_;
}
v_reusejp_2898_:
{
lean_object* v___x_2901_; 
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 0, v___x_2899_);
v___x_2901_ = v___x_2887_;
goto v_reusejp_2900_;
}
else
{
lean_object* v_reuseFailAlloc_2902_; 
v_reuseFailAlloc_2902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2902_, 0, v___x_2899_);
lean_ctor_set(v_reuseFailAlloc_2902_, 1, v_a_2885_);
v___x_2901_ = v_reuseFailAlloc_2902_;
goto v_reusejp_2900_;
}
v_reusejp_2900_:
{
return v___x_2901_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2717_, 2);
return v___x_2883_;
}
}
case 11:
{
lean_object* v_typeName_2906_; lean_object* v_idx_2907_; lean_object* v_struct_2908_; lean_object* v___x_2909_; 
v_typeName_2906_ = lean_ctor_get(v_e_2717_, 0);
v_idx_2907_ = lean_ctor_get(v_e_2717_, 1);
v_struct_2908_ = lean_ctor_get(v_e_2717_, 2);
lean_inc_ref(v_struct_2908_);
v___x_2909_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2715_, v_i_2716_, v_struct_2908_, v_offset_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
if (lean_ptr_tag(v___x_2909_) == 0)
{
lean_object* v_a_2910_; lean_object* v_a_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2931_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
v_a_2911_ = lean_ctor_get(v___x_2909_, 1);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2909_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2913_ = v___x_2909_;
v_isShared_2914_ = v_isSharedCheck_2931_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_a_2911_);
lean_inc(v_a_2910_);
lean_dec(v___x_2909_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2931_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v_fst_2915_; lean_object* v_snd_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2930_; 
v_fst_2915_ = lean_ctor_get(v_a_2910_, 0);
v_snd_2916_ = lean_ctor_get(v_a_2910_, 1);
v_isSharedCheck_2930_ = !lean_is_exclusive(v_a_2910_);
if (v_isSharedCheck_2930_ == 0)
{
v___x_2918_ = v_a_2910_;
v_isShared_2919_ = v_isSharedCheck_2930_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_snd_2916_);
lean_inc(v_fst_2915_);
lean_dec(v_a_2910_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2930_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
size_t v___x_2920_; size_t v___x_2921_; uint8_t v___x_2922_; 
v___x_2920_ = lean_ptr_addr(v_struct_2908_);
v___x_2921_ = lean_ptr_addr(v_fst_2915_);
v___x_2922_ = lean_usize_dec_eq(v___x_2920_, v___x_2921_);
if (v___x_2922_ == 0)
{
lean_object* v___x_2923_; 
lean_inc(v_idx_2907_);
lean_inc(v_typeName_2906_);
lean_del_object(v___x_2918_);
lean_del_object(v___x_2913_);
lean_dec_ref_known(v_e_2717_, 3);
v___x_2923_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(v_typeName_2906_, v_idx_2907_, v_fst_2915_, v_snd_2916_, v_a_2720_, v_a_2721_, v_a_2911_);
return v___x_2923_;
}
else
{
lean_object* v___x_2925_; 
lean_dec(v_fst_2915_);
if (v_isShared_2919_ == 0)
{
lean_ctor_set(v___x_2918_, 0, v_e_2717_);
v___x_2925_ = v___x_2918_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v_e_2717_);
lean_ctor_set(v_reuseFailAlloc_2929_, 1, v_snd_2916_);
v___x_2925_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
lean_object* v___x_2927_; 
if (v_isShared_2914_ == 0)
{
lean_ctor_set(v___x_2913_, 0, v___x_2925_);
v___x_2927_ = v___x_2913_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2928_, 1, v_a_2911_);
v___x_2927_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
return v___x_2927_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2717_, 3);
return v___x_2909_;
}
}
default: 
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
lean_dec(v_offset_2718_);
lean_dec_ref(v_e_2717_);
v___x_2932_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3);
v___x_2933_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(v___x_2932_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
return v___x_2933_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(lean_object* v___x_2934_, lean_object* v_i_2935_, lean_object* v_e_2936_, lean_object* v_offset_2937_, lean_object* v_a_2938_, uint8_t v_a_2939_, lean_object* v_a_2940_, lean_object* v_a_2941_){
_start:
{
lean_object* v_key_2942_; lean_object* v_a_2944_; lean_object* v___x_2957_; 
lean_inc(v_offset_2937_);
lean_inc_ref(v_e_2936_);
v_key_2942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_2942_, 0, v_e_2936_);
lean_ctor_set(v_key_2942_, 1, v_offset_2937_);
v___x_2957_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_a_2938_, v_key_2942_);
if (lean_obj_tag(v___x_2957_) == 1)
{
lean_object* v_val_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
lean_dec_ref_known(v_key_2942_, 2);
lean_dec(v_offset_2937_);
lean_dec_ref(v_e_2936_);
v_val_2958_ = lean_ctor_get(v___x_2957_, 0);
lean_inc(v_val_2958_);
lean_dec_ref_known(v___x_2957_, 1);
v___x_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2959_, 0, v_val_2958_);
lean_ctor_set(v___x_2959_, 1, v_a_2938_);
v___x_2960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2959_);
lean_ctor_set(v___x_2960_, 1, v_a_2941_);
return v___x_2960_;
}
else
{
lean_dec(v___x_2957_);
switch(lean_ptr_tag(v_e_2936_))
{
case 1:
{
lean_object* v_fvarId_2961_; lean_object* v___x_2962_; 
v_fvarId_2961_ = lean_ctor_get(v_e_2936_, 0);
v___x_2962_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v___x_2934_, v_fvarId_2961_);
if (lean_obj_tag(v___x_2962_) == 1)
{
lean_object* v_val_2963_; uint8_t v___x_2964_; 
v_val_2963_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_val_2963_);
lean_dec_ref_known(v___x_2962_, 1);
v___x_2964_ = lean_nat_dec_lt(v_val_2963_, v_i_2935_);
if (v___x_2964_ == 0)
{
lean_object* v___x_2965_; lean_object* v___x_2966_; 
lean_dec(v_val_2963_);
v___x_2965_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2);
v___x_2966_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v___x_2965_, v_a_2939_, v_a_2940_, v_a_2941_);
if (lean_ptr_tag(v___x_2966_) == 0)
{
lean_object* v_a_2967_; 
v_a_2967_ = lean_ctor_get(v___x_2966_, 0);
if (lean_obj_tag(v_a_2967_) == 1)
{
lean_object* v_a_2968_; lean_object* v_val_2969_; lean_object* v___x_2970_; 
lean_inc_ref(v_a_2967_);
lean_dec_ref_known(v_e_2936_, 1);
lean_dec(v_offset_2937_);
v_a_2968_ = lean_ctor_get(v___x_2966_, 1);
lean_inc(v_a_2968_);
lean_dec_ref_known(v___x_2966_, 2);
v_val_2969_ = lean_ctor_get(v_a_2967_, 0);
lean_inc(v_val_2969_);
lean_dec_ref_known(v_a_2967_, 1);
v___x_2970_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_val_2969_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2968_);
return v___x_2970_;
}
else
{
lean_object* v_a_2971_; 
v_a_2971_ = lean_ctor_get(v___x_2966_, 1);
lean_inc(v_a_2971_);
lean_dec_ref_known(v___x_2966_, 2);
v_a_2944_ = v_a_2971_;
goto v___jp_2943_;
}
}
else
{
lean_object* v_a_2972_; lean_object* v_a_2973_; lean_object* v___x_2975_; uint8_t v_isShared_2976_; uint8_t v_isSharedCheck_2980_; 
lean_dec_ref_known(v_e_2936_, 1);
lean_dec_ref_known(v_key_2942_, 2);
lean_dec_ref(v_a_2938_);
lean_dec(v_offset_2937_);
v_a_2972_ = lean_ctor_get(v___x_2966_, 0);
v_a_2973_ = lean_ctor_get(v___x_2966_, 1);
v_isSharedCheck_2980_ = !lean_is_exclusive(v___x_2966_);
if (v_isSharedCheck_2980_ == 0)
{
v___x_2975_ = v___x_2966_;
v_isShared_2976_ = v_isSharedCheck_2980_;
goto v_resetjp_2974_;
}
else
{
lean_inc(v_a_2973_);
lean_inc(v_a_2972_);
lean_dec(v___x_2966_);
v___x_2975_ = lean_box(0);
v_isShared_2976_ = v_isSharedCheck_2980_;
goto v_resetjp_2974_;
}
v_resetjp_2974_:
{
lean_object* v___x_2978_; 
if (v_isShared_2976_ == 0)
{
v___x_2978_ = v___x_2975_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v_a_2972_);
lean_ctor_set(v_reuseFailAlloc_2979_, 1, v_a_2973_);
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
lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; 
lean_dec_ref_known(v_e_2936_, 1);
v___x_2981_ = lean_nat_add(v_offset_2937_, v_i_2935_);
lean_dec(v_offset_2937_);
v___x_2982_ = lean_nat_sub(v___x_2981_, v_val_2963_);
lean_dec(v_val_2963_);
lean_dec(v___x_2981_);
v___x_2983_ = lean_unsigned_to_nat(1u);
v___x_2984_ = lean_nat_sub(v___x_2982_, v___x_2983_);
lean_dec(v___x_2982_);
v___x_2985_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v___x_2984_, v_a_2941_);
if (lean_ptr_tag(v___x_2985_) == 0)
{
lean_object* v_a_2986_; lean_object* v_a_2987_; lean_object* v___x_2988_; 
v_a_2986_ = lean_ctor_get(v___x_2985_, 0);
lean_inc(v_a_2986_);
v_a_2987_ = lean_ctor_get(v___x_2985_, 1);
lean_inc(v_a_2987_);
lean_dec_ref_known(v___x_2985_, 2);
v___x_2988_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_a_2986_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2987_);
return v___x_2988_;
}
else
{
lean_object* v_a_2989_; lean_object* v_a_2990_; lean_object* v___x_2992_; uint8_t v_isShared_2993_; uint8_t v_isSharedCheck_2997_; 
lean_dec_ref_known(v_key_2942_, 2);
lean_dec_ref(v_a_2938_);
v_a_2989_ = lean_ctor_get(v___x_2985_, 0);
v_a_2990_ = lean_ctor_get(v___x_2985_, 1);
v_isSharedCheck_2997_ = !lean_is_exclusive(v___x_2985_);
if (v_isSharedCheck_2997_ == 0)
{
v___x_2992_ = v___x_2985_;
v_isShared_2993_ = v_isSharedCheck_2997_;
goto v_resetjp_2991_;
}
else
{
lean_inc(v_a_2990_);
lean_inc(v_a_2989_);
lean_dec(v___x_2985_);
v___x_2992_ = lean_box(0);
v_isShared_2993_ = v_isSharedCheck_2997_;
goto v_resetjp_2991_;
}
v_resetjp_2991_:
{
lean_object* v___x_2995_; 
if (v_isShared_2993_ == 0)
{
v___x_2995_ = v___x_2992_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v_a_2989_);
lean_ctor_set(v_reuseFailAlloc_2996_, 1, v_a_2990_);
v___x_2995_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
return v___x_2995_;
}
}
}
}
}
else
{
lean_object* v___x_2998_; 
lean_dec(v___x_2962_);
lean_dec(v_offset_2937_);
v___x_2998_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
return v___x_2998_;
}
}
case 9:
{
lean_object* v___x_2999_; 
lean_dec(v_offset_2937_);
v___x_2999_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
return v___x_2999_;
}
case 2:
{
lean_object* v___x_3000_; 
lean_dec(v_offset_2937_);
v___x_3000_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
return v___x_3000_;
}
case 0:
{
lean_object* v___x_3001_; 
lean_dec(v_offset_2937_);
v___x_3001_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
return v___x_3001_;
}
case 4:
{
lean_object* v___x_3002_; 
lean_dec(v_offset_2937_);
v___x_3002_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
return v___x_3002_;
}
case 3:
{
lean_object* v___x_3003_; 
lean_dec(v_offset_2937_);
v___x_3003_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
return v___x_3003_;
}
default: 
{
uint8_t v___x_3004_; 
v___x_3004_ = l_Lean_Expr_hasFVar(v_e_2936_);
if (v___x_3004_ == 0)
{
lean_object* v___x_3005_; 
lean_dec(v_offset_2937_);
v___x_3005_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_);
return v___x_3005_;
}
else
{
v_a_2944_ = v_a_2941_;
goto v___jp_2943_;
}
}
}
}
v___jp_2943_:
{
switch(lean_ptr_tag(v_e_2936_))
{
case 9:
{
lean_object* v___x_2945_; 
lean_dec(v_offset_2937_);
v___x_2945_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2944_);
return v___x_2945_;
}
case 2:
{
lean_object* v___x_2946_; 
lean_dec(v_offset_2937_);
v___x_2946_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2944_);
return v___x_2946_;
}
case 0:
{
lean_object* v___x_2947_; 
lean_dec(v_offset_2937_);
v___x_2947_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2944_);
return v___x_2947_;
}
case 1:
{
lean_object* v___x_2948_; 
lean_dec(v_offset_2937_);
v___x_2948_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2944_);
return v___x_2948_;
}
case 4:
{
lean_object* v___x_2949_; 
lean_dec(v_offset_2937_);
v___x_2949_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2944_);
return v___x_2949_;
}
case 3:
{
lean_object* v___x_2950_; 
lean_dec(v_offset_2937_);
v___x_2950_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_e_2936_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2944_);
return v___x_2950_;
}
default: 
{
lean_object* v___x_2951_; 
v___x_2951_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v___x_2934_, v_i_2935_, v_e_2936_, v_offset_2937_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2944_);
if (lean_ptr_tag(v___x_2951_) == 0)
{
lean_object* v_a_2952_; lean_object* v_a_2953_; lean_object* v_fst_2954_; lean_object* v_snd_2955_; lean_object* v___x_2956_; 
v_a_2952_ = lean_ctor_get(v___x_2951_, 0);
lean_inc(v_a_2952_);
v_a_2953_ = lean_ctor_get(v___x_2951_, 1);
lean_inc(v_a_2953_);
lean_dec_ref_known(v___x_2951_, 2);
v_fst_2954_ = lean_ctor_get(v_a_2952_, 0);
lean_inc(v_fst_2954_);
v_snd_2955_ = lean_ctor_get(v_a_2952_, 1);
lean_inc(v_snd_2955_);
lean_dec(v_a_2952_);
v___x_2956_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_2942_, v_fst_2954_, v_snd_2955_, v_a_2939_, v_a_2940_, v_a_2953_);
return v___x_2956_;
}
else
{
lean_dec_ref_known(v_key_2942_, 2);
return v___x_2951_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___boxed(lean_object* v___x_3006_, lean_object* v_i_3007_, lean_object* v_e_3008_, lean_object* v_offset_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_){
_start:
{
uint8_t v_a_boxed_3014_; lean_object* v_res_3015_; 
v_a_boxed_3014_ = lean_unbox(v_a_3011_);
v_res_3015_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_3006_, v_i_3007_, v_e_3008_, v_offset_3009_, v_a_3010_, v_a_boxed_3014_, v_a_3012_, v_a_3013_);
lean_dec_ref(v_a_3012_);
lean_dec(v_i_3007_);
lean_dec_ref(v___x_3006_);
return v_res_3015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5___boxed(lean_object* v___x_3016_, lean_object* v_i_3017_, lean_object* v_e_3018_, lean_object* v_offset_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_){
_start:
{
uint8_t v_a_boxed_3024_; lean_object* v_res_3025_; 
v_a_boxed_3024_ = lean_unbox(v_a_3021_);
v_res_3025_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v___x_3016_, v_i_3017_, v_e_3018_, v_offset_3019_, v_a_3020_, v_a_boxed_3024_, v_a_3022_, v_a_3023_);
lean_dec_ref(v_a_3022_);
lean_dec(v_i_3017_);
lean_dec_ref(v___x_3016_);
return v_res_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0(lean_object* v_e_3026_, lean_object* v___x_3027_, lean_object* v___x_3028_, lean_object* v_fst_3029_, lean_object* v___x_3030_, uint8_t v_debug_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_){
_start:
{
lean_object* v_a_3035_; 
switch(lean_ptr_tag(v_e_3026_))
{
case 1:
{
lean_object* v_fvarId_3065_; lean_object* v___x_3066_; 
v_fvarId_3065_ = lean_ctor_get(v_e_3026_, 0);
v___x_3066_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v_fst_3029_, v_fvarId_3065_);
if (lean_obj_tag(v___x_3066_) == 1)
{
lean_object* v_val_3067_; uint8_t v___x_3068_; 
v_val_3067_ = lean_ctor_get(v___x_3066_, 0);
lean_inc(v_val_3067_);
lean_dec_ref_known(v___x_3066_, 1);
v___x_3068_ = lean_nat_dec_lt(v_val_3067_, v___x_3030_);
if (v___x_3068_ == 0)
{
lean_object* v___x_3069_; lean_object* v___x_3070_; 
lean_dec(v_val_3067_);
v___x_3069_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2);
v___x_3070_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v___x_3069_, v_debug_3031_, v___y_3032_, v___y_3033_);
if (lean_ptr_tag(v___x_3070_) == 0)
{
lean_object* v_a_3071_; 
v_a_3071_ = lean_ctor_get(v___x_3070_, 0);
if (lean_obj_tag(v_a_3071_) == 1)
{
lean_object* v_a_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3080_; 
lean_inc_ref(v_a_3071_);
lean_dec_ref_known(v_e_3026_, 1);
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v_a_3072_ = lean_ctor_get(v___x_3070_, 1);
v_isSharedCheck_3080_ = !lean_is_exclusive(v___x_3070_);
if (v_isSharedCheck_3080_ == 0)
{
lean_object* v_unused_3081_; 
v_unused_3081_ = lean_ctor_get(v___x_3070_, 0);
lean_dec(v_unused_3081_);
v___x_3074_ = v___x_3070_;
v_isShared_3075_ = v_isSharedCheck_3080_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_a_3072_);
lean_dec(v___x_3070_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3080_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v_val_3076_; lean_object* v___x_3078_; 
v_val_3076_ = lean_ctor_get(v_a_3071_, 0);
lean_inc(v_val_3076_);
lean_dec_ref_known(v_a_3071_, 1);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 0, v_val_3076_);
v___x_3078_ = v___x_3074_;
goto v_reusejp_3077_;
}
else
{
lean_object* v_reuseFailAlloc_3079_; 
v_reuseFailAlloc_3079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3079_, 0, v_val_3076_);
lean_ctor_set(v_reuseFailAlloc_3079_, 1, v_a_3072_);
v___x_3078_ = v_reuseFailAlloc_3079_;
goto v_reusejp_3077_;
}
v_reusejp_3077_:
{
return v___x_3078_;
}
}
}
else
{
lean_object* v_a_3082_; 
v_a_3082_ = lean_ctor_get(v___x_3070_, 1);
lean_inc(v_a_3082_);
lean_dec_ref_known(v___x_3070_, 2);
v_a_3035_ = v_a_3082_;
goto v___jp_3034_;
}
}
else
{
lean_object* v_a_3083_; lean_object* v_a_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3091_; 
lean_dec_ref_known(v_e_3026_, 1);
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v_a_3083_ = lean_ctor_get(v___x_3070_, 0);
v_a_3084_ = lean_ctor_get(v___x_3070_, 1);
v_isSharedCheck_3091_ = !lean_is_exclusive(v___x_3070_);
if (v_isSharedCheck_3091_ == 0)
{
v___x_3086_ = v___x_3070_;
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_a_3084_);
lean_inc(v_a_3083_);
lean_dec(v___x_3070_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3089_; 
if (v_isShared_3087_ == 0)
{
v___x_3089_ = v___x_3086_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v_a_3083_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v_a_3084_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
}
}
else
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
lean_dec_ref_known(v_e_3026_, 1);
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3092_ = lean_nat_sub(v___x_3030_, v_val_3067_);
lean_dec(v_val_3067_);
v___x_3093_ = lean_unsigned_to_nat(1u);
v___x_3094_ = lean_nat_sub(v___x_3092_, v___x_3093_);
lean_dec(v___x_3092_);
v___x_3095_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v___x_3094_, v___y_3033_);
return v___x_3095_;
}
}
else
{
lean_object* v___x_3096_; 
lean_dec(v___x_3066_);
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3096_, 0, v_e_3026_);
lean_ctor_set(v___x_3096_, 1, v___y_3033_);
return v___x_3096_;
}
}
case 9:
{
lean_object* v___x_3097_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3097_, 0, v_e_3026_);
lean_ctor_set(v___x_3097_, 1, v___y_3033_);
return v___x_3097_;
}
case 2:
{
lean_object* v___x_3098_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3098_, 0, v_e_3026_);
lean_ctor_set(v___x_3098_, 1, v___y_3033_);
return v___x_3098_;
}
case 0:
{
lean_object* v___x_3099_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3099_, 0, v_e_3026_);
lean_ctor_set(v___x_3099_, 1, v___y_3033_);
return v___x_3099_;
}
case 4:
{
lean_object* v___x_3100_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3100_, 0, v_e_3026_);
lean_ctor_set(v___x_3100_, 1, v___y_3033_);
return v___x_3100_;
}
case 3:
{
lean_object* v___x_3101_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3101_, 0, v_e_3026_);
lean_ctor_set(v___x_3101_, 1, v___y_3033_);
return v___x_3101_;
}
default: 
{
uint8_t v___x_3102_; 
v___x_3102_ = l_Lean_Expr_hasFVar(v_e_3026_);
if (v___x_3102_ == 0)
{
lean_object* v___x_3103_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3103_, 0, v_e_3026_);
lean_ctor_set(v___x_3103_, 1, v___y_3033_);
return v___x_3103_;
}
else
{
v_a_3035_ = v___y_3033_;
goto v___jp_3034_;
}
}
}
v___jp_3034_:
{
switch(lean_ptr_tag(v_e_3026_))
{
case 9:
{
lean_object* v___x_3036_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3036_, 0, v_e_3026_);
lean_ctor_set(v___x_3036_, 1, v_a_3035_);
return v___x_3036_;
}
case 2:
{
lean_object* v___x_3037_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3037_, 0, v_e_3026_);
lean_ctor_set(v___x_3037_, 1, v_a_3035_);
return v___x_3037_;
}
case 0:
{
lean_object* v___x_3038_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3038_, 0, v_e_3026_);
lean_ctor_set(v___x_3038_, 1, v_a_3035_);
return v___x_3038_;
}
case 1:
{
lean_object* v___x_3039_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v_e_3026_);
lean_ctor_set(v___x_3039_, 1, v_a_3035_);
return v___x_3039_;
}
case 4:
{
lean_object* v___x_3040_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3040_, 0, v_e_3026_);
lean_ctor_set(v___x_3040_, 1, v_a_3035_);
return v___x_3040_;
}
case 3:
{
lean_object* v___x_3041_; 
lean_dec(v___x_3028_);
lean_dec(v___x_3027_);
v___x_3041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3041_, 0, v_e_3026_);
lean_ctor_set(v___x_3041_, 1, v_a_3035_);
return v___x_3041_;
}
default: 
{
lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
v___x_3042_ = lean_box(0);
v___x_3043_ = lean_mk_array(v___x_3027_, v___x_3042_);
lean_inc(v___x_3028_);
v___x_3044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3044_, 0, v___x_3028_);
lean_ctor_set(v___x_3044_, 1, v___x_3043_);
v___x_3045_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v_fst_3029_, v___x_3030_, v_e_3026_, v___x_3028_, v___x_3044_, v_debug_3031_, v___y_3032_, v_a_3035_);
if (lean_ptr_tag(v___x_3045_) == 0)
{
lean_object* v_a_3046_; lean_object* v_a_3047_; lean_object* v___x_3049_; uint8_t v_isShared_3050_; uint8_t v_isSharedCheck_3055_; 
v_a_3046_ = lean_ctor_get(v___x_3045_, 0);
v_a_3047_ = lean_ctor_get(v___x_3045_, 1);
v_isSharedCheck_3055_ = !lean_is_exclusive(v___x_3045_);
if (v_isSharedCheck_3055_ == 0)
{
v___x_3049_ = v___x_3045_;
v_isShared_3050_ = v_isSharedCheck_3055_;
goto v_resetjp_3048_;
}
else
{
lean_inc(v_a_3047_);
lean_inc(v_a_3046_);
lean_dec(v___x_3045_);
v___x_3049_ = lean_box(0);
v_isShared_3050_ = v_isSharedCheck_3055_;
goto v_resetjp_3048_;
}
v_resetjp_3048_:
{
lean_object* v_fst_3051_; lean_object* v___x_3053_; 
v_fst_3051_ = lean_ctor_get(v_a_3046_, 0);
lean_inc(v_fst_3051_);
lean_dec(v_a_3046_);
if (v_isShared_3050_ == 0)
{
lean_ctor_set(v___x_3049_, 0, v_fst_3051_);
v___x_3053_ = v___x_3049_;
goto v_reusejp_3052_;
}
else
{
lean_object* v_reuseFailAlloc_3054_; 
v_reuseFailAlloc_3054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3054_, 0, v_fst_3051_);
lean_ctor_set(v_reuseFailAlloc_3054_, 1, v_a_3047_);
v___x_3053_ = v_reuseFailAlloc_3054_;
goto v_reusejp_3052_;
}
v_reusejp_3052_:
{
return v___x_3053_;
}
}
}
else
{
lean_object* v_a_3056_; lean_object* v_a_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3064_; 
v_a_3056_ = lean_ctor_get(v___x_3045_, 0);
v_a_3057_ = lean_ctor_get(v___x_3045_, 1);
v_isSharedCheck_3064_ = !lean_is_exclusive(v___x_3045_);
if (v_isSharedCheck_3064_ == 0)
{
v___x_3059_ = v___x_3045_;
v_isShared_3060_ = v_isSharedCheck_3064_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_a_3057_);
lean_inc(v_a_3056_);
lean_dec(v___x_3045_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3064_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v___x_3062_; 
if (v_isShared_3060_ == 0)
{
v___x_3062_ = v___x_3059_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3063_; 
v_reuseFailAlloc_3063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3063_, 0, v_a_3056_);
lean_ctor_set(v_reuseFailAlloc_3063_, 1, v_a_3057_);
v___x_3062_ = v_reuseFailAlloc_3063_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
return v___x_3062_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0___boxed(lean_object* v_e_3104_, lean_object* v___x_3105_, lean_object* v___x_3106_, lean_object* v_fst_3107_, lean_object* v___x_3108_, lean_object* v_debug_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_){
_start:
{
uint8_t v_debug_boxed_3112_; lean_object* v_res_3113_; 
v_debug_boxed_3112_ = lean_unbox(v_debug_3109_);
v_res_3113_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0(v_e_3104_, v___x_3105_, v___x_3106_, v_fst_3107_, v___x_3108_, v_debug_boxed_3112_, v___y_3110_, v___y_3111_);
lean_dec_ref(v___y_3110_);
lean_dec(v___x_3108_);
lean_dec(v_fst_3107_);
return v_res_3113_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0(lean_object* v_piece_3114_, lean_object* v___x_3115_, lean_object* v___x_3116_, lean_object* v_i_3117_, uint8_t v_debug_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_){
_start:
{
lean_object* v_a_3122_; 
switch(lean_ptr_tag(v_piece_3114_))
{
case 1:
{
lean_object* v_fvarId_3151_; lean_object* v___x_3152_; 
v_fvarId_3151_ = lean_ctor_get(v_piece_3114_, 0);
v___x_3152_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v___x_3116_, v_fvarId_3151_);
if (lean_obj_tag(v___x_3152_) == 1)
{
lean_object* v_val_3153_; uint8_t v___x_3154_; 
v_val_3153_ = lean_ctor_get(v___x_3152_, 0);
lean_inc(v_val_3153_);
lean_dec_ref_known(v___x_3152_, 1);
v___x_3154_ = lean_nat_dec_lt(v_val_3153_, v_i_3117_);
if (v___x_3154_ == 0)
{
lean_object* v___x_3155_; lean_object* v___x_3156_; 
lean_dec(v_val_3153_);
v___x_3155_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2);
v___x_3156_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v___x_3155_, v_debug_3118_, v___y_3119_, v___y_3120_);
if (lean_ptr_tag(v___x_3156_) == 0)
{
lean_object* v_a_3157_; 
v_a_3157_ = lean_ctor_get(v___x_3156_, 0);
if (lean_obj_tag(v_a_3157_) == 1)
{
lean_object* v_a_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3166_; 
lean_inc_ref(v_a_3157_);
lean_dec_ref_known(v_piece_3114_, 1);
lean_dec(v___x_3115_);
v_a_3158_ = lean_ctor_get(v___x_3156_, 1);
v_isSharedCheck_3166_ = !lean_is_exclusive(v___x_3156_);
if (v_isSharedCheck_3166_ == 0)
{
lean_object* v_unused_3167_; 
v_unused_3167_ = lean_ctor_get(v___x_3156_, 0);
lean_dec(v_unused_3167_);
v___x_3160_ = v___x_3156_;
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_a_3158_);
lean_dec(v___x_3156_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
lean_object* v_val_3162_; lean_object* v___x_3164_; 
v_val_3162_ = lean_ctor_get(v_a_3157_, 0);
lean_inc(v_val_3162_);
lean_dec_ref_known(v_a_3157_, 1);
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 0, v_val_3162_);
v___x_3164_ = v___x_3160_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v_val_3162_);
lean_ctor_set(v_reuseFailAlloc_3165_, 1, v_a_3158_);
v___x_3164_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
return v___x_3164_;
}
}
}
else
{
lean_object* v_a_3168_; 
v_a_3168_ = lean_ctor_get(v___x_3156_, 1);
lean_inc(v_a_3168_);
lean_dec_ref_known(v___x_3156_, 2);
v_a_3122_ = v_a_3168_;
goto v___jp_3121_;
}
}
else
{
lean_object* v_a_3169_; lean_object* v_a_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3177_; 
lean_dec_ref_known(v_piece_3114_, 1);
lean_dec(v___x_3115_);
v_a_3169_ = lean_ctor_get(v___x_3156_, 0);
v_a_3170_ = lean_ctor_get(v___x_3156_, 1);
v_isSharedCheck_3177_ = !lean_is_exclusive(v___x_3156_);
if (v_isSharedCheck_3177_ == 0)
{
v___x_3172_ = v___x_3156_;
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_a_3170_);
lean_inc(v_a_3169_);
lean_dec(v___x_3156_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
lean_object* v___x_3175_; 
if (v_isShared_3173_ == 0)
{
v___x_3175_ = v___x_3172_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3176_; 
v_reuseFailAlloc_3176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3176_, 0, v_a_3169_);
lean_ctor_set(v_reuseFailAlloc_3176_, 1, v_a_3170_);
v___x_3175_ = v_reuseFailAlloc_3176_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
return v___x_3175_;
}
}
}
}
else
{
lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
lean_dec_ref_known(v_piece_3114_, 1);
lean_dec(v___x_3115_);
v___x_3178_ = lean_nat_sub(v_i_3117_, v_val_3153_);
lean_dec(v_val_3153_);
v___x_3179_ = lean_unsigned_to_nat(1u);
v___x_3180_ = lean_nat_sub(v___x_3178_, v___x_3179_);
lean_dec(v___x_3178_);
v___x_3181_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v___x_3180_, v___y_3120_);
return v___x_3181_;
}
}
else
{
lean_object* v___x_3182_; 
lean_dec(v___x_3152_);
lean_dec(v___x_3115_);
v___x_3182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3182_, 0, v_piece_3114_);
lean_ctor_set(v___x_3182_, 1, v___y_3120_);
return v___x_3182_;
}
}
case 9:
{
lean_object* v___x_3183_; 
lean_dec(v___x_3115_);
v___x_3183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3183_, 0, v_piece_3114_);
lean_ctor_set(v___x_3183_, 1, v___y_3120_);
return v___x_3183_;
}
case 2:
{
lean_object* v___x_3184_; 
lean_dec(v___x_3115_);
v___x_3184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3184_, 0, v_piece_3114_);
lean_ctor_set(v___x_3184_, 1, v___y_3120_);
return v___x_3184_;
}
case 0:
{
lean_object* v___x_3185_; 
lean_dec(v___x_3115_);
v___x_3185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3185_, 0, v_piece_3114_);
lean_ctor_set(v___x_3185_, 1, v___y_3120_);
return v___x_3185_;
}
case 4:
{
lean_object* v___x_3186_; 
lean_dec(v___x_3115_);
v___x_3186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3186_, 0, v_piece_3114_);
lean_ctor_set(v___x_3186_, 1, v___y_3120_);
return v___x_3186_;
}
case 3:
{
lean_object* v___x_3187_; 
lean_dec(v___x_3115_);
v___x_3187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3187_, 0, v_piece_3114_);
lean_ctor_set(v___x_3187_, 1, v___y_3120_);
return v___x_3187_;
}
default: 
{
uint8_t v___x_3188_; 
v___x_3188_ = l_Lean_Expr_hasFVar(v_piece_3114_);
if (v___x_3188_ == 0)
{
lean_object* v___x_3189_; 
lean_dec(v___x_3115_);
v___x_3189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3189_, 0, v_piece_3114_);
lean_ctor_set(v___x_3189_, 1, v___y_3120_);
return v___x_3189_;
}
else
{
v_a_3122_ = v___y_3120_;
goto v___jp_3121_;
}
}
}
v___jp_3121_:
{
switch(lean_ptr_tag(v_piece_3114_))
{
case 9:
{
lean_object* v___x_3123_; 
lean_dec(v___x_3115_);
v___x_3123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3123_, 0, v_piece_3114_);
lean_ctor_set(v___x_3123_, 1, v_a_3122_);
return v___x_3123_;
}
case 2:
{
lean_object* v___x_3124_; 
lean_dec(v___x_3115_);
v___x_3124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3124_, 0, v_piece_3114_);
lean_ctor_set(v___x_3124_, 1, v_a_3122_);
return v___x_3124_;
}
case 0:
{
lean_object* v___x_3125_; 
lean_dec(v___x_3115_);
v___x_3125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3125_, 0, v_piece_3114_);
lean_ctor_set(v___x_3125_, 1, v_a_3122_);
return v___x_3125_;
}
case 1:
{
lean_object* v___x_3126_; 
lean_dec(v___x_3115_);
v___x_3126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3126_, 0, v_piece_3114_);
lean_ctor_set(v___x_3126_, 1, v_a_3122_);
return v___x_3126_;
}
case 4:
{
lean_object* v___x_3127_; 
lean_dec(v___x_3115_);
v___x_3127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3127_, 0, v_piece_3114_);
lean_ctor_set(v___x_3127_, 1, v_a_3122_);
return v___x_3127_;
}
case 3:
{
lean_object* v___x_3128_; 
lean_dec(v___x_3115_);
v___x_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3128_, 0, v_piece_3114_);
lean_ctor_set(v___x_3128_, 1, v_a_3122_);
return v___x_3128_;
}
default: 
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3129_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0);
lean_inc(v___x_3115_);
v___x_3130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3130_, 0, v___x_3115_);
lean_ctor_set(v___x_3130_, 1, v___x_3129_);
v___x_3131_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v___x_3116_, v_i_3117_, v_piece_3114_, v___x_3115_, v___x_3130_, v_debug_3118_, v___y_3119_, v_a_3122_);
if (lean_ptr_tag(v___x_3131_) == 0)
{
lean_object* v_a_3132_; lean_object* v_a_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3141_; 
v_a_3132_ = lean_ctor_get(v___x_3131_, 0);
v_a_3133_ = lean_ctor_get(v___x_3131_, 1);
v_isSharedCheck_3141_ = !lean_is_exclusive(v___x_3131_);
if (v_isSharedCheck_3141_ == 0)
{
v___x_3135_ = v___x_3131_;
v_isShared_3136_ = v_isSharedCheck_3141_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_a_3133_);
lean_inc(v_a_3132_);
lean_dec(v___x_3131_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3141_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v_fst_3137_; lean_object* v___x_3139_; 
v_fst_3137_ = lean_ctor_get(v_a_3132_, 0);
lean_inc(v_fst_3137_);
lean_dec(v_a_3132_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 0, v_fst_3137_);
v___x_3139_ = v___x_3135_;
goto v_reusejp_3138_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_fst_3137_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v_a_3133_);
v___x_3139_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3138_;
}
v_reusejp_3138_:
{
return v___x_3139_;
}
}
}
else
{
lean_object* v_a_3142_; lean_object* v_a_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3150_; 
v_a_3142_ = lean_ctor_get(v___x_3131_, 0);
v_a_3143_ = lean_ctor_get(v___x_3131_, 1);
v_isSharedCheck_3150_ = !lean_is_exclusive(v___x_3131_);
if (v_isSharedCheck_3150_ == 0)
{
v___x_3145_ = v___x_3131_;
v_isShared_3146_ = v_isSharedCheck_3150_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_a_3143_);
lean_inc(v_a_3142_);
lean_dec(v___x_3131_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3150_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3148_; 
if (v_isShared_3146_ == 0)
{
v___x_3148_ = v___x_3145_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3149_; 
v_reuseFailAlloc_3149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3149_, 0, v_a_3142_);
lean_ctor_set(v_reuseFailAlloc_3149_, 1, v_a_3143_);
v___x_3148_ = v_reuseFailAlloc_3149_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
return v___x_3148_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0___boxed(lean_object* v_piece_3190_, lean_object* v___x_3191_, lean_object* v___x_3192_, lean_object* v_i_3193_, lean_object* v_debug_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_){
_start:
{
uint8_t v_debug_boxed_3197_; lean_object* v_res_3198_; 
v_debug_boxed_3197_ = lean_unbox(v_debug_3194_);
v_res_3198_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0(v_piece_3190_, v___x_3191_, v___x_3192_, v_i_3193_, v_debug_boxed_3197_, v___y_3195_, v___y_3196_);
lean_dec_ref(v___y_3195_);
lean_dec(v_i_3193_);
lean_dec_ref(v___x_3192_);
return v_res_3198_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(lean_object* v___x_3199_, lean_object* v___x_3200_, uint8_t v___x_3201_, lean_object* v_piece_3202_, lean_object* v_i_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_){
_start:
{
lean_object* v___x_3212_; uint8_t v_debug_3213_; lean_object* v___x_3214_; lean_object* v___f_3215_; lean_object* v___x_3216_; lean_object* v_env_3217_; lean_object* v___x_3218_; lean_object* v___y_3219_; uint8_t v___y_3220_; 
v___x_3212_ = lean_st_ref_get(v___y_3206_);
v_debug_3213_ = lean_ctor_get_uint8(v___x_3212_, sizeof(void*)*13);
lean_dec(v___x_3212_);
v___x_3214_ = lean_box(v_debug_3213_);
v___f_3215_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0___boxed), 7, 5);
lean_closure_set(v___f_3215_, 0, v_piece_3202_);
lean_closure_set(v___f_3215_, 1, v___x_3199_);
lean_closure_set(v___f_3215_, 2, v___x_3200_);
lean_closure_set(v___f_3215_, 3, v_i_3203_);
lean_closure_set(v___f_3215_, 4, v___x_3214_);
v___x_3216_ = lean_st_ref_get(v___y_3210_);
v_env_3217_ = lean_ctor_get(v___x_3216_, 0);
lean_inc_ref(v_env_3217_);
lean_dec(v___x_3216_);
v___x_3218_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_3218_, 0, v_env_3217_);
lean_ctor_set_uint8(v___x_3218_, sizeof(void*)*1, v___x_3201_);
lean_ctor_set_uint8(v___x_3218_, sizeof(void*)*1 + 1, v___x_3201_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_3215_, v___x_3218_, v___y_3206_);
v___y_3219_ = _res.v0;
v___y_3220_ = _res.v1;
}
if (v___y_3220_ == 0)
{
if (lean_obj_tag(v___y_3219_) == 0)
{
lean_object* v___x_3221_; 
lean_dec_ref_known(v___y_3219_, 1);
v___x_3221_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2);
return l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v___x_3221_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
}
else
{
lean_object* v_a_3224_; uint8_t v_tag_3225_; 
v_a_3224_ = lean_ctor_get(v___y_3219_, 0);
lean_inc(v_a_3224_);
lean_dec_ref_known(v___y_3219_, 1);
v_tag_3225_ = 0;
struct lean_results_1 _res = {v_a_3224_, v_tag_3225_};
return _res;
}
}
else
{
uint8_t v_tag_3226_; 
v_tag_3226_ = 1;
struct lean_results_1 _res = {v___y_3219_, v_tag_3226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1___boxed(lean_object* v___x_3227_, lean_object* v___x_3228_, lean_object* v___x_3229_, lean_object* v_piece_3230_, lean_object* v_i_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_){
_start:
{
uint8_t v___x_14087__boxed_3240_; lean_object* v_res_3241_; 
v___x_14087__boxed_3240_ = lean_unbox(v___x_3229_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3227_, v___x_3228_, v___x_14087__boxed_3240_, v_piece_3230_, v_i_3231_, v___y_3232_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, v___y_3238_);
v_res_3241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3241_, 0, _res.v0);
}
lean_dec(v___y_3238_);
lean_dec_ref(v___y_3237_);
lean_dec(v___y_3236_);
lean_dec_ref(v___y_3235_);
lean_dec(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec(v___y_3232_);
return v_res_3241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(lean_object* v___x_3242_, lean_object* v___x_3243_, lean_object* v_as_3244_, size_t v_sz_3245_, size_t v_i_3246_, lean_object* v_b_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_){
_start:
{
uint8_t v___x_3256_; 
v___x_3256_ = lean_usize_dec_lt(v_i_3246_, v_sz_3245_);
if (v___x_3256_ == 0)
{
uint8_t v_tag_3257_; 
lean_dec_ref(v___x_3242_);
v_tag_3257_ = 0;
struct lean_results_1 _res = {v_b_3247_, v_tag_3257_};
return _res;
}
else
{
lean_object* v_fst_3258_; lean_object* v_snd_3259_; lean_object* v___x_3261_; uint8_t v_isShared_3262_; uint8_t v_isSharedCheck_3288_; 
v_fst_3258_ = lean_ctor_get(v_b_3247_, 0);
v_snd_3259_ = lean_ctor_get(v_b_3247_, 1);
v_isSharedCheck_3288_ = !lean_is_exclusive(v_b_3247_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3261_ = v_b_3247_;
v_isShared_3262_ = v_isSharedCheck_3288_;
goto v_resetjp_3260_;
}
else
{
lean_inc(v_snd_3259_);
lean_inc(v_fst_3258_);
lean_dec(v_b_3247_);
v___x_3261_ = lean_box(0);
v_isShared_3262_ = v_isSharedCheck_3288_;
goto v_resetjp_3260_;
}
v_resetjp_3260_:
{
lean_object* v_a_3263_; lean_object* v_userName_3264_; lean_object* v_type_3265_; lean_object* v_value_3266_; uint8_t v_nondep_3267_; lean_object* v___x_3268_; uint8_t v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___y_3272_; uint8_t v___y_3273_; 
v_a_3263_ = lean_array_uget_borrowed(v_as_3244_, v_i_3246_);
v_userName_3264_ = lean_ctor_get(v_a_3263_, 1);
v_type_3265_ = lean_ctor_get(v_a_3263_, 2);
v_value_3266_ = lean_ctor_get(v_a_3263_, 3);
v_nondep_3267_ = lean_ctor_get_uint8(v_a_3263_, sizeof(void*)*4);
v___x_3268_ = lean_unsigned_to_nat(0u);
v___x_3269_ = lean_nat_dec_eq(v___x_3243_, v___x_3268_);
v___x_3270_ = lean_unsigned_to_nat(1u);
v___x_3271_ = lean_nat_sub(v_snd_3259_, v___x_3270_);
lean_dec(v_snd_3259_);
lean_inc(v___x_3271_);
lean_inc_ref(v_type_3265_);
lean_inc_ref(v___x_3242_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3268_, v___x_3242_, v___x_3269_, v_type_3265_, v___x_3271_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
v___y_3272_ = _res.v0;
v___y_3273_ = _res.v1;
}
if (v___y_3273_ == 0)
{
lean_object* v___y_3274_; uint8_t v___y_3275_; 
lean_inc(v___x_3271_);
lean_inc_ref(v_value_3266_);
lean_inc_ref(v___x_3242_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3268_, v___x_3242_, v___x_3269_, v_value_3266_, v___x_3271_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
v___y_3274_ = _res.v0;
v___y_3275_ = _res.v1;
}
if (v___y_3275_ == 0)
{
lean_object* v___y_3276_; uint8_t v___y_3277_; 
lean_inc(v_userName_3264_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_userName_3264_, v___y_3272_, v___y_3274_, v_fst_3258_, v_nondep_3267_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
v___y_3276_ = _res.v0;
v___y_3277_ = _res.v1;
}
if (v___y_3277_ == 0)
{
lean_object* v___x_3279_; 
if (v_isShared_3262_ == 0)
{
lean_ctor_set(v___x_3261_, 1, v___x_3271_);
lean_ctor_set(v___x_3261_, 0, v___y_3276_);
v___x_3279_ = v___x_3261_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v___y_3276_);
lean_ctor_set(v_reuseFailAlloc_3284_, 1, v___x_3271_);
v___x_3279_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
size_t v___x_3280_; size_t v___x_3281_; 
v___x_3280_ = ((size_t)1ULL);
v___x_3281_ = lean_usize_add(v_i_3246_, v___x_3280_);
v_i_3246_ = v___x_3281_;
v_b_3247_ = v___x_3279_;
goto _start;
}
}
else
{
uint8_t v_tag_3285_; 
lean_dec(v___x_3271_);
lean_del_object(v___x_3261_);
lean_dec_ref(v___x_3242_);
v_tag_3285_ = 1;
struct lean_results_1 _res = {v___y_3276_, v_tag_3285_};
return _res;
}
}
else
{
uint8_t v_tag_3286_; 
lean_dec(v___y_3272_);
lean_dec(v___x_3271_);
lean_del_object(v___x_3261_);
lean_dec(v_fst_3258_);
lean_dec_ref(v___x_3242_);
v_tag_3286_ = 1;
struct lean_results_1 _res = {v___y_3274_, v_tag_3286_};
return _res;
}
}
else
{
uint8_t v_tag_3287_; 
lean_dec(v___x_3271_);
lean_del_object(v___x_3261_);
lean_dec(v_fst_3258_);
lean_dec_ref(v___x_3242_);
v_tag_3287_ = 1;
struct lean_results_1 _res = {v___y_3272_, v_tag_3287_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12___boxed(lean_object* v___x_3289_, lean_object* v___x_3290_, lean_object* v_as_3291_, lean_object* v_sz_3292_, lean_object* v_i_3293_, lean_object* v_b_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_){
_start:
{
size_t v_sz_boxed_3303_; size_t v_i_boxed_3304_; lean_object* v_res_3305_; 
v_sz_boxed_3303_ = lean_unbox_usize(v_sz_3292_);
lean_dec(v_sz_3292_);
v_i_boxed_3304_ = lean_unbox_usize(v_i_3293_);
lean_dec(v_i_3293_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(v___x_3289_, v___x_3290_, v_as_3291_, v_sz_boxed_3303_, v_i_boxed_3304_, v_b_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_);
v_res_3305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3305_, 0, _res.v0);
}
lean_dec(v___y_3301_);
lean_dec_ref(v___y_3300_);
lean_dec(v___y_3299_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3295_);
lean_dec_ref(v_as_3291_);
lean_dec(v___x_3290_);
return v_res_3305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(lean_object* v___x_3306_, lean_object* v___x_3307_, lean_object* v_as_3308_, size_t v_sz_3309_, size_t v_i_3310_, lean_object* v_b_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_){
_start:
{
uint8_t v___x_3320_; 
v___x_3320_ = lean_usize_dec_lt(v_i_3310_, v_sz_3309_);
if (v___x_3320_ == 0)
{
uint8_t v_tag_3321_; 
lean_dec_ref(v___x_3306_);
v_tag_3321_ = 0;
struct lean_results_1 _res = {v_b_3311_, v_tag_3321_};
return _res;
}
else
{
lean_object* v_fst_3322_; lean_object* v_snd_3323_; lean_object* v___x_3325_; uint8_t v_isShared_3326_; uint8_t v_isSharedCheck_3352_; 
v_fst_3322_ = lean_ctor_get(v_b_3311_, 0);
v_snd_3323_ = lean_ctor_get(v_b_3311_, 1);
v_isSharedCheck_3352_ = !lean_is_exclusive(v_b_3311_);
if (v_isSharedCheck_3352_ == 0)
{
v___x_3325_ = v_b_3311_;
v_isShared_3326_ = v_isSharedCheck_3352_;
goto v_resetjp_3324_;
}
else
{
lean_inc(v_snd_3323_);
lean_inc(v_fst_3322_);
lean_dec(v_b_3311_);
v___x_3325_ = lean_box(0);
v_isShared_3326_ = v_isSharedCheck_3352_;
goto v_resetjp_3324_;
}
v_resetjp_3324_:
{
lean_object* v_a_3327_; lean_object* v_userName_3328_; lean_object* v_type_3329_; lean_object* v_value_3330_; uint8_t v_nondep_3331_; lean_object* v___x_3332_; uint8_t v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___y_3336_; uint8_t v___y_3337_; 
v_a_3327_ = lean_array_uget_borrowed(v_as_3308_, v_i_3310_);
v_userName_3328_ = lean_ctor_get(v_a_3327_, 1);
v_type_3329_ = lean_ctor_get(v_a_3327_, 2);
v_value_3330_ = lean_ctor_get(v_a_3327_, 3);
v_nondep_3331_ = lean_ctor_get_uint8(v_a_3327_, sizeof(void*)*4);
v___x_3332_ = lean_unsigned_to_nat(0u);
v___x_3333_ = lean_nat_dec_eq(v___x_3307_, v___x_3332_);
v___x_3334_ = lean_unsigned_to_nat(1u);
v___x_3335_ = lean_nat_sub(v_snd_3323_, v___x_3334_);
lean_dec(v_snd_3323_);
lean_inc(v___x_3335_);
lean_inc_ref(v_type_3329_);
lean_inc_ref(v___x_3306_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3332_, v___x_3306_, v___x_3333_, v_type_3329_, v___x_3335_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
v___y_3336_ = _res.v0;
v___y_3337_ = _res.v1;
}
if (v___y_3337_ == 0)
{
lean_object* v___y_3338_; uint8_t v___y_3339_; 
lean_inc(v___x_3335_);
lean_inc_ref(v_value_3330_);
lean_inc_ref(v___x_3306_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3332_, v___x_3306_, v___x_3333_, v_value_3330_, v___x_3335_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
v___y_3338_ = _res.v0;
v___y_3339_ = _res.v1;
}
if (v___y_3339_ == 0)
{
lean_object* v___y_3340_; uint8_t v___y_3341_; 
lean_inc(v_userName_3328_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_userName_3328_, v___y_3336_, v___y_3338_, v_fst_3322_, v_nondep_3331_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
v___y_3340_ = _res.v0;
v___y_3341_ = _res.v1;
}
if (v___y_3341_ == 0)
{
lean_object* v___x_3343_; 
if (v_isShared_3326_ == 0)
{
lean_ctor_set(v___x_3325_, 1, v___x_3335_);
lean_ctor_set(v___x_3325_, 0, v___y_3340_);
v___x_3343_ = v___x_3325_;
goto v_reusejp_3342_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v___y_3340_);
lean_ctor_set(v_reuseFailAlloc_3348_, 1, v___x_3335_);
v___x_3343_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3342_;
}
v_reusejp_3342_:
{
size_t v___x_3344_; size_t v___x_3345_; 
v___x_3344_ = ((size_t)1ULL);
v___x_3345_ = lean_usize_add(v_i_3310_, v___x_3344_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(v___x_3306_, v___x_3307_, v_as_3308_, v_sz_3309_, v___x_3345_, v___x_3343_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
}
}
else
{
uint8_t v_tag_3349_; 
lean_dec(v___x_3335_);
lean_del_object(v___x_3325_);
lean_dec_ref(v___x_3306_);
v_tag_3349_ = 1;
struct lean_results_1 _res = {v___y_3340_, v_tag_3349_};
return _res;
}
}
else
{
uint8_t v_tag_3350_; 
lean_dec(v___y_3336_);
lean_dec(v___x_3335_);
lean_del_object(v___x_3325_);
lean_dec(v_fst_3322_);
lean_dec_ref(v___x_3306_);
v_tag_3350_ = 1;
struct lean_results_1 _res = {v___y_3338_, v_tag_3350_};
return _res;
}
}
else
{
uint8_t v_tag_3351_; 
lean_dec(v___x_3335_);
lean_del_object(v___x_3325_);
lean_dec(v_fst_3322_);
lean_dec_ref(v___x_3306_);
v_tag_3351_ = 1;
struct lean_results_1 _res = {v___y_3336_, v_tag_3351_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___boxed(lean_object* v___x_3353_, lean_object* v___x_3354_, lean_object* v_as_3355_, lean_object* v_sz_3356_, lean_object* v_i_3357_, lean_object* v_b_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
size_t v_sz_boxed_3367_; size_t v_i_boxed_3368_; lean_object* v_res_3369_; 
v_sz_boxed_3367_ = lean_unbox_usize(v_sz_3356_);
lean_dec(v_sz_3356_);
v_i_boxed_3368_ = lean_unbox_usize(v_i_3357_);
lean_dec(v_i_3357_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(v___x_3353_, v___x_3354_, v_as_3355_, v_sz_boxed_3367_, v_i_boxed_3368_, v_b_3358_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_);
v_res_3369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3369_, 0, _res.v0);
}
lean_dec(v___y_3365_);
lean_dec_ref(v___y_3364_);
lean_dec(v___y_3363_);
lean_dec_ref(v___y_3362_);
lean_dec(v___y_3361_);
lean_dec_ref(v___y_3360_);
lean_dec(v___y_3359_);
lean_dec_ref(v_as_3355_);
lean_dec(v___x_3354_);
return v_res_3369_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(lean_object* v_a_3370_, lean_object* v_x_3371_){
_start:
{
if (!lean_is_scalar(v_x_3371_))
{
lean_object* v_key_3373_; lean_object* v_tail_3374_; uint8_t v___x_3375_; 
v_key_3373_ = lean_ctor_get(v_x_3371_, 0);
v_tail_3374_ = lean_ctor_get(v_x_3371_, 2);
v___x_3375_ = l_Lean_instBEqFVarId_beq(v_key_3373_, v_a_3370_);
if (v___x_3375_ == 0)
{
v_x_3371_ = v_tail_3374_;
goto _start;
}
else
{
return v___x_3375_;
}
}
else
{
uint8_t v___x_3372_; 
v___x_3372_ = 0;
return v___x_3372_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg___boxed(lean_object* v_a_3377_, lean_object* v_x_3378_){
_start:
{
uint8_t v_res_3379_; lean_object* v_r_3380_; 
v_res_3379_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(v_a_3377_, v_x_3378_);
lean_dec(v_x_3378_);
lean_dec(v_a_3377_);
v_r_3380_ = lean_box(v_res_3379_);
return v_r_3380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(lean_object* v_x_3381_, lean_object* v_x_3382_){
_start:
{
if (!lean_is_scalar(v_x_3382_))
{
lean_object* v_key_3383_; lean_object* v_value_3384_; lean_object* v_tail_3385_; lean_object* v___x_3387_; uint8_t v_isShared_3388_; uint8_t v_isSharedCheck_3408_; 
v_key_3383_ = lean_ctor_get(v_x_3382_, 0);
v_value_3384_ = lean_ctor_get(v_x_3382_, 1);
v_tail_3385_ = lean_ctor_get(v_x_3382_, 2);
v_isSharedCheck_3408_ = !lean_is_exclusive(v_x_3382_);
if (v_isSharedCheck_3408_ == 0)
{
v___x_3387_ = v_x_3382_;
v_isShared_3388_ = v_isSharedCheck_3408_;
goto v_resetjp_3386_;
}
else
{
lean_inc(v_tail_3385_);
lean_inc(v_value_3384_);
lean_inc(v_key_3383_);
lean_dec(v_x_3382_);
v___x_3387_ = lean_box(0);
v_isShared_3388_ = v_isSharedCheck_3408_;
goto v_resetjp_3386_;
}
v_resetjp_3386_:
{
lean_object* v___x_3389_; uint64_t v___x_3390_; uint64_t v___x_3391_; uint64_t v___x_3392_; uint64_t v_fold_3393_; uint64_t v___x_3394_; uint64_t v___x_3395_; uint64_t v___x_3396_; size_t v___x_3397_; size_t v___x_3398_; size_t v___x_3399_; size_t v___x_3400_; size_t v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3404_; 
v___x_3389_ = lean_array_get_size(v_x_3381_);
v___x_3390_ = l_Lean_instHashableFVarId_hash(v_key_3383_);
v___x_3391_ = 32ULL;
v___x_3392_ = lean_uint64_shift_right(v___x_3390_, v___x_3391_);
v_fold_3393_ = lean_uint64_xor(v___x_3390_, v___x_3392_);
v___x_3394_ = 16ULL;
v___x_3395_ = lean_uint64_shift_right(v_fold_3393_, v___x_3394_);
v___x_3396_ = lean_uint64_xor(v_fold_3393_, v___x_3395_);
v___x_3397_ = lean_uint64_to_usize(v___x_3396_);
v___x_3398_ = lean_usize_of_nat(v___x_3389_);
v___x_3399_ = ((size_t)1ULL);
v___x_3400_ = lean_usize_sub(v___x_3398_, v___x_3399_);
v___x_3401_ = lean_usize_land(v___x_3397_, v___x_3400_);
v___x_3402_ = lean_array_uget_borrowed(v_x_3381_, v___x_3401_);
lean_inc(v___x_3402_);
if (v_isShared_3388_ == 0)
{
lean_ctor_set(v___x_3387_, 2, v___x_3402_);
v___x_3404_ = v___x_3387_;
goto v_reusejp_3403_;
}
else
{
lean_object* v_reuseFailAlloc_3407_; 
v_reuseFailAlloc_3407_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3407_, 0, v_key_3383_);
lean_ctor_set(v_reuseFailAlloc_3407_, 1, v_value_3384_);
lean_ctor_set(v_reuseFailAlloc_3407_, 2, v___x_3402_);
v___x_3404_ = v_reuseFailAlloc_3407_;
goto v_reusejp_3403_;
}
v_reusejp_3403_:
{
lean_object* v___x_3405_; 
v___x_3405_ = lean_array_uset(v_x_3381_, v___x_3401_, v___x_3404_);
v_x_3381_ = v___x_3405_;
v_x_3382_ = v_tail_3385_;
goto _start;
}
}
}
else
{
return v_x_3381_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(lean_object* v_i_3409_, lean_object* v_source_3410_, lean_object* v_target_3411_){
_start:
{
lean_object* v___x_3412_; uint8_t v___x_3413_; 
v___x_3412_ = lean_array_get_size(v_source_3410_);
v___x_3413_ = lean_nat_dec_lt(v_i_3409_, v___x_3412_);
if (v___x_3413_ == 0)
{
lean_dec_ref(v_source_3410_);
lean_dec(v_i_3409_);
return v_target_3411_;
}
else
{
lean_object* v_xs_3414_; lean_object* v_es_3415_; lean_object* v___x_3416_; lean_object* v_source_3417_; lean_object* v_target_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; 
v_xs_3414_ = lean_ensure_exclusive_array(v_source_3410_);
v_es_3415_ = lean_array_fget_borrowed(v_xs_3414_, v_i_3409_);
v___x_3416_ = lean_box(0);
v_source_3417_ = lean_array_fset_exclusive_no_dec(v_xs_3414_, v_i_3409_, v___x_3416_);
v_target_3418_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(v_target_3411_, v_es_3415_);
v___x_3419_ = lean_unsigned_to_nat(1u);
v___x_3420_ = lean_nat_add(v_i_3409_, v___x_3419_);
lean_dec(v_i_3409_);
v_i_3409_ = v___x_3420_;
v_source_3410_ = v_source_3417_;
v_target_3411_ = v_target_3418_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(lean_object* v_data_3422_){
_start:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v_nbuckets_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; 
v___x_3423_ = lean_array_get_size(v_data_3422_);
v___x_3424_ = lean_unsigned_to_nat(2u);
v_nbuckets_3425_ = lean_nat_mul(v___x_3423_, v___x_3424_);
v___x_3426_ = lean_unsigned_to_nat(0u);
v___x_3427_ = lean_box(0);
v___x_3428_ = lean_mk_array(v_nbuckets_3425_, v___x_3427_);
v___x_3429_ = lean_array_propagate_mark(v_data_3422_, v___x_3428_);
v___x_3430_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(v___x_3426_, v_data_3422_, v___x_3429_);
return v___x_3430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(lean_object* v_a_3431_, lean_object* v_b_3432_, lean_object* v_x_3433_){
_start:
{
if (!lean_is_scalar(v_x_3433_))
{
lean_object* v_key_3434_; lean_object* v_value_3435_; lean_object* v_tail_3436_; lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3448_; 
v_key_3434_ = lean_ctor_get(v_x_3433_, 0);
v_value_3435_ = lean_ctor_get(v_x_3433_, 1);
v_tail_3436_ = lean_ctor_get(v_x_3433_, 2);
v_isSharedCheck_3448_ = !lean_is_exclusive(v_x_3433_);
if (v_isSharedCheck_3448_ == 0)
{
v___x_3438_ = v_x_3433_;
v_isShared_3439_ = v_isSharedCheck_3448_;
goto v_resetjp_3437_;
}
else
{
lean_inc(v_tail_3436_);
lean_inc(v_value_3435_);
lean_inc(v_key_3434_);
lean_dec(v_x_3433_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3448_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
uint8_t v___x_3440_; 
v___x_3440_ = l_Lean_instBEqFVarId_beq(v_key_3434_, v_a_3431_);
if (v___x_3440_ == 0)
{
lean_object* v___x_3441_; lean_object* v___x_3443_; 
v___x_3441_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(v_a_3431_, v_b_3432_, v_tail_3436_);
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 2, v___x_3441_);
v___x_3443_ = v___x_3438_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_key_3434_);
lean_ctor_set(v_reuseFailAlloc_3444_, 1, v_value_3435_);
lean_ctor_set(v_reuseFailAlloc_3444_, 2, v___x_3441_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
else
{
lean_object* v___x_3446_; 
lean_dec(v_value_3435_);
lean_dec(v_key_3434_);
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 1, v_b_3432_);
lean_ctor_set(v___x_3438_, 0, v_a_3431_);
v___x_3446_ = v___x_3438_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v_a_3431_);
lean_ctor_set(v_reuseFailAlloc_3447_, 1, v_b_3432_);
lean_ctor_set(v_reuseFailAlloc_3447_, 2, v_tail_3436_);
v___x_3446_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
return v___x_3446_;
}
}
}
}
else
{
lean_dec(v_b_3432_);
lean_dec(v_a_3431_);
return v_x_3433_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(lean_object* v_m_3449_, lean_object* v_a_3450_, lean_object* v_b_3451_){
_start:
{
lean_object* v_size_3452_; lean_object* v_buckets_3453_; lean_object* v___x_3455_; uint8_t v_isShared_3456_; uint8_t v_isSharedCheck_3496_; 
v_size_3452_ = lean_ctor_get(v_m_3449_, 0);
v_buckets_3453_ = lean_ctor_get(v_m_3449_, 1);
v_isSharedCheck_3496_ = !lean_is_exclusive(v_m_3449_);
if (v_isSharedCheck_3496_ == 0)
{
v___x_3455_ = v_m_3449_;
v_isShared_3456_ = v_isSharedCheck_3496_;
goto v_resetjp_3454_;
}
else
{
lean_inc(v_buckets_3453_);
lean_inc(v_size_3452_);
lean_dec(v_m_3449_);
v___x_3455_ = lean_box(0);
v_isShared_3456_ = v_isSharedCheck_3496_;
goto v_resetjp_3454_;
}
v_resetjp_3454_:
{
lean_object* v___x_3457_; uint64_t v___x_3458_; uint64_t v___x_3459_; uint64_t v___x_3460_; uint64_t v_fold_3461_; uint64_t v___x_3462_; uint64_t v___x_3463_; uint64_t v___x_3464_; size_t v___x_3465_; size_t v___x_3466_; size_t v___x_3467_; size_t v___x_3468_; size_t v___x_3469_; lean_object* v_bkt_3470_; uint8_t v___x_3471_; 
v___x_3457_ = lean_array_get_size(v_buckets_3453_);
v___x_3458_ = l_Lean_instHashableFVarId_hash(v_a_3450_);
v___x_3459_ = 32ULL;
v___x_3460_ = lean_uint64_shift_right(v___x_3458_, v___x_3459_);
v_fold_3461_ = lean_uint64_xor(v___x_3458_, v___x_3460_);
v___x_3462_ = 16ULL;
v___x_3463_ = lean_uint64_shift_right(v_fold_3461_, v___x_3462_);
v___x_3464_ = lean_uint64_xor(v_fold_3461_, v___x_3463_);
v___x_3465_ = lean_uint64_to_usize(v___x_3464_);
v___x_3466_ = lean_usize_of_nat(v___x_3457_);
v___x_3467_ = ((size_t)1ULL);
v___x_3468_ = lean_usize_sub(v___x_3466_, v___x_3467_);
v___x_3469_ = lean_usize_land(v___x_3465_, v___x_3468_);
v_bkt_3470_ = lean_array_uget_borrowed(v_buckets_3453_, v___x_3469_);
v___x_3471_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(v_a_3450_, v_bkt_3470_);
if (v___x_3471_ == 0)
{
lean_object* v___x_3472_; lean_object* v_size_x27_3473_; lean_object* v___x_3474_; lean_object* v_buckets_x27_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; uint8_t v___x_3481_; 
v___x_3472_ = lean_unsigned_to_nat(1u);
v_size_x27_3473_ = lean_nat_add(v_size_3452_, v___x_3472_);
lean_dec(v_size_3452_);
lean_inc(v_bkt_3470_);
v___x_3474_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3474_, 0, v_a_3450_);
lean_ctor_set(v___x_3474_, 1, v_b_3451_);
lean_ctor_set(v___x_3474_, 2, v_bkt_3470_);
v_buckets_x27_3475_ = lean_array_uset(v_buckets_3453_, v___x_3469_, v___x_3474_);
v___x_3476_ = lean_unsigned_to_nat(4u);
v___x_3477_ = lean_nat_mul(v_size_x27_3473_, v___x_3476_);
v___x_3478_ = lean_unsigned_to_nat(3u);
v___x_3479_ = lean_nat_div(v___x_3477_, v___x_3478_);
lean_dec(v___x_3477_);
v___x_3480_ = lean_array_get_size(v_buckets_x27_3475_);
v___x_3481_ = lean_nat_dec_le(v___x_3479_, v___x_3480_);
lean_dec(v___x_3479_);
if (v___x_3481_ == 0)
{
lean_object* v_val_3482_; lean_object* v___x_3484_; 
v_val_3482_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(v_buckets_x27_3475_);
if (v_isShared_3456_ == 0)
{
lean_ctor_set(v___x_3455_, 1, v_val_3482_);
lean_ctor_set(v___x_3455_, 0, v_size_x27_3473_);
v___x_3484_ = v___x_3455_;
goto v_reusejp_3483_;
}
else
{
lean_object* v_reuseFailAlloc_3485_; 
v_reuseFailAlloc_3485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3485_, 0, v_size_x27_3473_);
lean_ctor_set(v_reuseFailAlloc_3485_, 1, v_val_3482_);
v___x_3484_ = v_reuseFailAlloc_3485_;
goto v_reusejp_3483_;
}
v_reusejp_3483_:
{
return v___x_3484_;
}
}
else
{
lean_object* v___x_3487_; 
if (v_isShared_3456_ == 0)
{
lean_ctor_set(v___x_3455_, 1, v_buckets_x27_3475_);
lean_ctor_set(v___x_3455_, 0, v_size_x27_3473_);
v___x_3487_ = v___x_3455_;
goto v_reusejp_3486_;
}
else
{
lean_object* v_reuseFailAlloc_3488_; 
v_reuseFailAlloc_3488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3488_, 0, v_size_x27_3473_);
lean_ctor_set(v_reuseFailAlloc_3488_, 1, v_buckets_x27_3475_);
v___x_3487_ = v_reuseFailAlloc_3488_;
goto v_reusejp_3486_;
}
v_reusejp_3486_:
{
return v___x_3487_;
}
}
}
else
{
lean_object* v___x_3489_; lean_object* v_buckets_x27_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3494_; 
lean_inc(v_bkt_3470_);
v___x_3489_ = lean_box(0);
v_buckets_x27_3490_ = lean_array_uset(v_buckets_3453_, v___x_3469_, v___x_3489_);
v___x_3491_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(v_a_3450_, v_b_3451_, v_bkt_3470_);
v___x_3492_ = lean_array_uset(v_buckets_x27_3490_, v___x_3469_, v___x_3491_);
if (v_isShared_3456_ == 0)
{
lean_ctor_set(v___x_3455_, 1, v___x_3492_);
v___x_3494_ = v___x_3455_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3495_; 
v_reuseFailAlloc_3495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3495_, 0, v_size_3452_);
lean_ctor_set(v_reuseFailAlloc_3495_, 1, v___x_3492_);
v___x_3494_ = v_reuseFailAlloc_3495_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
return v___x_3494_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(lean_object* v_as_3497_, size_t v_sz_3498_, size_t v_i_3499_, lean_object* v_b_3500_){
_start:
{
uint8_t v___x_3502_; 
v___x_3502_ = lean_usize_dec_lt(v_i_3499_, v_sz_3498_);
if (v___x_3502_ == 0)
{
uint8_t v_tag_3503_; 
v_tag_3503_ = 0;
struct lean_results_1 _res = {v_b_3500_, v_tag_3503_};
return _res;
}
else
{
lean_object* v_fst_3504_; lean_object* v_snd_3505_; lean_object* v___x_3507_; uint8_t v_isShared_3508_; uint8_t v_isSharedCheck_3522_; 
v_fst_3504_ = lean_ctor_get(v_b_3500_, 0);
v_snd_3505_ = lean_ctor_get(v_b_3500_, 1);
v_isSharedCheck_3522_ = !lean_is_exclusive(v_b_3500_);
if (v_isSharedCheck_3522_ == 0)
{
v___x_3507_ = v_b_3500_;
v_isShared_3508_ = v_isSharedCheck_3522_;
goto v_resetjp_3506_;
}
else
{
lean_inc(v_snd_3505_);
lean_inc(v_fst_3504_);
lean_dec(v_b_3500_);
v___x_3507_ = lean_box(0);
v_isShared_3508_ = v_isSharedCheck_3522_;
goto v_resetjp_3506_;
}
v_resetjp_3506_:
{
lean_object* v_a_3509_; lean_object* v_fvar_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3516_; 
v_a_3509_ = lean_array_uget_borrowed(v_as_3497_, v_i_3499_);
v_fvar_3510_ = lean_ctor_get(v_a_3509_, 0);
v___x_3511_ = l_Lean_Expr_fvarId_x21(v_fvar_3510_);
lean_inc(v_snd_3505_);
v___x_3512_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(v_fst_3504_, v___x_3511_, v_snd_3505_);
v___x_3513_ = lean_unsigned_to_nat(1u);
v___x_3514_ = lean_nat_add(v_snd_3505_, v___x_3513_);
lean_dec(v_snd_3505_);
if (v_isShared_3508_ == 0)
{
lean_ctor_set(v___x_3507_, 1, v___x_3514_);
lean_ctor_set(v___x_3507_, 0, v___x_3512_);
v___x_3516_ = v___x_3507_;
goto v_reusejp_3515_;
}
else
{
lean_object* v_reuseFailAlloc_3521_; 
v_reuseFailAlloc_3521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3521_, 0, v___x_3512_);
lean_ctor_set(v_reuseFailAlloc_3521_, 1, v___x_3514_);
v___x_3516_ = v_reuseFailAlloc_3521_;
goto v_reusejp_3515_;
}
v_reusejp_3515_:
{
size_t v___x_3517_; size_t v___x_3518_; 
v___x_3517_ = ((size_t)1ULL);
v___x_3518_ = lean_usize_add(v_i_3499_, v___x_3517_);
v_i_3499_ = v___x_3518_;
v_b_3500_ = v___x_3516_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg___boxed(lean_object* v_as_3523_, lean_object* v_sz_3524_, lean_object* v_i_3525_, lean_object* v_b_3526_, lean_object* v___y_3527_){
_start:
{
size_t v_sz_boxed_3528_; size_t v_i_boxed_3529_; lean_object* v_res_3530_; 
v_sz_boxed_3528_ = lean_unbox_usize(v_sz_3524_);
lean_dec(v_sz_3524_);
v_i_boxed_3529_ = lean_unbox_usize(v_i_3525_);
lean_dec(v_i_3525_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(v_as_3523_, v_sz_boxed_3528_, v_i_boxed_3529_, v_b_3526_);
v_res_3530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3530_, 0, _res.v0);
}
lean_dec_ref(v_as_3523_);
return v_res_3530_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0(void){
_start:
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3531_ = lean_box(0);
v___x_3532_ = lean_unsigned_to_nat(16u);
v___x_3533_ = lean_mk_array(v___x_3532_, v___x_3531_);
return v___x_3533_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1(void){
_start:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3534_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0);
v___x_3535_ = lean_unsigned_to_nat(0u);
v___x_3536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3536_, 0, v___x_3535_);
lean_ctor_set(v___x_3536_, 1, v___x_3534_);
return v___x_3536_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2(void){
_start:
{
lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3537_ = lean_unsigned_to_nat(0u);
v___x_3538_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1);
v___x_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3538_);
lean_ctor_set(v___x_3539_, 1, v___x_3537_);
return v___x_3539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(lean_object* v_e_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_){
_start:
{
lean_object* v___x_3549_; lean_object* v_decls_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; uint8_t v___x_3553_; 
v___x_3549_ = lean_st_ref_get(v_a_3541_);
v_decls_3550_ = lean_ctor_get(v___x_3549_, 3);
lean_inc_ref(v_decls_3550_);
lean_dec(v___x_3549_);
v___x_3551_ = lean_array_get_size(v_decls_3550_);
v___x_3552_ = lean_unsigned_to_nat(0u);
v___x_3553_ = lean_nat_dec_eq(v___x_3551_, v___x_3552_);
if (v___x_3553_ == 0)
{
lean_object* v___x_3554_; lean_object* v___x_3555_; size_t v_sz_3556_; size_t v___x_3557_; lean_object* v___y_3558_; uint8_t v___y_3559_; 
v___x_3554_ = lean_unsigned_to_nat(16u);
v___x_3555_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2);
v_sz_3556_ = lean_array_size(v_decls_3550_);
v___x_3557_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(v_decls_3550_, v_sz_3556_, v___x_3557_, v___x_3555_);
v___y_3558_ = _res.v0;
v___y_3559_ = _res.v1;
}
if (v___y_3559_ == 0)
{
lean_object* v_fst_3560_; lean_object* v___x_3562_; uint8_t v_isShared_3563_; uint8_t v_isSharedCheck_3590_; 
v_fst_3560_ = lean_ctor_get(v___y_3558_, 0);
v_isSharedCheck_3590_ = !lean_is_exclusive(v___y_3558_);
if (v_isSharedCheck_3590_ == 0)
{
lean_object* v_unused_3591_; 
v_unused_3591_ = lean_ctor_get(v___y_3558_, 1);
lean_dec(v_unused_3591_);
v___x_3562_ = v___y_3558_;
v_isShared_3563_ = v_isSharedCheck_3590_;
goto v_resetjp_3561_;
}
else
{
lean_inc(v_fst_3560_);
lean_dec(v___y_3558_);
v___x_3562_ = lean_box(0);
v_isShared_3563_ = v_isSharedCheck_3590_;
goto v_resetjp_3561_;
}
v_resetjp_3561_:
{
lean_object* v_a_3565_; lean_object* v___x_3576_; uint8_t v_debug_3577_; lean_object* v___x_3578_; lean_object* v___f_3579_; lean_object* v___x_3580_; lean_object* v_env_3581_; lean_object* v___x_3582_; lean_object* v___y_3583_; uint8_t v___y_3584_; 
v___x_3576_ = lean_st_ref_get(v_a_3543_);
v_debug_3577_ = lean_ctor_get_uint8(v___x_3576_, sizeof(void*)*13);
lean_dec(v___x_3576_);
v___x_3578_ = lean_box(v_debug_3577_);
lean_inc(v_fst_3560_);
v___f_3579_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0___boxed), 8, 6);
lean_closure_set(v___f_3579_, 0, v_e_3540_);
lean_closure_set(v___f_3579_, 1, v___x_3554_);
lean_closure_set(v___f_3579_, 2, v___x_3552_);
lean_closure_set(v___f_3579_, 3, v_fst_3560_);
lean_closure_set(v___f_3579_, 4, v___x_3551_);
lean_closure_set(v___f_3579_, 5, v___x_3578_);
v___x_3580_ = lean_st_ref_get(v_a_3547_);
v_env_3581_ = lean_ctor_get(v___x_3580_, 0);
lean_inc_ref(v_env_3581_);
lean_dec(v___x_3580_);
v___x_3582_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_3582_, 0, v_env_3581_);
lean_ctor_set_uint8(v___x_3582_, sizeof(void*)*1, v___x_3553_);
lean_ctor_set_uint8(v___x_3582_, sizeof(void*)*1 + 1, v___x_3553_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_3579_, v___x_3582_, v_a_3543_);
v___y_3583_ = _res.v0;
v___y_3584_ = _res.v1;
}
if (v___y_3584_ == 0)
{
if (lean_obj_tag(v___y_3583_) == 0)
{
lean_object* v___x_3585_; lean_object* v___y_3586_; uint8_t v___y_3587_; 
lean_dec_ref_known(v___y_3583_, 1);
v___x_3585_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v___x_3585_, v_a_3542_, v_a_3543_, v_a_3544_, v_a_3545_, v_a_3546_, v_a_3547_);
v___y_3586_ = _res.v0;
v___y_3587_ = _res.v1;
}
if (v___y_3587_ == 0)
{
v_a_3565_ = v___y_3586_;
goto v___jp_3564_;
}
else
{
lean_del_object(v___x_3562_);
lean_dec(v_fst_3560_);
lean_dec_ref(v_decls_3550_);
struct lean_results_1 _res = {v___y_3586_, v___y_3587_};
return _res;
}
}
else
{
lean_object* v_a_3588_; 
v_a_3588_ = lean_ctor_get(v___y_3583_, 0);
lean_inc(v_a_3588_);
lean_dec_ref_known(v___y_3583_, 1);
v_a_3565_ = v_a_3588_;
goto v___jp_3564_;
}
}
else
{
uint8_t v_tag_3589_; 
lean_del_object(v___x_3562_);
lean_dec(v_fst_3560_);
lean_dec_ref(v_decls_3550_);
v_tag_3589_ = 1;
struct lean_results_1 _res = {v___y_3583_, v_tag_3589_};
return _res;
}
v___jp_3564_:
{
lean_object* v___x_3566_; lean_object* v___x_3568_; 
v___x_3566_ = l_Array_reverse___redArg(v_decls_3550_);
if (v_isShared_3563_ == 0)
{
lean_ctor_set(v___x_3562_, 1, v___x_3551_);
lean_ctor_set(v___x_3562_, 0, v_a_3565_);
v___x_3568_ = v___x_3562_;
goto v_reusejp_3567_;
}
else
{
lean_object* v_reuseFailAlloc_3575_; 
v_reuseFailAlloc_3575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3575_, 0, v_a_3565_);
lean_ctor_set(v_reuseFailAlloc_3575_, 1, v___x_3551_);
v___x_3568_ = v_reuseFailAlloc_3575_;
goto v_reusejp_3567_;
}
v_reusejp_3567_:
{
size_t v_sz_3569_; lean_object* v___y_3570_; uint8_t v___y_3571_; 
v_sz_3569_ = lean_array_size(v___x_3566_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(v_fst_3560_, v___x_3551_, v___x_3566_, v_sz_3569_, v___x_3557_, v___x_3568_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_, v_a_3545_, v_a_3546_, v_a_3547_);
v___y_3570_ = _res.v0;
v___y_3571_ = _res.v1;
}
lean_dec_ref(v___x_3566_);
if (v___y_3571_ == 0)
{
lean_object* v_fst_3572_; uint8_t v_tag_3573_; 
v_fst_3572_ = lean_ctor_get(v___y_3570_, 0);
lean_inc(v_fst_3572_);
lean_dec(v___y_3570_);
v_tag_3573_ = 0;
struct lean_results_1 _res = {v_fst_3572_, v_tag_3573_};
return _res;
}
else
{
uint8_t v_tag_3574_; 
v_tag_3574_ = 1;
struct lean_results_1 _res = {v___y_3570_, v_tag_3574_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3592_; 
lean_dec_ref(v_decls_3550_);
lean_dec_ref(v_e_3540_);
v_tag_3592_ = 1;
struct lean_results_1 _res = {v___y_3558_, v_tag_3592_};
return _res;
}
}
else
{
uint8_t v_tag_3593_; 
lean_dec_ref(v_decls_3550_);
v_tag_3593_ = 0;
struct lean_results_1 _res = {v_e_3540_, v_tag_3593_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___boxed(lean_object* v_e_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_){
_start:
{
lean_object* v_res_3603_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(v_e_3594_, v_a_3595_, v_a_3596_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_, v_a_3601_);
v_res_3603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3603_, 0, _res.v0);
}
lean_dec(v_a_3601_);
lean_dec_ref(v_a_3600_);
lean_dec(v_a_3599_);
lean_dec_ref(v_a_3598_);
lean_dec(v_a_3597_);
lean_dec_ref(v_a_3596_);
lean_dec(v_a_3595_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0(lean_object* v_00_u03b2_3604_, lean_object* v_m_3605_, lean_object* v_a_3606_, lean_object* v_b_3607_){
_start:
{
lean_object* v___x_3608_; 
v___x_3608_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(v_m_3605_, v_a_3606_, v_b_3607_);
return v___x_3608_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1(lean_object* v_as_3609_, size_t v_sz_3610_, size_t v_i_3611_, lean_object* v_b_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(v_as_3609_, v_sz_3610_, v_i_3611_, v_b_3612_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___boxed(lean_object* v_as_3623_, lean_object* v_sz_3624_, lean_object* v_i_3625_, lean_object* v_b_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_){
_start:
{
size_t v_sz_boxed_3635_; size_t v_i_boxed_3636_; lean_object* v_res_3637_; 
v_sz_boxed_3635_ = lean_unbox_usize(v_sz_3624_);
lean_dec(v_sz_3624_);
v_i_boxed_3636_ = lean_unbox_usize(v_i_3625_);
lean_dec(v_i_3625_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1(v_as_3623_, v_sz_boxed_3635_, v_i_boxed_3636_, v_b_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v_res_3637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3637_, 0, _res.v0);
}
lean_dec(v___y_3633_);
lean_dec_ref(v___y_3632_);
lean_dec(v___y_3631_);
lean_dec_ref(v___y_3630_);
lean_dec(v___y_3629_);
lean_dec_ref(v___y_3628_);
lean_dec(v___y_3627_);
lean_dec_ref(v_as_3623_);
return v_res_3637_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2(lean_object* v_00_u03b2_3638_, lean_object* v_m_3639_, lean_object* v_a_3640_){
_start:
{
lean_object* v___x_3641_; 
v___x_3641_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v_m_3639_, v_a_3640_);
return v___x_3641_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___boxed(lean_object* v_00_u03b2_3642_, lean_object* v_m_3643_, lean_object* v_a_3644_){
_start:
{
lean_object* v_res_3645_; 
v_res_3645_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2(v_00_u03b2_3642_, v_m_3643_, v_a_3644_);
lean_dec(v_a_3644_);
lean_dec_ref(v_m_3643_);
return v_res_3645_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0(lean_object* v_00_u03b2_3646_, lean_object* v_a_3647_, lean_object* v_x_3648_){
_start:
{
uint8_t v___x_3649_; 
v___x_3649_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(v_a_3647_, v_x_3648_);
return v___x_3649_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3650_, lean_object* v_a_3651_, lean_object* v_x_3652_){
_start:
{
uint8_t v_res_3653_; lean_object* v_r_3654_; 
v_res_3653_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0(v_00_u03b2_3650_, v_a_3651_, v_x_3652_);
lean_dec(v_x_3652_);
lean_dec(v_a_3651_);
v_r_3654_ = lean_box(v_res_3653_);
return v_r_3654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1(lean_object* v_00_u03b2_3655_, lean_object* v_data_3656_){
_start:
{
lean_object* v___x_3657_; 
v___x_3657_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(v_data_3656_);
return v___x_3657_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2(lean_object* v_00_u03b2_3658_, lean_object* v_a_3659_, lean_object* v_b_3660_, lean_object* v_x_3661_){
_start:
{
lean_object* v___x_3662_; 
v___x_3662_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(v_a_3659_, v_b_3660_, v_x_3661_);
return v___x_3662_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5(lean_object* v_00_u03b2_3663_, lean_object* v_a_3664_, lean_object* v_x_3665_){
_start:
{
lean_object* v___x_3666_; 
v___x_3666_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(v_a_3664_, v_x_3665_);
return v___x_3666_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___boxed(lean_object* v_00_u03b2_3667_, lean_object* v_a_3668_, lean_object* v_x_3669_){
_start:
{
lean_object* v_res_3670_; 
v_res_3670_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5(v_00_u03b2_3667_, v_a_3668_, v_x_3669_);
lean_dec(v_x_3669_);
lean_dec(v_a_3668_);
return v_res_3670_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_3671_, lean_object* v_i_3672_, lean_object* v_source_3673_, lean_object* v_target_3674_){
_start:
{
lean_object* v___x_3675_; 
v___x_3675_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(v_i_3672_, v_source_3673_, v_target_3674_);
return v___x_3675_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10(lean_object* v_00_u03b2_3676_, lean_object* v_x_3677_, lean_object* v_x_3678_){
_start:
{
lean_object* v___x_3679_; 
v___x_3679_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(v_x_3677_, v_x_3678_);
return v___x_3679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(lean_object* v_msg_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_){
_start:
{
lean_object* v_ref_3686_; lean_object* v___y_3687_; uint8_t v___y_3688_; lean_object* v___x_3689_; uint8_t v_tag_3690_; 
v_ref_3686_ = lean_ctor_get(v___y_3683_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(v_msg_3680_, v___y_3681_, v___y_3682_, v___y_3683_, v___y_3684_);
v___y_3687_ = _res.v0;
v___y_3688_ = _res.v1;
}
lean_inc(v_ref_3686_);
v___x_3689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3689_, 0, v_ref_3686_);
lean_ctor_set(v___x_3689_, 1, v___y_3687_);
v_tag_3690_ = 1;
struct lean_results_1 _res = {v___x_3689_, v_tag_3690_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg___boxed(lean_object* v_msg_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_){
_start:
{
lean_object* v_res_3697_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(v_msg_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_);
v_res_3697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3697_, 0, _res.v0);
}
lean_dec(v___y_3695_);
lean_dec_ref(v___y_3694_);
lean_dec(v___y_3693_);
lean_dec_ref(v___y_3692_);
return v_res_3697_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__0(void){
_start:
{
lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; 
v___x_3698_ = lean_box(0);
v___x_3699_ = lean_unsigned_to_nat(16u);
v___x_3700_ = lean_mk_array(v___x_3699_, v___x_3698_);
return v___x_3700_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__1(void){
_start:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
v___x_3701_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__0, &l_Lean_Meta_Sym_liftLets___closed__0_once, _init_l_Lean_Meta_Sym_liftLets___closed__0);
v___x_3702_ = lean_unsigned_to_nat(0u);
v___x_3703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3703_, 0, v___x_3702_);
lean_ctor_set(v___x_3703_, 1, v___x_3701_);
return v___x_3703_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__3(void){
_start:
{
lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3706_ = ((lean_object*)(l_Lean_Meta_Sym_liftLets___closed__2));
v___x_3707_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__1, &l_Lean_Meta_Sym_liftLets___closed__1_once, _init_l_Lean_Meta_Sym_liftLets___closed__1);
v___x_3708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3708_, 0, v___x_3707_);
lean_ctor_set(v___x_3708_, 1, v___x_3707_);
lean_ctor_set(v___x_3708_, 2, v___x_3707_);
lean_ctor_set(v___x_3708_, 3, v___x_3706_);
lean_ctor_set(v___x_3708_, 4, v___x_3707_);
return v___x_3708_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__5(void){
_start:
{
lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3710_ = ((lean_object*)(l_Lean_Meta_Sym_liftLets___closed__4));
v___x_3711_ = l_Lean_stringToMessageData(v___x_3710_);
return v___x_3711_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_liftLets(lean_object* v_e_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_){
_start:
{
lean_object* v___y_3721_; lean_object* v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v___y_3725_; lean_object* v___y_3726_; uint8_t v___x_3736_; 
v___x_3736_ = l_Lean_Expr_hasLooseBVars(v_e_3712_);
if (v___x_3736_ == 0)
{
v___y_3721_ = v_a_3713_;
v___y_3722_ = v_a_3714_;
v___y_3723_ = v_a_3715_;
v___y_3724_ = v_a_3716_;
v___y_3725_ = v_a_3717_;
v___y_3726_ = v_a_3718_;
goto v___jp_3720_;
}
else
{
lean_object* v___x_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; uint8_t v_tag_3740_; 
lean_dec_ref(v_e_3712_);
v___x_3737_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__5, &l_Lean_Meta_Sym_liftLets___closed__5_once, _init_l_Lean_Meta_Sym_liftLets___closed__5);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(v___x_3737_, v_a_3715_, v_a_3716_, v_a_3717_, v_a_3718_);
v___y_3738_ = _res.v0;
v___y_3739_ = _res.v1;
}
v_tag_3740_ = 1;
struct lean_results_1 _res = {v___y_3738_, v_tag_3740_};
return _res;
}
v___jp_3720_:
{
lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___y_3730_; uint8_t v___y_3731_; 
v___x_3727_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3);
v___x_3728_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__3, &l_Lean_Meta_Sym_liftLets___closed__3_once, _init_l_Lean_Meta_Sym_liftLets___closed__3);
v___x_3729_ = lean_st_mk_ref(v___x_3728_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v___x_3727_, v_e_3712_, v___x_3729_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_);
v___y_3730_ = _res.v0;
v___y_3731_ = _res.v1;
}
if (v___y_3731_ == 0)
{
lean_object* v___y_3732_; uint8_t v___y_3733_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(v___y_3730_, v___x_3729_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_);
v___y_3732_ = _res.v0;
v___y_3733_ = _res.v1;
}
if (v___y_3733_ == 0)
{
lean_object* v___x_3734_; uint8_t v_tag_3735_; 
v___x_3734_ = lean_st_ref_get(v___x_3729_);
lean_dec(v___x_3729_);
lean_dec(v___x_3734_);
v_tag_3735_ = 0;
struct lean_results_1 _res = {v___y_3732_, v_tag_3735_};
return _res;
}
else
{
lean_dec(v___x_3729_);
struct lean_results_1 _res = {v___y_3732_, v___y_3733_};
return _res;
}
}
else
{
lean_dec(v___x_3729_);
struct lean_results_1 _res = {v___y_3730_, v___y_3731_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_liftLets___boxed(lean_object* v_e_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_, lean_object* v_a_3747_, lean_object* v_a_3748_){
_start:
{
lean_object* v_res_3749_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_liftLets(v_e_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_, v_a_3746_, v_a_3747_);
v_res_3749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3749_, 0, _res.v0);
}
lean_dec(v_a_3747_);
lean_dec_ref(v_a_3746_);
lean_dec(v_a_3745_);
lean_dec_ref(v_a_3744_);
lean_dec(v_a_3743_);
lean_dec_ref(v_a_3742_);
return v_res_3749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0(lean_object* v_00_u03b1_3750_, lean_object* v_msg_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(v_msg_3751_, v___y_3754_, v___y_3755_, v___y_3756_, v___y_3757_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___boxed(lean_object* v_00_u03b1_3761_, lean_object* v_msg_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_){
_start:
{
lean_object* v_res_3770_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0(v_00_u03b1_3761_, v_msg_3762_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_, v___y_3767_, v___y_3768_);
v_res_3770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3770_, 0, _res.v0);
}
lean_dec(v___y_3768_);
lean_dec_ref(v___y_3767_);
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec(v___y_3764_);
lean_dec_ref(v___y_3763_);
return v_res_3770_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_LiftLet(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default = _init_l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default();
lean_mark_persistent(l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default);
l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instInhabitedDecl = _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instInhabitedDecl();
lean_mark_persistent(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_instInhabitedDecl);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_LiftLet(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_LiftLet(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_LiftLet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_LiftLet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_LiftLet(builtin);
}
#ifdef __cplusplus
}
#endif
