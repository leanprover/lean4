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
lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_liftLets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_liftLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
v_res_253_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0(v_fn_243_, v_arg_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_);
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
v_res_263_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_e_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(lean_object* v_e_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_e_274_; lean_object* v_k_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___y_282_; 
switch(lean_ptr_tag(v_e_264_))
{
case 8:
{
uint8_t v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
lean_dec_ref_known(v_e_264_, 4);
v___x_318_ = 1;
v___x_319_ = lean_box(v___x_318_);
v___x_320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
return v___x_320_;
}
case 5:
{
lean_object* v_fn_321_; lean_object* v_arg_322_; lean_object* v___f_323_; 
v_fn_321_ = lean_ctor_get(v_e_264_, 0);
v_arg_322_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_arg_322_);
lean_inc_ref(v_fn_321_);
v___f_323_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0___boxed), 10, 2);
lean_closure_set(v___f_323_, 0, v_fn_321_);
lean_closure_set(v___f_323_, 1, v_arg_322_);
v_e_274_ = v_e_264_;
v_k_275_ = v___f_323_;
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
lean_object* v_expr_324_; lean_object* v___x_325_; 
v_expr_324_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_expr_324_);
v___x_325_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___boxed), 9, 1);
lean_closure_set(v___x_325_, 0, v_expr_324_);
v_e_274_ = v_e_264_;
v_k_275_ = v___x_325_;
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
lean_object* v_struct_326_; lean_object* v___x_327_; 
v_struct_326_ = lean_ctor_get(v_e_264_, 2);
lean_inc_ref(v_struct_326_);
v___x_327_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___boxed), 9, 1);
lean_closure_set(v___x_327_, 0, v_struct_326_);
v_e_274_ = v_e_264_;
v_k_275_ = v___x_327_;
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
uint8_t v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
lean_dec_ref(v_e_264_);
v___x_328_ = 0;
v___x_329_ = lean_box(v___x_328_);
v___x_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
return v___x_330_;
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
lean_object* v_val_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_293_; 
lean_dec_ref(v_k_275_);
lean_dec_ref(v_e_274_);
v_val_286_ = lean_ctor_get(v___x_285_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v___x_285_);
if (v_isSharedCheck_293_ == 0)
{
v___x_288_ = v___x_285_;
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_val_286_);
lean_dec(v___x_285_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_293_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_291_; 
if (v_isShared_289_ == 0)
{
lean_ctor_set_tag(v___x_288_, 0);
v___x_291_ = v___x_288_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_val_286_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
}
else
{
lean_object* v___x_294_; 
lean_dec(v___x_285_);
lean_inc(v___y_282_);
lean_inc_ref(v___y_281_);
lean_inc(v___y_280_);
lean_inc_ref(v___y_279_);
lean_inc(v___y_278_);
lean_inc_ref(v___y_277_);
lean_inc(v___y_276_);
v___x_294_ = lean_apply_8(v_k_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_, lean_box(0));
if (lean_ptr_tag(v___x_294_) == 0)
{
lean_object* v_a_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_317_; 
v_a_295_ = lean_ctor_get(v___x_294_, 0);
v_isSharedCheck_317_ = !lean_is_exclusive(v___x_294_);
if (v_isSharedCheck_317_ == 0)
{
v___x_297_ = v___x_294_;
v_isShared_298_ = v_isSharedCheck_317_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_a_295_);
lean_dec(v___x_294_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_317_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v_cache_300_; lean_object* v_cacheClosed_301_; lean_object* v_hasLetCache_302_; lean_object* v_decls_303_; lean_object* v_valueMap_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_316_; 
v___x_299_ = lean_st_ref_take(v___y_276_);
v_cache_300_ = lean_ctor_get(v___x_299_, 0);
v_cacheClosed_301_ = lean_ctor_get(v___x_299_, 1);
v_hasLetCache_302_ = lean_ctor_get(v___x_299_, 2);
v_decls_303_ = lean_ctor_get(v___x_299_, 3);
v_valueMap_304_ = lean_ctor_get(v___x_299_, 4);
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_299_);
if (v_isSharedCheck_316_ == 0)
{
v___x_306_ = v___x_299_;
v_isShared_307_ = v_isSharedCheck_316_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_valueMap_304_);
lean_inc(v_decls_303_);
lean_inc(v_hasLetCache_302_);
lean_inc(v_cacheClosed_301_);
lean_inc(v_cache_300_);
lean_dec(v___x_299_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_316_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_310_; 
lean_inc(v_a_295_);
v___x_308_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(v_hasLetCache_302_, v_e_274_, v_a_295_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 2, v___x_308_);
v___x_310_ = v___x_306_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_cache_300_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_cacheClosed_301_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v___x_308_);
lean_ctor_set(v_reuseFailAlloc_315_, 3, v_decls_303_);
lean_ctor_set(v_reuseFailAlloc_315_, 4, v_valueMap_304_);
v___x_310_ = v_reuseFailAlloc_315_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_311_; lean_object* v___x_313_; 
v___x_311_ = lean_st_ref_put(v___y_276_, v___x_310_);
if (v_isShared_298_ == 0)
{
v___x_313_ = v___x_297_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_a_295_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_274_);
return v___x_294_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet___lam__0(lean_object* v_fn_331_, lean_object* v_arg_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_fn_331_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
if (lean_ptr_tag(v___x_341_) == 0)
{
lean_object* v_a_342_; uint8_t v___x_343_; 
v_a_342_ = lean_ctor_get(v___x_341_, 0);
v___x_343_ = lean_unbox(v_a_342_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; 
lean_dec_ref_known(v___x_341_, 1);
v___x_344_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_arg_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
return v___x_344_;
}
else
{
lean_dec_ref(v_arg_332_);
return v___x_341_;
}
}
else
{
lean_dec_ref(v_arg_332_);
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0(lean_object* v_00_u03b2_345_, lean_object* v_m_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(v_m_346_, v_a_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___boxed(lean_object* v_00_u03b2_349_, lean_object* v_m_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0(v_00_u03b2_349_, v_m_350_, v_a_351_);
lean_dec_ref(v_a_351_);
lean_dec_ref(v_m_350_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1(lean_object* v_00_u03b2_353_, lean_object* v_m_354_, lean_object* v_a_355_, lean_object* v_b_356_){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(v_m_354_, v_a_355_, v_b_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0(lean_object* v_00_u03b2_358_, lean_object* v_a_359_, lean_object* v_x_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___redArg(v_a_359_, v_x_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0___boxed(lean_object* v_00_u03b2_362_, lean_object* v_a_363_, lean_object* v_x_364_){
_start:
{
lean_object* v_res_365_; 
v_res_365_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0_spec__0(v_00_u03b2_362_, v_a_363_, v_x_364_);
lean_dec(v_x_364_);
lean_dec_ref(v_a_363_);
return v_res_365_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2(lean_object* v_00_u03b2_366_, lean_object* v_a_367_, lean_object* v_x_368_){
_start:
{
uint8_t v___x_369_; 
v___x_369_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___redArg(v_a_367_, v_x_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2___boxed(lean_object* v_00_u03b2_370_, lean_object* v_a_371_, lean_object* v_x_372_){
_start:
{
uint8_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__2(v_00_u03b2_370_, v_a_371_, v_x_372_);
lean_dec(v_x_372_);
lean_dec_ref(v_a_371_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3(lean_object* v_00_u03b2_375_, lean_object* v_data_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3___redArg(v_data_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4(lean_object* v_00_u03b2_378_, lean_object* v_a_379_, lean_object* v_b_380_, lean_object* v_x_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__4___redArg(v_a_379_, v_b_380_, v_x_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_383_, lean_object* v_i_384_, lean_object* v_source_385_, lean_object* v_target_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4___redArg(v_i_384_, v_source_385_, v_target_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_388_, lean_object* v_x_389_, lean_object* v_x_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1_spec__3_spec__4_spec__5___redArg(v_x_389_, v_x_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(lean_object* v_fvarId_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = l_Lean_Expr_fvar___override(v_fvarId_392_);
v___x_396_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_395_, v___y_393_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg___boxed(lean_object* v_fvarId_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(v_fvarId_397_, v___y_398_);
lean_dec(v___y_398_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2(lean_object* v_fvarId_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(v_fvarId_401_, v___y_404_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___boxed(lean_object* v_fvarId_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v_res_420_; 
v_res_420_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2(v_fvarId_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
lean_dec(v___y_412_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(lean_object* v___y_421_){
_start:
{
lean_object* v___x_423_; lean_object* v_ngen_424_; lean_object* v_namePrefix_425_; lean_object* v_idx_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_456_; 
v___x_423_ = lean_st_ref_get(v___y_421_);
v_ngen_424_ = lean_ctor_get(v___x_423_, 2);
lean_inc_ref(v_ngen_424_);
lean_dec(v___x_423_);
v_namePrefix_425_ = lean_ctor_get(v_ngen_424_, 0);
v_idx_426_ = lean_ctor_get(v_ngen_424_, 1);
v_isSharedCheck_456_ = !lean_is_exclusive(v_ngen_424_);
if (v_isSharedCheck_456_ == 0)
{
v___x_428_ = v_ngen_424_;
v_isShared_429_ = v_isSharedCheck_456_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_idx_426_);
lean_inc(v_namePrefix_425_);
lean_dec(v_ngen_424_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_456_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v_r_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_434_; 
lean_inc(v_idx_426_);
lean_inc(v_namePrefix_425_);
v_r_430_ = l_Lean_Name_num___override(v_namePrefix_425_, v_idx_426_);
v___x_431_ = lean_unsigned_to_nat(1u);
v___x_432_ = lean_nat_add(v_idx_426_, v___x_431_);
lean_dec(v_idx_426_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 1, v___x_432_);
v___x_434_ = v___x_428_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v_namePrefix_425_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v___x_432_);
v___x_434_ = v_reuseFailAlloc_455_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
lean_object* v___x_435_; lean_object* v_env_436_; lean_object* v_nextMacroScope_437_; lean_object* v_auxDeclNGen_438_; lean_object* v_traceState_439_; lean_object* v_cache_440_; lean_object* v_recordedDeps_441_; lean_object* v_messages_442_; lean_object* v_infoState_443_; lean_object* v_snapshotTasks_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_453_; 
v___x_435_ = lean_st_ref_take(v___y_421_);
v_env_436_ = lean_ctor_get(v___x_435_, 0);
v_nextMacroScope_437_ = lean_ctor_get(v___x_435_, 1);
v_auxDeclNGen_438_ = lean_ctor_get(v___x_435_, 3);
v_traceState_439_ = lean_ctor_get(v___x_435_, 4);
v_cache_440_ = lean_ctor_get(v___x_435_, 5);
v_recordedDeps_441_ = lean_ctor_get(v___x_435_, 6);
v_messages_442_ = lean_ctor_get(v___x_435_, 7);
v_infoState_443_ = lean_ctor_get(v___x_435_, 8);
v_snapshotTasks_444_ = lean_ctor_get(v___x_435_, 9);
v_isSharedCheck_453_ = !lean_is_exclusive(v___x_435_);
if (v_isSharedCheck_453_ == 0)
{
lean_object* v_unused_454_; 
v_unused_454_ = lean_ctor_get(v___x_435_, 2);
lean_dec(v_unused_454_);
v___x_446_ = v___x_435_;
v_isShared_447_ = v_isSharedCheck_453_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_snapshotTasks_444_);
lean_inc(v_infoState_443_);
lean_inc(v_messages_442_);
lean_inc(v_recordedDeps_441_);
lean_inc(v_cache_440_);
lean_inc(v_traceState_439_);
lean_inc(v_auxDeclNGen_438_);
lean_inc(v_nextMacroScope_437_);
lean_inc(v_env_436_);
lean_dec(v___x_435_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_453_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 2, v___x_434_);
v___x_449_ = v___x_446_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v_env_436_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_nextMacroScope_437_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v_auxDeclNGen_438_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v_traceState_439_);
lean_ctor_set(v_reuseFailAlloc_452_, 5, v_cache_440_);
lean_ctor_set(v_reuseFailAlloc_452_, 6, v_recordedDeps_441_);
lean_ctor_set(v_reuseFailAlloc_452_, 7, v_messages_442_);
lean_ctor_set(v_reuseFailAlloc_452_, 8, v_infoState_443_);
lean_ctor_set(v_reuseFailAlloc_452_, 9, v_snapshotTasks_444_);
v___x_449_ = v_reuseFailAlloc_452_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_450_ = lean_st_ref_put(v___y_421_, v___x_449_);
v___x_451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_451_, 0, v_r_430_);
return v___x_451_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg___boxed(lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
lean_object* v_res_459_; 
v_res_459_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(v___y_457_);
lean_dec(v___y_457_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v___x_468_; lean_object* v_a_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_476_; 
v___x_468_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(v___y_466_);
v_a_469_ = lean_ctor_get(v___x_468_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_468_);
if (v_isSharedCheck_476_ == 0)
{
v___x_471_ = v___x_468_;
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_a_469_);
lean_dec(v___x_468_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
if (v_isShared_472_ == 0)
{
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_469_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1___boxed(lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(lean_object* v_a_486_, lean_object* v_x_487_){
_start:
{
if (!lean_is_scalar(v_x_487_))
{
lean_object* v_key_489_; lean_object* v_value_490_; lean_object* v_tail_491_; lean_object* v_fst_492_; lean_object* v_snd_493_; lean_object* v_fst_494_; lean_object* v_snd_495_; size_t v___x_496_; size_t v___x_497_; uint8_t v___x_498_; 
v_key_489_ = lean_ctor_get(v_x_487_, 0);
v_value_490_ = lean_ctor_get(v_x_487_, 1);
v_tail_491_ = lean_ctor_get(v_x_487_, 2);
v_fst_492_ = lean_ctor_get(v_key_489_, 0);
v_snd_493_ = lean_ctor_get(v_key_489_, 1);
v_fst_494_ = lean_ctor_get(v_a_486_, 0);
v_snd_495_ = lean_ctor_get(v_a_486_, 1);
v___x_496_ = lean_ptr_addr(v_fst_492_);
v___x_497_ = lean_ptr_addr(v_fst_494_);
v___x_498_ = lean_usize_dec_eq(v___x_496_, v___x_497_);
if (v___x_498_ == 0)
{
v_x_487_ = v_tail_491_;
goto _start;
}
else
{
size_t v___x_500_; size_t v___x_501_; uint8_t v___x_502_; 
v___x_500_ = lean_ptr_addr(v_snd_493_);
v___x_501_ = lean_ptr_addr(v_snd_495_);
v___x_502_ = lean_usize_dec_eq(v___x_500_, v___x_501_);
if (v___x_502_ == 0)
{
v_x_487_ = v_tail_491_;
goto _start;
}
else
{
lean_object* v___x_504_; 
lean_inc(v_value_490_);
v___x_504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_504_, 0, v_value_490_);
return v___x_504_;
}
}
}
else
{
lean_object* v___x_488_; 
v___x_488_ = lean_box(0);
return v___x_488_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg___boxed(lean_object* v_a_505_, lean_object* v_x_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(v_a_505_, v_x_506_);
lean_dec(v_x_506_);
lean_dec_ref(v_a_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(lean_object* v_m_508_, lean_object* v_a_509_){
_start:
{
lean_object* v_buckets_510_; lean_object* v_fst_511_; lean_object* v_snd_512_; lean_object* v___x_513_; size_t v___x_514_; size_t v___x_515_; size_t v___x_516_; uint64_t v___x_517_; size_t v___x_518_; size_t v___x_519_; uint64_t v___x_520_; uint64_t v___x_521_; uint64_t v___x_522_; uint64_t v___x_523_; uint64_t v_fold_524_; uint64_t v___x_525_; uint64_t v___x_526_; uint64_t v___x_527_; size_t v___x_528_; size_t v___x_529_; size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v_buckets_510_ = lean_ctor_get(v_m_508_, 1);
v_fst_511_ = lean_ctor_get(v_a_509_, 0);
v_snd_512_ = lean_ctor_get(v_a_509_, 1);
v___x_513_ = lean_array_get_size(v_buckets_510_);
v___x_514_ = lean_ptr_addr(v_fst_511_);
v___x_515_ = ((size_t)3ULL);
v___x_516_ = lean_usize_shift_right(v___x_514_, v___x_515_);
v___x_517_ = lean_usize_to_uint64(v___x_516_);
v___x_518_ = lean_ptr_addr(v_snd_512_);
v___x_519_ = lean_usize_shift_right(v___x_518_, v___x_515_);
v___x_520_ = lean_usize_to_uint64(v___x_519_);
v___x_521_ = lean_uint64_mix_hash(v___x_517_, v___x_520_);
v___x_522_ = 32ULL;
v___x_523_ = lean_uint64_shift_right(v___x_521_, v___x_522_);
v_fold_524_ = lean_uint64_xor(v___x_521_, v___x_523_);
v___x_525_ = 16ULL;
v___x_526_ = lean_uint64_shift_right(v_fold_524_, v___x_525_);
v___x_527_ = lean_uint64_xor(v_fold_524_, v___x_526_);
v___x_528_ = lean_uint64_to_usize(v___x_527_);
v___x_529_ = lean_usize_of_nat(v___x_513_);
v___x_530_ = ((size_t)1ULL);
v___x_531_ = lean_usize_sub(v___x_529_, v___x_530_);
v___x_532_ = lean_usize_land(v___x_528_, v___x_531_);
v___x_533_ = lean_array_uget_borrowed(v_buckets_510_, v___x_532_);
v___x_534_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(v_a_509_, v___x_533_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg___boxed(lean_object* v_m_535_, lean_object* v_a_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(v_m_535_, v_a_536_);
lean_dec_ref(v_a_536_);
lean_dec_ref(v_m_535_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(lean_object* v_a_538_, lean_object* v_b_539_, lean_object* v_x_540_){
_start:
{
if (!lean_is_scalar(v_x_540_))
{
lean_object* v_key_541_; lean_object* v_value_542_; lean_object* v_tail_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_563_; 
v_key_541_ = lean_ctor_get(v_x_540_, 0);
v_value_542_ = lean_ctor_get(v_x_540_, 1);
v_tail_543_ = lean_ctor_get(v_x_540_, 2);
v_isSharedCheck_563_ = !lean_is_exclusive(v_x_540_);
if (v_isSharedCheck_563_ == 0)
{
v___x_545_ = v_x_540_;
v_isShared_546_ = v_isSharedCheck_563_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_tail_543_);
lean_inc(v_value_542_);
lean_inc(v_key_541_);
lean_dec(v_x_540_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_563_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v_fst_552_; lean_object* v_snd_553_; lean_object* v_fst_554_; lean_object* v_snd_555_; size_t v___x_556_; size_t v___x_557_; uint8_t v___x_558_; 
v_fst_552_ = lean_ctor_get(v_key_541_, 0);
v_snd_553_ = lean_ctor_get(v_key_541_, 1);
v_fst_554_ = lean_ctor_get(v_a_538_, 0);
v_snd_555_ = lean_ctor_get(v_a_538_, 1);
v___x_556_ = lean_ptr_addr(v_fst_552_);
v___x_557_ = lean_ptr_addr(v_fst_554_);
v___x_558_ = lean_usize_dec_eq(v___x_556_, v___x_557_);
if (v___x_558_ == 0)
{
goto v___jp_547_;
}
else
{
size_t v___x_559_; size_t v___x_560_; uint8_t v___x_561_; 
v___x_559_ = lean_ptr_addr(v_snd_553_);
v___x_560_ = lean_ptr_addr(v_snd_555_);
v___x_561_ = lean_usize_dec_eq(v___x_559_, v___x_560_);
if (v___x_561_ == 0)
{
goto v___jp_547_;
}
else
{
lean_object* v___x_562_; 
lean_del_object(v___x_545_);
lean_dec(v_value_542_);
lean_dec(v_key_541_);
v___x_562_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_562_, 0, v_a_538_);
lean_ctor_set(v___x_562_, 1, v_b_539_);
lean_ctor_set(v___x_562_, 2, v_tail_543_);
return v___x_562_;
}
}
v___jp_547_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(v_a_538_, v_b_539_, v_tail_543_);
if (v_isShared_546_ == 0)
{
lean_ctor_set(v___x_545_, 2, v___x_548_);
v___x_550_ = v___x_545_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_key_541_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_value_542_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v___x_548_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
}
else
{
lean_dec(v_b_539_);
lean_dec_ref(v_a_538_);
return v_x_540_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(lean_object* v_a_564_, lean_object* v_x_565_){
_start:
{
if (!lean_is_scalar(v_x_565_))
{
lean_object* v_key_567_; lean_object* v_tail_568_; lean_object* v_fst_569_; lean_object* v_snd_570_; lean_object* v_fst_571_; lean_object* v_snd_572_; size_t v___x_573_; size_t v___x_574_; uint8_t v___x_575_; 
v_key_567_ = lean_ctor_get(v_x_565_, 0);
v_tail_568_ = lean_ctor_get(v_x_565_, 2);
v_fst_569_ = lean_ctor_get(v_key_567_, 0);
v_snd_570_ = lean_ctor_get(v_key_567_, 1);
v_fst_571_ = lean_ctor_get(v_a_564_, 0);
v_snd_572_ = lean_ctor_get(v_a_564_, 1);
v___x_573_ = lean_ptr_addr(v_fst_569_);
v___x_574_ = lean_ptr_addr(v_fst_571_);
v___x_575_ = lean_usize_dec_eq(v___x_573_, v___x_574_);
if (v___x_575_ == 0)
{
v_x_565_ = v_tail_568_;
goto _start;
}
else
{
size_t v___x_577_; size_t v___x_578_; uint8_t v___x_579_; 
v___x_577_ = lean_ptr_addr(v_snd_570_);
v___x_578_ = lean_ptr_addr(v_snd_572_);
v___x_579_ = lean_usize_dec_eq(v___x_577_, v___x_578_);
if (v___x_579_ == 0)
{
v_x_565_ = v_tail_568_;
goto _start;
}
else
{
return v___x_579_;
}
}
}
else
{
uint8_t v___x_566_; 
v___x_566_ = 0;
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg___boxed(lean_object* v_a_581_, lean_object* v_x_582_){
_start:
{
uint8_t v_res_583_; lean_object* v_r_584_; 
v_res_583_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(v_a_581_, v_x_582_);
lean_dec(v_x_582_);
lean_dec_ref(v_a_581_);
v_r_584_ = lean_box(v_res_583_);
return v_r_584_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8___redArg(lean_object* v_x_585_, lean_object* v_x_586_){
_start:
{
if (!lean_is_scalar(v_x_586_))
{
lean_object* v_key_587_; lean_object* v_value_588_; lean_object* v_tail_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_621_; 
v_key_587_ = lean_ctor_get(v_x_586_, 0);
v_value_588_ = lean_ctor_get(v_x_586_, 1);
v_tail_589_ = lean_ctor_get(v_x_586_, 2);
v_isSharedCheck_621_ = !lean_is_exclusive(v_x_586_);
if (v_isSharedCheck_621_ == 0)
{
v___x_591_ = v_x_586_;
v_isShared_592_ = v_isSharedCheck_621_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_tail_589_);
lean_inc(v_value_588_);
lean_inc(v_key_587_);
lean_dec(v_x_586_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_621_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v_fst_593_; lean_object* v_snd_594_; lean_object* v___x_595_; size_t v___x_596_; size_t v___x_597_; size_t v___x_598_; uint64_t v___x_599_; size_t v___x_600_; size_t v___x_601_; uint64_t v___x_602_; uint64_t v___x_603_; uint64_t v___x_604_; uint64_t v___x_605_; uint64_t v_fold_606_; uint64_t v___x_607_; uint64_t v___x_608_; uint64_t v___x_609_; size_t v___x_610_; size_t v___x_611_; size_t v___x_612_; size_t v___x_613_; size_t v___x_614_; lean_object* v___x_615_; lean_object* v___x_617_; 
v_fst_593_ = lean_ctor_get(v_key_587_, 0);
v_snd_594_ = lean_ctor_get(v_key_587_, 1);
v___x_595_ = lean_array_get_size(v_x_585_);
v___x_596_ = lean_ptr_addr(v_fst_593_);
v___x_597_ = ((size_t)3ULL);
v___x_598_ = lean_usize_shift_right(v___x_596_, v___x_597_);
v___x_599_ = lean_usize_to_uint64(v___x_598_);
v___x_600_ = lean_ptr_addr(v_snd_594_);
v___x_601_ = lean_usize_shift_right(v___x_600_, v___x_597_);
v___x_602_ = lean_usize_to_uint64(v___x_601_);
v___x_603_ = lean_uint64_mix_hash(v___x_599_, v___x_602_);
v___x_604_ = 32ULL;
v___x_605_ = lean_uint64_shift_right(v___x_603_, v___x_604_);
v_fold_606_ = lean_uint64_xor(v___x_603_, v___x_605_);
v___x_607_ = 16ULL;
v___x_608_ = lean_uint64_shift_right(v_fold_606_, v___x_607_);
v___x_609_ = lean_uint64_xor(v_fold_606_, v___x_608_);
v___x_610_ = lean_uint64_to_usize(v___x_609_);
v___x_611_ = lean_usize_of_nat(v___x_595_);
v___x_612_ = ((size_t)1ULL);
v___x_613_ = lean_usize_sub(v___x_611_, v___x_612_);
v___x_614_ = lean_usize_land(v___x_610_, v___x_613_);
v___x_615_ = lean_array_uget_borrowed(v_x_585_, v___x_614_);
lean_inc(v___x_615_);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 2, v___x_615_);
v___x_617_ = v___x_591_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v_key_587_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_value_588_);
lean_ctor_set(v_reuseFailAlloc_620_, 2, v___x_615_);
v___x_617_ = v_reuseFailAlloc_620_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_618_; 
v___x_618_ = lean_array_uset(v_x_585_, v___x_614_, v___x_617_);
v_x_585_ = v___x_618_;
v_x_586_ = v_tail_589_;
goto _start;
}
}
}
else
{
return v_x_585_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7___redArg(lean_object* v_i_622_, lean_object* v_source_623_, lean_object* v_target_624_){
_start:
{
lean_object* v___x_625_; uint8_t v___x_626_; 
v___x_625_ = lean_array_get_size(v_source_623_);
v___x_626_ = lean_nat_dec_lt(v_i_622_, v___x_625_);
if (v___x_626_ == 0)
{
lean_dec_ref(v_source_623_);
lean_dec(v_i_622_);
return v_target_624_;
}
else
{
lean_object* v_xs_627_; lean_object* v_es_628_; lean_object* v___x_629_; lean_object* v_source_630_; lean_object* v_target_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v_xs_627_ = lean_ensure_exclusive_array(v_source_623_);
v_es_628_ = lean_array_fget_borrowed(v_xs_627_, v_i_622_);
v___x_629_ = lean_box(0);
v_source_630_ = lean_array_fset_exclusive_no_dec(v_xs_627_, v_i_622_, v___x_629_);
v_target_631_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8___redArg(v_target_624_, v_es_628_);
v___x_632_ = lean_unsigned_to_nat(1u);
v___x_633_ = lean_nat_add(v_i_622_, v___x_632_);
lean_dec(v_i_622_);
v_i_622_ = v___x_633_;
v_source_623_ = v_source_630_;
v_target_624_ = v_target_631_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6___redArg(lean_object* v_data_635_){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v_nbuckets_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_636_ = lean_array_get_size(v_data_635_);
v___x_637_ = lean_unsigned_to_nat(2u);
v_nbuckets_638_ = lean_nat_mul(v___x_636_, v___x_637_);
v___x_639_ = lean_unsigned_to_nat(0u);
v___x_640_ = lean_box(0);
v___x_641_ = lean_mk_array(v_nbuckets_638_, v___x_640_);
v___x_642_ = lean_array_propagate_mark(v_data_635_, v___x_641_);
v___x_643_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7___redArg(v___x_639_, v_data_635_, v___x_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3___redArg(lean_object* v_m_644_, lean_object* v_a_645_, lean_object* v_b_646_){
_start:
{
lean_object* v_size_647_; lean_object* v_buckets_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_700_; 
v_size_647_ = lean_ctor_get(v_m_644_, 0);
v_buckets_648_ = lean_ctor_get(v_m_644_, 1);
v_isSharedCheck_700_ = !lean_is_exclusive(v_m_644_);
if (v_isSharedCheck_700_ == 0)
{
v___x_650_ = v_m_644_;
v_isShared_651_ = v_isSharedCheck_700_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_buckets_648_);
lean_inc(v_size_647_);
lean_dec(v_m_644_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_700_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v_fst_652_; lean_object* v_snd_653_; lean_object* v___x_654_; size_t v___x_655_; size_t v___x_656_; size_t v___x_657_; uint64_t v___x_658_; size_t v___x_659_; size_t v___x_660_; uint64_t v___x_661_; uint64_t v___x_662_; uint64_t v___x_663_; uint64_t v___x_664_; uint64_t v_fold_665_; uint64_t v___x_666_; uint64_t v___x_667_; uint64_t v___x_668_; size_t v___x_669_; size_t v___x_670_; size_t v___x_671_; size_t v___x_672_; size_t v___x_673_; lean_object* v_bkt_674_; uint8_t v___x_675_; 
v_fst_652_ = lean_ctor_get(v_a_645_, 0);
v_snd_653_ = lean_ctor_get(v_a_645_, 1);
v___x_654_ = lean_array_get_size(v_buckets_648_);
v___x_655_ = lean_ptr_addr(v_fst_652_);
v___x_656_ = ((size_t)3ULL);
v___x_657_ = lean_usize_shift_right(v___x_655_, v___x_656_);
v___x_658_ = lean_usize_to_uint64(v___x_657_);
v___x_659_ = lean_ptr_addr(v_snd_653_);
v___x_660_ = lean_usize_shift_right(v___x_659_, v___x_656_);
v___x_661_ = lean_usize_to_uint64(v___x_660_);
v___x_662_ = lean_uint64_mix_hash(v___x_658_, v___x_661_);
v___x_663_ = 32ULL;
v___x_664_ = lean_uint64_shift_right(v___x_662_, v___x_663_);
v_fold_665_ = lean_uint64_xor(v___x_662_, v___x_664_);
v___x_666_ = 16ULL;
v___x_667_ = lean_uint64_shift_right(v_fold_665_, v___x_666_);
v___x_668_ = lean_uint64_xor(v_fold_665_, v___x_667_);
v___x_669_ = lean_uint64_to_usize(v___x_668_);
v___x_670_ = lean_usize_of_nat(v___x_654_);
v___x_671_ = ((size_t)1ULL);
v___x_672_ = lean_usize_sub(v___x_670_, v___x_671_);
v___x_673_ = lean_usize_land(v___x_669_, v___x_672_);
v_bkt_674_ = lean_array_uget_borrowed(v_buckets_648_, v___x_673_);
v___x_675_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(v_a_645_, v_bkt_674_);
if (v___x_675_ == 0)
{
lean_object* v___x_676_; lean_object* v_size_x27_677_; lean_object* v___x_678_; lean_object* v_buckets_x27_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; uint8_t v___x_685_; 
v___x_676_ = lean_unsigned_to_nat(1u);
v_size_x27_677_ = lean_nat_add(v_size_647_, v___x_676_);
lean_dec(v_size_647_);
lean_inc(v_bkt_674_);
v___x_678_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_678_, 0, v_a_645_);
lean_ctor_set(v___x_678_, 1, v_b_646_);
lean_ctor_set(v___x_678_, 2, v_bkt_674_);
v_buckets_x27_679_ = lean_array_uset(v_buckets_648_, v___x_673_, v___x_678_);
v___x_680_ = lean_unsigned_to_nat(4u);
v___x_681_ = lean_nat_mul(v_size_x27_677_, v___x_680_);
v___x_682_ = lean_unsigned_to_nat(3u);
v___x_683_ = lean_nat_div(v___x_681_, v___x_682_);
lean_dec(v___x_681_);
v___x_684_ = lean_array_get_size(v_buckets_x27_679_);
v___x_685_ = lean_nat_dec_le(v___x_683_, v___x_684_);
lean_dec(v___x_683_);
if (v___x_685_ == 0)
{
lean_object* v_val_686_; lean_object* v___x_688_; 
v_val_686_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6___redArg(v_buckets_x27_679_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v_val_686_);
lean_ctor_set(v___x_650_, 0, v_size_x27_677_);
v___x_688_ = v___x_650_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_size_x27_677_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v_val_686_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
else
{
lean_object* v___x_691_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v_buckets_x27_679_);
lean_ctor_set(v___x_650_, 0, v_size_x27_677_);
v___x_691_ = v___x_650_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_size_x27_677_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_buckets_x27_679_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
else
{
lean_object* v___x_693_; lean_object* v_buckets_x27_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_698_; 
lean_inc(v_bkt_674_);
v___x_693_ = lean_box(0);
v_buckets_x27_694_ = lean_array_uset(v_buckets_648_, v___x_673_, v___x_693_);
v___x_695_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(v_a_645_, v_b_646_, v_bkt_674_);
v___x_696_ = lean_array_uset(v_buckets_x27_694_, v___x_673_, v___x_695_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v___x_696_);
v___x_698_ = v___x_650_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_size_647_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v___x_696_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(lean_object* v_userName_701_, lean_object* v_type_702_, lean_object* v_value_703_, uint8_t v_nondep_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
lean_object* v___x_713_; lean_object* v_key_714_; lean_object* v___x_715_; lean_object* v_valueMap_716_; lean_object* v___x_717_; 
v___x_713_ = l_Lean_Meta_Sym_LiftLet_instInhabitedDecl_default;
lean_inc_ref(v_value_703_);
lean_inc_ref(v_type_702_);
v_key_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_714_, 0, v_type_702_);
lean_ctor_set(v_key_714_, 1, v_value_703_);
v___x_715_ = lean_st_ref_get(v_a_705_);
v_valueMap_716_ = lean_ctor_get(v___x_715_, 4);
lean_inc_ref(v_valueMap_716_);
lean_dec(v___x_715_);
v___x_717_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(v_valueMap_716_, v_key_714_);
lean_dec_ref(v_valueMap_716_);
if (lean_obj_tag(v___x_717_) == 1)
{
lean_object* v_val_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_764_; 
lean_dec_ref_known(v_key_714_, 2);
lean_dec_ref(v_value_703_);
lean_dec_ref(v_type_702_);
lean_dec(v_userName_701_);
v_val_718_ = lean_ctor_get(v___x_717_, 0);
v_isSharedCheck_764_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_764_ == 0)
{
v___x_720_ = v___x_717_;
v_isShared_721_ = v_isSharedCheck_764_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_val_718_);
lean_dec(v___x_717_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_764_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___y_723_; 
if (v_nondep_704_ == 0)
{
lean_object* v___x_731_; lean_object* v_cache_732_; lean_object* v_cacheClosed_733_; lean_object* v_hasLetCache_734_; lean_object* v_decls_735_; lean_object* v_valueMap_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_763_; 
v___x_731_ = lean_st_ref_take(v_a_705_);
v_cache_732_ = lean_ctor_get(v___x_731_, 0);
v_cacheClosed_733_ = lean_ctor_get(v___x_731_, 1);
v_hasLetCache_734_ = lean_ctor_get(v___x_731_, 2);
v_decls_735_ = lean_ctor_get(v___x_731_, 3);
v_valueMap_736_ = lean_ctor_get(v___x_731_, 4);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_763_ == 0)
{
v___x_738_ = v___x_731_;
v_isShared_739_ = v_isSharedCheck_763_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_valueMap_736_);
lean_inc(v_decls_735_);
lean_inc(v_hasLetCache_734_);
lean_inc(v_cacheClosed_733_);
lean_inc(v_cache_732_);
lean_dec(v___x_731_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_763_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___y_741_; lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_746_ = lean_array_get_size(v_decls_735_);
v___x_747_ = lean_nat_dec_lt(v_val_718_, v___x_746_);
if (v___x_747_ == 0)
{
v___y_741_ = v_decls_735_;
goto v___jp_740_;
}
else
{
lean_object* v_v_748_; lean_object* v_fvar_749_; lean_object* v_userName_750_; lean_object* v_type_751_; lean_object* v_value_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_762_; 
v_v_748_ = lean_array_fget(v_decls_735_, v_val_718_);
v_fvar_749_ = lean_ctor_get(v_v_748_, 0);
v_userName_750_ = lean_ctor_get(v_v_748_, 1);
v_type_751_ = lean_ctor_get(v_v_748_, 2);
v_value_752_ = lean_ctor_get(v_v_748_, 3);
v_isSharedCheck_762_ = !lean_is_exclusive(v_v_748_);
if (v_isSharedCheck_762_ == 0)
{
v___x_754_ = v_v_748_;
v_isShared_755_ = v_isSharedCheck_762_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_value_752_);
lean_inc(v_type_751_);
lean_inc(v_userName_750_);
lean_inc(v_fvar_749_);
lean_dec(v_v_748_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_762_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_756_; lean_object* v_xs_x27_757_; lean_object* v___x_759_; 
v___x_756_ = lean_box(0);
v_xs_x27_757_ = lean_array_fset(v_decls_735_, v_val_718_, v___x_756_);
if (v_isShared_755_ == 0)
{
v___x_759_ = v___x_754_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_fvar_749_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_userName_750_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_type_751_);
lean_ctor_set(v_reuseFailAlloc_761_, 3, v_value_752_);
v___x_759_ = v_reuseFailAlloc_761_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; 
lean_ctor_set_uint8(v___x_759_, sizeof(void*)*4, v_nondep_704_);
v___x_760_ = lean_array_fset(v_xs_x27_757_, v_val_718_, v___x_759_);
v___y_741_ = v___x_760_;
goto v___jp_740_;
}
}
}
v___jp_740_:
{
lean_object* v___x_743_; 
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 3, v___y_741_);
v___x_743_ = v___x_738_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_cache_732_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_cacheClosed_733_);
lean_ctor_set(v_reuseFailAlloc_745_, 2, v_hasLetCache_734_);
lean_ctor_set(v_reuseFailAlloc_745_, 3, v___y_741_);
lean_ctor_set(v_reuseFailAlloc_745_, 4, v_valueMap_736_);
v___x_743_ = v_reuseFailAlloc_745_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
lean_object* v___x_744_; 
v___x_744_ = lean_st_ref_put(v_a_705_, v___x_743_);
v___y_723_ = v_a_705_;
goto v___jp_722_;
}
}
}
}
else
{
v___y_723_ = v_a_705_;
goto v___jp_722_;
}
v___jp_722_:
{
lean_object* v___x_724_; lean_object* v_decls_725_; lean_object* v___x_726_; lean_object* v_fvar_727_; lean_object* v___x_729_; 
v___x_724_ = lean_st_ref_get(v___y_723_);
v_decls_725_ = lean_ctor_get(v___x_724_, 3);
lean_inc_ref(v_decls_725_);
lean_dec(v___x_724_);
v___x_726_ = lean_array_get(v___x_713_, v_decls_725_, v_val_718_);
lean_dec(v_val_718_);
lean_dec_ref(v_decls_725_);
v_fvar_727_ = lean_ctor_get(v___x_726_, 0);
lean_inc_ref(v_fvar_727_);
lean_dec(v___x_726_);
if (v_isShared_721_ == 0)
{
lean_ctor_set_tag(v___x_720_, 0);
lean_ctor_set(v___x_720_, 0, v_fvar_727_);
v___x_729_ = v___x_720_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_fvar_727_);
v___x_729_ = v_reuseFailAlloc_730_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
return v___x_729_;
}
}
}
}
else
{
lean_object* v___x_765_; 
lean_dec(v___x_717_);
v___x_765_ = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1(v_a_705_, v_a_706_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
if (lean_ptr_tag(v___x_765_) == 0)
{
lean_object* v_a_766_; lean_object* v___x_767_; 
v_a_766_ = lean_ctor_get(v___x_765_, 0);
lean_inc(v_a_766_);
lean_dec_ref_known(v___x_765_, 1);
v___x_767_ = l_Lean_Meta_Sym_Internal_mkFVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__2___redArg(v_a_766_, v_a_707_);
if (lean_ptr_tag(v___x_767_) == 0)
{
lean_object* v_a_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_795_; 
v_a_768_ = lean_ctor_get(v___x_767_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_767_);
if (v_isSharedCheck_795_ == 0)
{
v___x_770_ = v___x_767_;
v_isShared_771_ = v_isSharedCheck_795_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_a_768_);
lean_dec(v___x_767_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_795_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_772_; lean_object* v_decls_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v_cache_776_; lean_object* v_cacheClosed_777_; lean_object* v_hasLetCache_778_; lean_object* v_decls_779_; lean_object* v_valueMap_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_794_; 
v___x_772_ = lean_st_ref_get(v_a_705_);
v_decls_773_ = lean_ctor_get(v___x_772_, 3);
lean_inc_ref(v_decls_773_);
lean_dec(v___x_772_);
v___x_774_ = lean_array_get_size(v_decls_773_);
lean_dec_ref(v_decls_773_);
v___x_775_ = lean_st_ref_take(v_a_705_);
v_cache_776_ = lean_ctor_get(v___x_775_, 0);
v_cacheClosed_777_ = lean_ctor_get(v___x_775_, 1);
v_hasLetCache_778_ = lean_ctor_get(v___x_775_, 2);
v_decls_779_ = lean_ctor_get(v___x_775_, 3);
v_valueMap_780_ = lean_ctor_get(v___x_775_, 4);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_794_ == 0)
{
v___x_782_ = v___x_775_;
v_isShared_783_ = v_isSharedCheck_794_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_valueMap_780_);
lean_inc(v_decls_779_);
lean_inc(v_hasLetCache_778_);
lean_inc(v_cacheClosed_777_);
lean_inc(v_cache_776_);
lean_dec(v___x_775_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_794_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_788_; 
lean_inc(v_a_768_);
v___x_784_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_784_, 0, v_a_768_);
lean_ctor_set(v___x_784_, 1, v_userName_701_);
lean_ctor_set(v___x_784_, 2, v_type_702_);
lean_ctor_set(v___x_784_, 3, v_value_703_);
lean_ctor_set_uint8(v___x_784_, sizeof(void*)*4, v_nondep_704_);
v___x_785_ = lean_array_push(v_decls_779_, v___x_784_);
v___x_786_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3___redArg(v_valueMap_780_, v_key_714_, v___x_774_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 4, v___x_786_);
lean_ctor_set(v___x_782_, 3, v___x_785_);
v___x_788_ = v___x_782_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_cache_776_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_cacheClosed_777_);
lean_ctor_set(v_reuseFailAlloc_793_, 2, v_hasLetCache_778_);
lean_ctor_set(v_reuseFailAlloc_793_, 3, v___x_785_);
lean_ctor_set(v_reuseFailAlloc_793_, 4, v___x_786_);
v___x_788_ = v_reuseFailAlloc_793_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
lean_object* v___x_789_; lean_object* v___x_791_; 
v___x_789_ = lean_st_ref_put(v_a_705_, v___x_788_);
if (v_isShared_771_ == 0)
{
v___x_791_ = v___x_770_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v_a_768_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
return v___x_791_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_key_714_, 2);
lean_dec_ref(v_value_703_);
lean_dec_ref(v_type_702_);
lean_dec(v_userName_701_);
return v___x_767_;
}
}
else
{
lean_object* v_a_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_803_; 
lean_dec_ref_known(v_key_714_, 2);
lean_dec_ref(v_value_703_);
lean_dec_ref(v_type_702_);
lean_dec(v_userName_701_);
v_a_796_ = lean_ctor_get(v___x_765_, 0);
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_765_);
if (v_isSharedCheck_803_ == 0)
{
v___x_798_ = v___x_765_;
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_a_796_);
lean_dec(v___x_765_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_801_; 
if (v_isShared_799_ == 0)
{
v___x_801_ = v___x_798_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v_a_796_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl___boxed(lean_object* v_userName_804_, lean_object* v_type_805_, lean_object* v_value_806_, lean_object* v_nondep_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_){
_start:
{
uint8_t v_nondep_boxed_816_; lean_object* v_res_817_; 
v_nondep_boxed_816_ = lean_unbox(v_nondep_807_);
v_res_817_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(v_userName_804_, v_type_805_, v_value_806_, v_nondep_boxed_816_, v_a_808_, v_a_809_, v_a_810_, v_a_811_, v_a_812_, v_a_813_, v_a_814_);
lean_dec(v_a_814_);
lean_dec_ref(v_a_813_);
lean_dec(v_a_812_);
lean_dec_ref(v_a_811_);
lean_dec(v_a_810_);
lean_dec_ref(v_a_809_);
lean_dec(v_a_808_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0(lean_object* v_00_u03b2_818_, lean_object* v_m_819_, lean_object* v_a_820_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___redArg(v_m_819_, v_a_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0___boxed(lean_object* v_00_u03b2_822_, lean_object* v_m_823_, lean_object* v_a_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0(v_00_u03b2_822_, v_m_823_, v_a_824_);
lean_dec_ref(v_a_824_);
lean_dec_ref(v_m_823_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2(lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___redArg(v___y_832_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2___boxed(lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__1_spec__2(v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_);
lean_dec(v___y_841_);
lean_dec_ref(v___y_840_);
lean_dec(v___y_839_);
lean_dec_ref(v___y_838_);
lean_dec(v___y_837_);
lean_dec_ref(v___y_836_);
lean_dec(v___y_835_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3(lean_object* v_00_u03b2_844_, lean_object* v_m_845_, lean_object* v_a_846_, lean_object* v_b_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3___redArg(v_m_845_, v_a_846_, v_b_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0(lean_object* v_00_u03b2_849_, lean_object* v_a_850_, lean_object* v_x_851_){
_start:
{
lean_object* v___x_852_; 
v___x_852_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___redArg(v_a_850_, v_x_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_853_, lean_object* v_a_854_, lean_object* v_x_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__0_spec__0(v_00_u03b2_853_, v_a_854_, v_x_855_);
lean_dec(v_x_855_);
lean_dec_ref(v_a_854_);
return v_res_856_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5(lean_object* v_00_u03b2_857_, lean_object* v_a_858_, lean_object* v_x_859_){
_start:
{
uint8_t v___x_860_; 
v___x_860_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___redArg(v_a_858_, v_x_859_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5___boxed(lean_object* v_00_u03b2_861_, lean_object* v_a_862_, lean_object* v_x_863_){
_start:
{
uint8_t v_res_864_; lean_object* v_r_865_; 
v_res_864_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__5(v_00_u03b2_861_, v_a_862_, v_x_863_);
lean_dec(v_x_863_);
lean_dec_ref(v_a_862_);
v_r_865_ = lean_box(v_res_864_);
return v_r_865_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6(lean_object* v_00_u03b2_866_, lean_object* v_data_867_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6___redArg(v_data_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7(lean_object* v_00_u03b2_869_, lean_object* v_a_870_, lean_object* v_b_871_, lean_object* v_x_872_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__7___redArg(v_a_870_, v_b_871_, v_x_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7(lean_object* v_00_u03b2_874_, lean_object* v_i_875_, lean_object* v_source_876_, lean_object* v_target_877_){
_start:
{
lean_object* v___x_878_; 
v___x_878_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7___redArg(v_i_875_, v_source_876_, v_target_877_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8(lean_object* v_00_u03b2_879_, lean_object* v_x_880_, lean_object* v_x_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl_spec__3_spec__6_spec__7_spec__8___redArg(v_x_880_, v_x_881_);
return v___x_882_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0(void){
_start:
{
lean_object* v___x_883_; 
v___x_883_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(lean_object* v_msg_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_){
_start:
{
lean_object* v___x_892_; lean_object* v___x_1048__overap_893_; lean_object* v___x_894_; 
v___x_892_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___closed__0);
v___x_1048__overap_893_ = lean_panic_fn_borrowed(v___x_892_, v_msg_884_);
lean_inc(v___y_890_);
lean_inc_ref(v___y_889_);
lean_inc(v___y_888_);
lean_inc_ref(v___y_887_);
lean_inc(v___y_886_);
lean_inc_ref(v___y_885_);
v___x_894_ = lean_apply_7(v___x_1048__overap_893_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, lean_box(0));
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1___boxed(lean_object* v_msg_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
lean_object* v_res_903_; 
v_res_903_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v_msg_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(lean_object* v_x_904_, uint8_t v_bi_905_, lean_object* v_t_906_, lean_object* v_b_907_, lean_object* v___y_908_, uint8_t v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v___y_913_; lean_object* v___y_914_; 
if (v___y_909_ == 0)
{
v___y_913_ = v___y_908_;
v___y_914_ = v___y_911_;
goto v___jp_912_;
}
else
{
lean_object* v___x_936_; 
v___x_936_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_906_, v___y_909_, v___y_910_, v___y_911_);
if (lean_ptr_tag(v___x_936_) == 0)
{
lean_object* v_a_937_; lean_object* v___x_938_; 
v_a_937_ = lean_ctor_get(v___x_936_, 1);
lean_inc(v_a_937_);
lean_dec_ref_known(v___x_936_, 2);
v___x_938_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_907_, v___y_909_, v___y_910_, v_a_937_);
if (lean_ptr_tag(v___x_938_) == 0)
{
lean_object* v_a_939_; 
v_a_939_ = lean_ctor_get(v___x_938_, 1);
lean_inc(v_a_939_);
lean_dec_ref_known(v___x_938_, 2);
v___y_913_ = v___y_908_;
v___y_914_ = v_a_939_;
goto v___jp_912_;
}
else
{
lean_object* v_a_940_; lean_object* v_a_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_948_; 
lean_dec_ref(v___y_908_);
lean_dec_ref(v_b_907_);
lean_dec_ref(v_t_906_);
lean_dec(v_x_904_);
v_a_940_ = lean_ctor_get(v___x_938_, 0);
v_a_941_ = lean_ctor_get(v___x_938_, 1);
v_isSharedCheck_948_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_948_ == 0)
{
v___x_943_ = v___x_938_;
v_isShared_944_ = v_isSharedCheck_948_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_a_941_);
lean_inc(v_a_940_);
lean_dec(v___x_938_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_948_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_946_; 
if (v_isShared_944_ == 0)
{
v___x_946_ = v___x_943_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_a_940_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_a_941_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
}
}
else
{
lean_object* v_a_949_; lean_object* v_a_950_; lean_object* v___x_952_; uint8_t v_isShared_953_; uint8_t v_isSharedCheck_957_; 
lean_dec_ref(v___y_908_);
lean_dec_ref(v_b_907_);
lean_dec_ref(v_t_906_);
lean_dec(v_x_904_);
v_a_949_ = lean_ctor_get(v___x_936_, 0);
v_a_950_ = lean_ctor_get(v___x_936_, 1);
v_isSharedCheck_957_ = !lean_is_exclusive(v___x_936_);
if (v_isSharedCheck_957_ == 0)
{
v___x_952_ = v___x_936_;
v_isShared_953_ = v_isSharedCheck_957_;
goto v_resetjp_951_;
}
else
{
lean_inc(v_a_950_);
lean_inc(v_a_949_);
lean_dec(v___x_936_);
v___x_952_ = lean_box(0);
v_isShared_953_ = v_isSharedCheck_957_;
goto v_resetjp_951_;
}
v_resetjp_951_:
{
lean_object* v___x_955_; 
if (v_isShared_953_ == 0)
{
v___x_955_ = v___x_952_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v_a_949_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v_a_950_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
}
v___jp_912_:
{
lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_915_ = l_Lean_Expr_lam___override(v_x_904_, v_t_906_, v_b_907_, v_bi_905_);
v___x_916_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_915_, v___y_914_);
if (lean_ptr_tag(v___x_916_) == 0)
{
lean_object* v_a_917_; lean_object* v_a_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_926_; 
v_a_917_ = lean_ctor_get(v___x_916_, 0);
v_a_918_ = lean_ctor_get(v___x_916_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v___x_916_);
if (v_isSharedCheck_926_ == 0)
{
v___x_920_ = v___x_916_;
v_isShared_921_ = v_isSharedCheck_926_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_a_918_);
lean_inc(v_a_917_);
lean_dec(v___x_916_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_926_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; lean_object* v___x_924_; 
v___x_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_922_, 0, v_a_917_);
lean_ctor_set(v___x_922_, 1, v___y_913_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 0, v___x_922_);
v___x_924_ = v___x_920_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v___x_922_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_a_918_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
}
else
{
lean_object* v_a_927_; lean_object* v_a_928_; lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_935_; 
lean_dec_ref(v___y_913_);
v_a_927_ = lean_ctor_get(v___x_916_, 0);
v_a_928_ = lean_ctor_get(v___x_916_, 1);
v_isSharedCheck_935_ = !lean_is_exclusive(v___x_916_);
if (v_isSharedCheck_935_ == 0)
{
v___x_930_ = v___x_916_;
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
else
{
lean_inc(v_a_928_);
lean_inc(v_a_927_);
lean_dec(v___x_916_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_933_; 
if (v_isShared_931_ == 0)
{
v___x_933_ = v___x_930_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_a_927_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_a_928_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2___boxed(lean_object* v_x_958_, lean_object* v_bi_959_, lean_object* v_t_960_, lean_object* v_b_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
uint8_t v_bi_boxed_966_; uint8_t v___y_13461__boxed_967_; lean_object* v_res_968_; 
v_bi_boxed_966_ = lean_unbox(v_bi_959_);
v___y_13461__boxed_967_ = lean_unbox(v___y_963_);
v_res_968_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_x_958_, v_bi_boxed_966_, v_t_960_, v_b_961_, v___y_962_, v___y_13461__boxed_967_, v___y_964_, v___y_965_);
lean_dec_ref(v___y_964_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(lean_object* v_structName_969_, lean_object* v_idx_970_, lean_object* v_struct_971_, lean_object* v___y_972_, uint8_t v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
lean_object* v___y_977_; lean_object* v___y_978_; 
if (v___y_973_ == 0)
{
v___y_977_ = v___y_972_;
v___y_978_ = v___y_975_;
goto v___jp_976_;
}
else
{
lean_object* v___x_1000_; 
v___x_1000_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_struct_971_, v___y_973_, v___y_974_, v___y_975_);
if (lean_ptr_tag(v___x_1000_) == 0)
{
lean_object* v_a_1001_; 
v_a_1001_ = lean_ctor_get(v___x_1000_, 1);
lean_inc(v_a_1001_);
lean_dec_ref_known(v___x_1000_, 2);
v___y_977_ = v___y_972_;
v___y_978_ = v_a_1001_;
goto v___jp_976_;
}
else
{
lean_object* v_a_1002_; lean_object* v_a_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1010_; 
lean_dec_ref(v___y_972_);
lean_dec_ref(v_struct_971_);
lean_dec(v_idx_970_);
lean_dec(v_structName_969_);
v_a_1002_ = lean_ctor_get(v___x_1000_, 0);
v_a_1003_ = lean_ctor_get(v___x_1000_, 1);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_1005_ = v___x_1000_;
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_a_1003_);
lean_inc(v_a_1002_);
lean_dec(v___x_1000_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1010_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___x_1008_; 
if (v_isShared_1006_ == 0)
{
v___x_1008_ = v___x_1005_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_a_1002_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_a_1003_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
}
}
v___jp_976_:
{
lean_object* v___x_979_; lean_object* v___x_980_; 
v___x_979_ = l_Lean_Expr_proj___override(v_structName_969_, v_idx_970_, v_struct_971_);
v___x_980_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_979_, v___y_978_);
if (lean_ptr_tag(v___x_980_) == 0)
{
lean_object* v_a_981_; lean_object* v_a_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_990_; 
v_a_981_ = lean_ctor_get(v___x_980_, 0);
v_a_982_ = lean_ctor_get(v___x_980_, 1);
v_isSharedCheck_990_ = !lean_is_exclusive(v___x_980_);
if (v_isSharedCheck_990_ == 0)
{
v___x_984_ = v___x_980_;
v_isShared_985_ = v_isSharedCheck_990_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_a_982_);
lean_inc(v_a_981_);
lean_dec(v___x_980_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_990_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_986_; lean_object* v___x_988_; 
v___x_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_986_, 0, v_a_981_);
lean_ctor_set(v___x_986_, 1, v___y_977_);
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 0, v___x_986_);
v___x_988_ = v___x_984_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v___x_986_);
lean_ctor_set(v_reuseFailAlloc_989_, 1, v_a_982_);
v___x_988_ = v_reuseFailAlloc_989_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
return v___x_988_;
}
}
}
else
{
lean_object* v_a_991_; lean_object* v_a_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_999_; 
lean_dec_ref(v___y_977_);
v_a_991_ = lean_ctor_get(v___x_980_, 0);
v_a_992_ = lean_ctor_get(v___x_980_, 1);
v_isSharedCheck_999_ = !lean_is_exclusive(v___x_980_);
if (v_isSharedCheck_999_ == 0)
{
v___x_994_ = v___x_980_;
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_a_992_);
lean_inc(v_a_991_);
lean_dec(v___x_980_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_997_; 
if (v_isShared_995_ == 0)
{
v___x_997_ = v___x_994_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_a_991_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v_a_992_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6___boxed(lean_object* v_structName_1011_, lean_object* v_idx_1012_, lean_object* v_struct_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
uint8_t v___y_13567__boxed_1018_; lean_object* v_res_1019_; 
v___y_13567__boxed_1018_ = lean_unbox(v___y_1015_);
v_res_1019_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(v_structName_1011_, v_idx_1012_, v_struct_1013_, v___y_1014_, v___y_13567__boxed_1018_, v___y_1016_, v___y_1017_);
lean_dec_ref(v___y_1016_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(lean_object* v_f_1020_, lean_object* v_a_1021_, lean_object* v___y_1022_, uint8_t v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v___y_1027_; lean_object* v___y_1028_; 
if (v___y_1023_ == 0)
{
v___y_1027_ = v___y_1022_;
v___y_1028_ = v___y_1025_;
goto v___jp_1026_;
}
else
{
lean_object* v___x_1050_; 
v___x_1050_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_1020_, v___y_1023_, v___y_1024_, v___y_1025_);
if (lean_ptr_tag(v___x_1050_) == 0)
{
lean_object* v_a_1051_; lean_object* v___x_1052_; 
v_a_1051_ = lean_ctor_get(v___x_1050_, 1);
lean_inc(v_a_1051_);
lean_dec_ref_known(v___x_1050_, 2);
v___x_1052_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_1021_, v___y_1023_, v___y_1024_, v_a_1051_);
if (lean_ptr_tag(v___x_1052_) == 0)
{
lean_object* v_a_1053_; 
v_a_1053_ = lean_ctor_get(v___x_1052_, 1);
lean_inc(v_a_1053_);
lean_dec_ref_known(v___x_1052_, 2);
v___y_1027_ = v___y_1022_;
v___y_1028_ = v_a_1053_;
goto v___jp_1026_;
}
else
{
lean_object* v_a_1054_; lean_object* v_a_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1062_; 
lean_dec_ref(v___y_1022_);
lean_dec_ref(v_a_1021_);
lean_dec_ref(v_f_1020_);
v_a_1054_ = lean_ctor_get(v___x_1052_, 0);
v_a_1055_ = lean_ctor_get(v___x_1052_, 1);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1052_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1057_ = v___x_1052_;
v_isShared_1058_ = v_isSharedCheck_1062_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_a_1055_);
lean_inc(v_a_1054_);
lean_dec(v___x_1052_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1062_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1060_; 
if (v_isShared_1058_ == 0)
{
v___x_1060_ = v___x_1057_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_a_1054_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_a_1055_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
}
}
else
{
lean_object* v_a_1063_; lean_object* v_a_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1071_; 
lean_dec_ref(v___y_1022_);
lean_dec_ref(v_a_1021_);
lean_dec_ref(v_f_1020_);
v_a_1063_ = lean_ctor_get(v___x_1050_, 0);
v_a_1064_ = lean_ctor_get(v___x_1050_, 1);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1050_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1066_ = v___x_1050_;
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_a_1064_);
lean_inc(v_a_1063_);
lean_dec(v___x_1050_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1071_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1069_; 
if (v_isShared_1067_ == 0)
{
v___x_1069_ = v___x_1066_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_a_1063_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v_a_1064_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
return v___x_1069_;
}
}
}
}
v___jp_1026_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1029_ = l_Lean_Expr_app___override(v_f_1020_, v_a_1021_);
v___x_1030_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1029_, v___y_1028_);
if (lean_ptr_tag(v___x_1030_) == 0)
{
lean_object* v_a_1031_; lean_object* v_a_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1040_; 
v_a_1031_ = lean_ctor_get(v___x_1030_, 0);
v_a_1032_ = lean_ctor_get(v___x_1030_, 1);
v_isSharedCheck_1040_ = !lean_is_exclusive(v___x_1030_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1034_ = v___x_1030_;
v_isShared_1035_ = v_isSharedCheck_1040_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_a_1032_);
lean_inc(v_a_1031_);
lean_dec(v___x_1030_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1040_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v___x_1036_; lean_object* v___x_1038_; 
v___x_1036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1036_, 0, v_a_1031_);
lean_ctor_set(v___x_1036_, 1, v___y_1027_);
if (v_isShared_1035_ == 0)
{
lean_ctor_set(v___x_1034_, 0, v___x_1036_);
v___x_1038_ = v___x_1034_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1036_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v_a_1032_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
else
{
lean_object* v_a_1041_; lean_object* v_a_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1049_; 
lean_dec_ref(v___y_1027_);
v_a_1041_ = lean_ctor_get(v___x_1030_, 0);
v_a_1042_ = lean_ctor_get(v___x_1030_, 1);
v_isSharedCheck_1049_ = !lean_is_exclusive(v___x_1030_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1044_ = v___x_1030_;
v_isShared_1045_ = v_isSharedCheck_1049_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_a_1042_);
lean_inc(v_a_1041_);
lean_dec(v___x_1030_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1049_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1047_; 
if (v_isShared_1045_ == 0)
{
v___x_1047_ = v___x_1044_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v_a_1041_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_a_1042_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1___boxed(lean_object* v_f_1072_, lean_object* v_a_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
uint8_t v___y_13650__boxed_1078_; lean_object* v_res_1079_; 
v___y_13650__boxed_1078_ = lean_unbox(v___y_1075_);
v_res_1079_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_f_1072_, v_a_1073_, v___y_1074_, v___y_13650__boxed_1078_, v___y_1076_, v___y_1077_);
lean_dec_ref(v___y_1076_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(lean_object* v_x_1080_, lean_object* v_t_1081_, lean_object* v_v_1082_, lean_object* v_b_1083_, uint8_t v_nondep_1084_, lean_object* v___y_1085_, uint8_t v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_){
_start:
{
lean_object* v___y_1090_; lean_object* v___y_1091_; 
if (v___y_1086_ == 0)
{
v___y_1090_ = v___y_1085_;
v___y_1091_ = v___y_1088_;
goto v___jp_1089_;
}
else
{
lean_object* v___x_1113_; 
v___x_1113_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_1081_, v___y_1086_, v___y_1087_, v___y_1088_);
if (lean_ptr_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 1);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___x_1113_, 2);
v___x_1115_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_v_1082_, v___y_1086_, v___y_1087_, v_a_1114_);
if (lean_ptr_tag(v___x_1115_) == 0)
{
lean_object* v_a_1116_; lean_object* v___x_1117_; 
v_a_1116_ = lean_ctor_get(v___x_1115_, 1);
lean_inc(v_a_1116_);
lean_dec_ref_known(v___x_1115_, 2);
v___x_1117_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_1083_, v___y_1086_, v___y_1087_, v_a_1116_);
if (lean_ptr_tag(v___x_1117_) == 0)
{
lean_object* v_a_1118_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 1);
lean_inc(v_a_1118_);
lean_dec_ref_known(v___x_1117_, 2);
v___y_1090_ = v___y_1085_;
v___y_1091_ = v_a_1118_;
goto v___jp_1089_;
}
else
{
lean_object* v_a_1119_; lean_object* v_a_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1127_; 
lean_dec_ref(v___y_1085_);
lean_dec_ref(v_b_1083_);
lean_dec_ref(v_v_1082_);
lean_dec_ref(v_t_1081_);
lean_dec(v_x_1080_);
v_a_1119_ = lean_ctor_get(v___x_1117_, 0);
v_a_1120_ = lean_ctor_get(v___x_1117_, 1);
v_isSharedCheck_1127_ = !lean_is_exclusive(v___x_1117_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1122_ = v___x_1117_;
v_isShared_1123_ = v_isSharedCheck_1127_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_a_1120_);
lean_inc(v_a_1119_);
lean_dec(v___x_1117_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1127_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v___x_1125_; 
if (v_isShared_1123_ == 0)
{
v___x_1125_ = v___x_1122_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_a_1119_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v_a_1120_);
v___x_1125_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
return v___x_1125_;
}
}
}
}
else
{
lean_object* v_a_1128_; lean_object* v_a_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1136_; 
lean_dec_ref(v___y_1085_);
lean_dec_ref(v_b_1083_);
lean_dec_ref(v_v_1082_);
lean_dec_ref(v_t_1081_);
lean_dec(v_x_1080_);
v_a_1128_ = lean_ctor_get(v___x_1115_, 0);
v_a_1129_ = lean_ctor_get(v___x_1115_, 1);
v_isSharedCheck_1136_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1136_ == 0)
{
v___x_1131_ = v___x_1115_;
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_a_1129_);
lean_inc(v_a_1128_);
lean_dec(v___x_1115_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1136_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___x_1134_; 
if (v_isShared_1132_ == 0)
{
v___x_1134_ = v___x_1131_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_a_1128_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v_a_1129_);
v___x_1134_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
return v___x_1134_;
}
}
}
}
else
{
lean_object* v_a_1137_; lean_object* v_a_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1145_; 
lean_dec_ref(v___y_1085_);
lean_dec_ref(v_b_1083_);
lean_dec_ref(v_v_1082_);
lean_dec_ref(v_t_1081_);
lean_dec(v_x_1080_);
v_a_1137_ = lean_ctor_get(v___x_1113_, 0);
v_a_1138_ = lean_ctor_get(v___x_1113_, 1);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1140_ = v___x_1113_;
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_a_1138_);
lean_inc(v_a_1137_);
lean_dec(v___x_1113_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1145_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1143_; 
if (v_isShared_1141_ == 0)
{
v___x_1143_ = v___x_1140_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_a_1137_);
lean_ctor_set(v_reuseFailAlloc_1144_, 1, v_a_1138_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
}
v___jp_1089_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1092_ = l_Lean_Expr_letE___override(v_x_1080_, v_t_1081_, v_v_1082_, v_b_1083_, v_nondep_1084_);
v___x_1093_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1092_, v___y_1091_);
if (lean_ptr_tag(v___x_1093_) == 0)
{
lean_object* v_a_1094_; lean_object* v_a_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1103_; 
v_a_1094_ = lean_ctor_get(v___x_1093_, 0);
v_a_1095_ = lean_ctor_get(v___x_1093_, 1);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1097_ = v___x_1093_;
v_isShared_1098_ = v_isSharedCheck_1103_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_a_1095_);
lean_inc(v_a_1094_);
lean_dec(v___x_1093_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1103_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1099_; lean_object* v___x_1101_; 
v___x_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1099_, 0, v_a_1094_);
lean_ctor_set(v___x_1099_, 1, v___y_1090_);
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 0, v___x_1099_);
v___x_1101_ = v___x_1097_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1099_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_a_1095_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
else
{
lean_object* v_a_1104_; lean_object* v_a_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1112_; 
lean_dec_ref(v___y_1090_);
v_a_1104_ = lean_ctor_get(v___x_1093_, 0);
v_a_1105_ = lean_ctor_get(v___x_1093_, 1);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1107_ = v___x_1093_;
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_a_1105_);
lean_inc(v_a_1104_);
lean_dec(v___x_1093_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4___boxed(lean_object* v_x_1146_, lean_object* v_t_1147_, lean_object* v_v_1148_, lean_object* v_b_1149_, lean_object* v_nondep_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
uint8_t v_nondep_boxed_1155_; uint8_t v___y_13756__boxed_1156_; lean_object* v_res_1157_; 
v_nondep_boxed_1155_ = lean_unbox(v_nondep_1150_);
v___y_13756__boxed_1156_ = lean_unbox(v___y_1152_);
v_res_1157_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_x_1146_, v_t_1147_, v_v_1148_, v_b_1149_, v_nondep_boxed_1155_, v___y_1151_, v___y_13756__boxed_1156_, v___y_1153_, v___y_1154_);
lean_dec_ref(v___y_1153_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(lean_object* v_msg_1165_, lean_object* v___y_1166_, uint8_t v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v___f_1170_; lean_object* v___f_1171_; lean_object* v___f_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___f_1182_; lean_object* v___f_1183_; lean_object* v___f_1184_; lean_object* v___f_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_12975__overap_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
v___f_1170_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__0));
v___f_1171_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__1));
v___f_1172_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__2));
v___x_1173_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__3));
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1173_);
lean_ctor_set(v___x_1174_, 1, v___f_1170_);
v___x_1175_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__4));
v___x_1176_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__5));
v___x_1177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1174_);
lean_ctor_set(v___x_1177_, 1, v___x_1175_);
lean_ctor_set(v___x_1177_, 2, v___f_1171_);
lean_ctor_set(v___x_1177_, 3, v___f_1172_);
lean_ctor_set(v___x_1177_, 4, v___x_1176_);
v___x_1178_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___closed__6));
v___x_1179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1177_);
lean_ctor_set(v___x_1179_, 1, v___x_1178_);
v___x_1180_ = l_ReaderT_instMonad___redArg(v___x_1179_);
v___x_1181_ = l_ReaderT_instMonad___redArg(v___x_1180_);
lean_inc_ref_n(v___x_1181_, 6);
v___f_1182_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1182_, 0, v___x_1181_);
v___f_1183_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1183_, 0, v___x_1181_);
v___f_1184_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1184_, 0, v___x_1181_);
v___f_1185_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1185_, 0, v___x_1181_);
v___x_1186_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1186_, 0, lean_box(0));
lean_closure_set(v___x_1186_, 1, lean_box(0));
lean_closure_set(v___x_1186_, 2, v___x_1181_);
v___x_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
lean_ctor_set(v___x_1187_, 1, v___f_1182_);
v___x_1188_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1188_, 0, lean_box(0));
lean_closure_set(v___x_1188_, 1, lean_box(0));
lean_closure_set(v___x_1188_, 2, v___x_1181_);
v___x_1189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1187_);
lean_ctor_set(v___x_1189_, 1, v___x_1188_);
lean_ctor_set(v___x_1189_, 2, v___f_1183_);
lean_ctor_set(v___x_1189_, 3, v___f_1184_);
lean_ctor_set(v___x_1189_, 4, v___f_1185_);
v___x_1190_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1190_, 0, lean_box(0));
lean_closure_set(v___x_1190_, 1, lean_box(0));
lean_closure_set(v___x_1190_, 2, v___x_1181_);
v___x_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1189_);
lean_ctor_set(v___x_1191_, 1, v___x_1190_);
v___x_1192_ = l_Lean_instInhabitedExpr;
v___x_1193_ = l_instInhabitedOfMonad___redArg(v___x_1191_, v___x_1192_);
v___x_12975__overap_1194_ = lean_panic_fn_borrowed(v___x_1193_, v_msg_1165_);
lean_dec(v___x_1193_);
v___x_1195_ = lean_box(v___y_1167_);
lean_inc_ref(v___y_1168_);
v___x_1196_ = lean_apply_4(v___x_12975__overap_1194_, v___y_1166_, v___x_1195_, v___y_1168_, v___y_1169_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7___boxed(lean_object* v_msg_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
uint8_t v___y_13899__boxed_1202_; lean_object* v_res_1203_; 
v___y_13899__boxed_1202_ = lean_unbox(v___y_1199_);
v_res_1203_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(v_msg_1197_, v___y_1198_, v___y_13899__boxed_1202_, v___y_1200_, v___y_1201_);
lean_dec_ref(v___y_1200_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(lean_object* v_d_1204_, lean_object* v_e_1205_, lean_object* v___y_1206_, uint8_t v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
lean_object* v___y_1211_; lean_object* v___y_1212_; 
if (v___y_1207_ == 0)
{
v___y_1211_ = v___y_1206_;
v___y_1212_ = v___y_1209_;
goto v___jp_1210_;
}
else
{
lean_object* v___x_1234_; 
v___x_1234_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_1205_, v___y_1207_, v___y_1208_, v___y_1209_);
if (lean_ptr_tag(v___x_1234_) == 0)
{
lean_object* v_a_1235_; 
v_a_1235_ = lean_ctor_get(v___x_1234_, 1);
lean_inc(v_a_1235_);
lean_dec_ref_known(v___x_1234_, 2);
v___y_1211_ = v___y_1206_;
v___y_1212_ = v_a_1235_;
goto v___jp_1210_;
}
else
{
lean_object* v_a_1236_; lean_object* v_a_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1244_; 
lean_dec_ref(v___y_1206_);
lean_dec_ref(v_e_1205_);
lean_dec(v_d_1204_);
v_a_1236_ = lean_ctor_get(v___x_1234_, 0);
v_a_1237_ = lean_ctor_get(v___x_1234_, 1);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1234_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1239_ = v___x_1234_;
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_a_1237_);
lean_inc(v_a_1236_);
lean_dec(v___x_1234_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1242_; 
if (v_isShared_1240_ == 0)
{
v___x_1242_ = v___x_1239_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_a_1236_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v_a_1237_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
v___jp_1210_:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; 
v___x_1213_ = l_Lean_Expr_mdata___override(v_d_1204_, v_e_1205_);
v___x_1214_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1213_, v___y_1212_);
if (lean_ptr_tag(v___x_1214_) == 0)
{
lean_object* v_a_1215_; lean_object* v_a_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1224_; 
v_a_1215_ = lean_ctor_get(v___x_1214_, 0);
v_a_1216_ = lean_ctor_get(v___x_1214_, 1);
v_isSharedCheck_1224_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1218_ = v___x_1214_;
v_isShared_1219_ = v_isSharedCheck_1224_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_a_1216_);
lean_inc(v_a_1215_);
lean_dec(v___x_1214_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1224_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1220_; lean_object* v___x_1222_; 
v___x_1220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1220_, 0, v_a_1215_);
lean_ctor_set(v___x_1220_, 1, v___y_1211_);
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___x_1220_);
v___x_1222_ = v___x_1218_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v___x_1220_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_a_1216_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
return v___x_1222_;
}
}
}
else
{
lean_object* v_a_1225_; lean_object* v_a_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1233_; 
lean_dec_ref(v___y_1211_);
v_a_1225_ = lean_ctor_get(v___x_1214_, 0);
v_a_1226_ = lean_ctor_get(v___x_1214_, 1);
v_isSharedCheck_1233_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1228_ = v___x_1214_;
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_a_1226_);
lean_inc(v_a_1225_);
lean_dec(v___x_1214_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1231_; 
if (v_isShared_1229_ == 0)
{
v___x_1231_ = v___x_1228_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_a_1225_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_a_1226_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5___boxed(lean_object* v_d_1245_, lean_object* v_e_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
uint8_t v___y_13970__boxed_1251_; lean_object* v_res_1252_; 
v___y_13970__boxed_1251_ = lean_unbox(v___y_1248_);
v_res_1252_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(v_d_1245_, v_e_1246_, v___y_1247_, v___y_13970__boxed_1251_, v___y_1249_, v___y_1250_);
lean_dec_ref(v___y_1249_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(lean_object* v_x_1253_, uint8_t v_bi_1254_, lean_object* v_t_1255_, lean_object* v_b_1256_, lean_object* v___y_1257_, uint8_t v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_){
_start:
{
lean_object* v___y_1262_; lean_object* v___y_1263_; 
if (v___y_1258_ == 0)
{
v___y_1262_ = v___y_1257_;
v___y_1263_ = v___y_1260_;
goto v___jp_1261_;
}
else
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_1255_, v___y_1258_, v___y_1259_, v___y_1260_);
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; lean_object* v___x_1287_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 1);
lean_inc(v_a_1286_);
lean_dec_ref_known(v___x_1285_, 2);
v___x_1287_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_1256_, v___y_1258_, v___y_1259_, v_a_1286_);
if (lean_ptr_tag(v___x_1287_) == 0)
{
lean_object* v_a_1288_; 
v_a_1288_ = lean_ctor_get(v___x_1287_, 1);
lean_inc(v_a_1288_);
lean_dec_ref_known(v___x_1287_, 2);
v___y_1262_ = v___y_1257_;
v___y_1263_ = v_a_1288_;
goto v___jp_1261_;
}
else
{
lean_object* v_a_1289_; lean_object* v_a_1290_; lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1297_; 
lean_dec_ref(v___y_1257_);
lean_dec_ref(v_b_1256_);
lean_dec_ref(v_t_1255_);
lean_dec(v_x_1253_);
v_a_1289_ = lean_ctor_get(v___x_1287_, 0);
v_a_1290_ = lean_ctor_get(v___x_1287_, 1);
v_isSharedCheck_1297_ = !lean_is_exclusive(v___x_1287_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1292_ = v___x_1287_;
v_isShared_1293_ = v_isSharedCheck_1297_;
goto v_resetjp_1291_;
}
else
{
lean_inc(v_a_1290_);
lean_inc(v_a_1289_);
lean_dec(v___x_1287_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1297_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v___x_1295_; 
if (v_isShared_1293_ == 0)
{
v___x_1295_ = v___x_1292_;
goto v_reusejp_1294_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v_a_1289_);
lean_ctor_set(v_reuseFailAlloc_1296_, 1, v_a_1290_);
v___x_1295_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1294_;
}
v_reusejp_1294_:
{
return v___x_1295_;
}
}
}
}
else
{
lean_object* v_a_1298_; lean_object* v_a_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1306_; 
lean_dec_ref(v___y_1257_);
lean_dec_ref(v_b_1256_);
lean_dec_ref(v_t_1255_);
lean_dec(v_x_1253_);
v_a_1298_ = lean_ctor_get(v___x_1285_, 0);
v_a_1299_ = lean_ctor_get(v___x_1285_, 1);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1301_ = v___x_1285_;
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_a_1299_);
lean_inc(v_a_1298_);
lean_dec(v___x_1285_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1304_; 
if (v_isShared_1302_ == 0)
{
v___x_1304_ = v___x_1301_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_a_1298_);
lean_ctor_set(v_reuseFailAlloc_1305_, 1, v_a_1299_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
}
}
v___jp_1261_:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = l_Lean_Expr_forallE___override(v_x_1253_, v_t_1255_, v_b_1256_, v_bi_1254_);
v___x_1265_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_1264_, v___y_1263_);
if (lean_ptr_tag(v___x_1265_) == 0)
{
lean_object* v_a_1266_; lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1275_; 
v_a_1266_ = lean_ctor_get(v___x_1265_, 0);
v_a_1267_ = lean_ctor_get(v___x_1265_, 1);
v_isSharedCheck_1275_ = !lean_is_exclusive(v___x_1265_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1269_ = v___x_1265_;
v_isShared_1270_ = v_isSharedCheck_1275_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_inc(v_a_1266_);
lean_dec(v___x_1265_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1275_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1271_; lean_object* v___x_1273_; 
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v_a_1266_);
lean_ctor_set(v___x_1271_, 1, v___y_1262_);
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 0, v___x_1271_);
v___x_1273_ = v___x_1269_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v___x_1271_);
lean_ctor_set(v_reuseFailAlloc_1274_, 1, v_a_1267_);
v___x_1273_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
return v___x_1273_;
}
}
}
else
{
lean_object* v_a_1276_; lean_object* v_a_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1284_; 
lean_dec_ref(v___y_1262_);
v_a_1276_ = lean_ctor_get(v___x_1265_, 0);
v_a_1277_ = lean_ctor_get(v___x_1265_, 1);
v_isSharedCheck_1284_ = !lean_is_exclusive(v___x_1265_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1279_ = v___x_1265_;
v_isShared_1280_ = v_isSharedCheck_1284_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_a_1277_);
lean_inc(v_a_1276_);
lean_dec(v___x_1265_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1284_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1282_; 
if (v_isShared_1280_ == 0)
{
v___x_1282_ = v___x_1279_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_a_1276_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_a_1277_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3___boxed(lean_object* v_x_1307_, lean_object* v_bi_1308_, lean_object* v_t_1309_, lean_object* v_b_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
uint8_t v_bi_boxed_1315_; uint8_t v___y_14053__boxed_1316_; lean_object* v_res_1317_; 
v_bi_boxed_1315_ = lean_unbox(v_bi_1308_);
v___y_14053__boxed_1316_ = lean_unbox(v___y_1312_);
v_res_1317_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_x_1307_, v_bi_boxed_1315_, v_t_1309_, v_b_1310_, v___y_1311_, v___y_14053__boxed_1316_, v___y_1313_, v___y_1314_);
lean_dec_ref(v___y_1313_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(lean_object* v_a_1318_, lean_object* v_x_1319_){
_start:
{
if (!lean_is_scalar(v_x_1319_))
{
lean_object* v_key_1321_; lean_object* v_value_1322_; lean_object* v_tail_1323_; lean_object* v_fst_1324_; lean_object* v_snd_1325_; lean_object* v_fst_1326_; lean_object* v_snd_1327_; size_t v___x_1328_; size_t v___x_1329_; uint8_t v___x_1330_; 
v_key_1321_ = lean_ctor_get(v_x_1319_, 0);
v_value_1322_ = lean_ctor_get(v_x_1319_, 1);
v_tail_1323_ = lean_ctor_get(v_x_1319_, 2);
v_fst_1324_ = lean_ctor_get(v_key_1321_, 0);
v_snd_1325_ = lean_ctor_get(v_key_1321_, 1);
v_fst_1326_ = lean_ctor_get(v_a_1318_, 0);
v_snd_1327_ = lean_ctor_get(v_a_1318_, 1);
v___x_1328_ = lean_ptr_addr(v_fst_1324_);
v___x_1329_ = lean_ptr_addr(v_fst_1326_);
v___x_1330_ = lean_usize_dec_eq(v___x_1328_, v___x_1329_);
if (v___x_1330_ == 0)
{
v_x_1319_ = v_tail_1323_;
goto _start;
}
else
{
uint8_t v___x_1332_; 
v___x_1332_ = lean_nat_dec_eq(v_snd_1325_, v_snd_1327_);
if (v___x_1332_ == 0)
{
v_x_1319_ = v_tail_1323_;
goto _start;
}
else
{
lean_object* v___x_1334_; 
lean_inc(v_value_1322_);
v___x_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1334_, 0, v_value_1322_);
return v___x_1334_;
}
}
}
else
{
lean_object* v___x_1320_; 
v___x_1320_ = lean_box(0);
return v___x_1320_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg___boxed(lean_object* v_a_1335_, lean_object* v_x_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1335_, v_x_1336_);
lean_dec(v_x_1336_);
lean_dec_ref(v_a_1335_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(lean_object* v_m_1338_, lean_object* v_a_1339_){
_start:
{
lean_object* v_buckets_1340_; lean_object* v_fst_1341_; lean_object* v_snd_1342_; lean_object* v___x_1343_; size_t v___x_1344_; size_t v___x_1345_; size_t v___x_1346_; uint64_t v___x_1347_; uint64_t v___x_1348_; uint64_t v___x_1349_; uint64_t v___x_1350_; uint64_t v___x_1351_; uint64_t v_fold_1352_; uint64_t v___x_1353_; uint64_t v___x_1354_; uint64_t v___x_1355_; size_t v___x_1356_; size_t v___x_1357_; size_t v___x_1358_; size_t v___x_1359_; size_t v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v_buckets_1340_ = lean_ctor_get(v_m_1338_, 1);
v_fst_1341_ = lean_ctor_get(v_a_1339_, 0);
v_snd_1342_ = lean_ctor_get(v_a_1339_, 1);
v___x_1343_ = lean_array_get_size(v_buckets_1340_);
v___x_1344_ = lean_ptr_addr(v_fst_1341_);
v___x_1345_ = ((size_t)3ULL);
v___x_1346_ = lean_usize_shift_right(v___x_1344_, v___x_1345_);
v___x_1347_ = lean_usize_to_uint64(v___x_1346_);
v___x_1348_ = lean_uint64_of_nat(v_snd_1342_);
v___x_1349_ = lean_uint64_mix_hash(v___x_1347_, v___x_1348_);
v___x_1350_ = 32ULL;
v___x_1351_ = lean_uint64_shift_right(v___x_1349_, v___x_1350_);
v_fold_1352_ = lean_uint64_xor(v___x_1349_, v___x_1351_);
v___x_1353_ = 16ULL;
v___x_1354_ = lean_uint64_shift_right(v_fold_1352_, v___x_1353_);
v___x_1355_ = lean_uint64_xor(v_fold_1352_, v___x_1354_);
v___x_1356_ = lean_uint64_to_usize(v___x_1355_);
v___x_1357_ = lean_usize_of_nat(v___x_1343_);
v___x_1358_ = ((size_t)1ULL);
v___x_1359_ = lean_usize_sub(v___x_1357_, v___x_1358_);
v___x_1360_ = lean_usize_land(v___x_1356_, v___x_1359_);
v___x_1361_ = lean_array_uget_borrowed(v_buckets_1340_, v___x_1360_);
v___x_1362_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1339_, v___x_1361_);
return v___x_1362_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_1363_, lean_object* v_a_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_m_1363_, v_a_1364_);
lean_dec_ref(v_a_1364_);
lean_dec_ref(v_m_1363_);
return v_res_1365_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; 
v___x_1369_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2));
v___x_1370_ = lean_unsigned_to_nat(67u);
v___x_1371_ = lean_unsigned_to_nat(35u);
v___x_1372_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__1));
v___x_1373_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__0));
v___x_1374_ = l_mkPanicMessageWithDecl(v___x_1373_, v___x_1372_, v___x_1371_, v___x_1370_, v___x_1369_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(lean_object* v_n_1375_, lean_object* v_xs_1376_, lean_object* v_e_1377_, lean_object* v_offset_1378_, lean_object* v_a_1379_, uint8_t v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_){
_start:
{
switch(lean_ptr_tag(v_e_1377_))
{
case 5:
{
lean_object* v_fn_1383_; lean_object* v_arg_1384_; lean_object* v___x_1385_; 
v_fn_1383_ = lean_ctor_get(v_e_1377_, 0);
v_arg_1384_ = lean_ctor_get(v_e_1377_, 1);
lean_inc(v_offset_1378_);
lean_inc_ref(v_fn_1383_);
v___x_1385_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_fn_1383_, v_offset_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
if (lean_ptr_tag(v___x_1385_) == 0)
{
lean_object* v_a_1386_; lean_object* v_a_1387_; lean_object* v_fst_1388_; lean_object* v_snd_1389_; lean_object* v___x_1390_; 
v_a_1386_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_a_1386_);
v_a_1387_ = lean_ctor_get(v___x_1385_, 1);
lean_inc(v_a_1387_);
lean_dec_ref_known(v___x_1385_, 2);
v_fst_1388_ = lean_ctor_get(v_a_1386_, 0);
lean_inc(v_fst_1388_);
v_snd_1389_ = lean_ctor_get(v_a_1386_, 1);
lean_inc(v_snd_1389_);
lean_dec(v_a_1386_);
lean_inc_ref(v_arg_1384_);
v___x_1390_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_arg_1384_, v_offset_1378_, v_snd_1389_, v_a_1380_, v_a_1381_, v_a_1387_);
if (lean_ptr_tag(v___x_1390_) == 0)
{
lean_object* v_a_1391_; lean_object* v_a_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1416_; 
v_a_1391_ = lean_ctor_get(v___x_1390_, 0);
v_a_1392_ = lean_ctor_get(v___x_1390_, 1);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1390_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1394_ = v___x_1390_;
v_isShared_1395_ = v_isSharedCheck_1416_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_a_1392_);
lean_inc(v_a_1391_);
lean_dec(v___x_1390_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1416_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v_fst_1396_; lean_object* v_snd_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1415_; 
v_fst_1396_ = lean_ctor_get(v_a_1391_, 0);
v_snd_1397_ = lean_ctor_get(v_a_1391_, 1);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_a_1391_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1399_ = v_a_1391_;
v_isShared_1400_ = v_isSharedCheck_1415_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_snd_1397_);
lean_inc(v_fst_1396_);
lean_dec(v_a_1391_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1415_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
size_t v___x_1401_; size_t v___x_1402_; uint8_t v___x_1403_; 
v___x_1401_ = lean_ptr_addr(v_fn_1383_);
v___x_1402_ = lean_ptr_addr(v_fst_1388_);
v___x_1403_ = lean_usize_dec_eq(v___x_1401_, v___x_1402_);
if (v___x_1403_ == 0)
{
lean_object* v___x_1404_; 
lean_del_object(v___x_1399_);
lean_del_object(v___x_1394_);
lean_dec_ref_known(v_e_1377_, 2);
v___x_1404_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_1388_, v_fst_1396_, v_snd_1397_, v_a_1380_, v_a_1381_, v_a_1392_);
return v___x_1404_;
}
else
{
size_t v___x_1405_; size_t v___x_1406_; uint8_t v___x_1407_; 
v___x_1405_ = lean_ptr_addr(v_arg_1384_);
v___x_1406_ = lean_ptr_addr(v_fst_1396_);
v___x_1407_ = lean_usize_dec_eq(v___x_1405_, v___x_1406_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; 
lean_del_object(v___x_1399_);
lean_del_object(v___x_1394_);
lean_dec_ref_known(v_e_1377_, 2);
v___x_1408_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_1388_, v_fst_1396_, v_snd_1397_, v_a_1380_, v_a_1381_, v_a_1392_);
return v___x_1408_;
}
else
{
lean_object* v___x_1410_; 
lean_dec(v_fst_1396_);
lean_dec(v_fst_1388_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v_e_1377_);
v___x_1410_ = v___x_1399_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_e_1377_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_snd_1397_);
v___x_1410_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 0, v___x_1410_);
v___x_1412_ = v___x_1394_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v_a_1392_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1388_);
lean_dec_ref_known(v_e_1377_, 2);
return v___x_1390_;
}
}
else
{
lean_dec_ref_known(v_e_1377_, 2);
lean_dec(v_offset_1378_);
return v___x_1385_;
}
}
case 6:
{
lean_object* v_binderName_1417_; lean_object* v_binderType_1418_; lean_object* v_body_1419_; uint8_t v_binderInfo_1420_; lean_object* v___x_1421_; 
v_binderName_1417_ = lean_ctor_get(v_e_1377_, 0);
v_binderType_1418_ = lean_ctor_get(v_e_1377_, 1);
v_body_1419_ = lean_ctor_get(v_e_1377_, 2);
v_binderInfo_1420_ = lean_ctor_get_uint8(v_e_1377_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1378_);
lean_inc_ref(v_binderType_1418_);
v___x_1421_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_binderType_1418_, v_offset_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
if (lean_ptr_tag(v___x_1421_) == 0)
{
lean_object* v_a_1422_; lean_object* v_a_1423_; lean_object* v_fst_1424_; lean_object* v_snd_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v_a_1422_ = lean_ctor_get(v___x_1421_, 0);
lean_inc(v_a_1422_);
v_a_1423_ = lean_ctor_get(v___x_1421_, 1);
lean_inc(v_a_1423_);
lean_dec_ref_known(v___x_1421_, 2);
v_fst_1424_ = lean_ctor_get(v_a_1422_, 0);
lean_inc(v_fst_1424_);
v_snd_1425_ = lean_ctor_get(v_a_1422_, 1);
lean_inc(v_snd_1425_);
lean_dec(v_a_1422_);
v___x_1426_ = lean_unsigned_to_nat(1u);
v___x_1427_ = lean_nat_add(v_offset_1378_, v___x_1426_);
lean_dec(v_offset_1378_);
lean_inc_ref(v_body_1419_);
v___x_1428_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_body_1419_, v___x_1427_, v_snd_1425_, v_a_1380_, v_a_1381_, v_a_1423_);
if (lean_ptr_tag(v___x_1428_) == 0)
{
lean_object* v_a_1429_; lean_object* v_a_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1454_; 
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
v_a_1430_ = lean_ctor_get(v___x_1428_, 1);
v_isSharedCheck_1454_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1454_ == 0)
{
v___x_1432_ = v___x_1428_;
v_isShared_1433_ = v_isSharedCheck_1454_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_a_1430_);
lean_inc(v_a_1429_);
lean_dec(v___x_1428_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1454_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v_fst_1434_; lean_object* v_snd_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1453_; 
v_fst_1434_ = lean_ctor_get(v_a_1429_, 0);
v_snd_1435_ = lean_ctor_get(v_a_1429_, 1);
v_isSharedCheck_1453_ = !lean_is_exclusive(v_a_1429_);
if (v_isSharedCheck_1453_ == 0)
{
v___x_1437_ = v_a_1429_;
v_isShared_1438_ = v_isSharedCheck_1453_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_snd_1435_);
lean_inc(v_fst_1434_);
lean_dec(v_a_1429_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1453_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
size_t v___x_1439_; size_t v___x_1440_; uint8_t v___x_1441_; 
v___x_1439_ = lean_ptr_addr(v_binderType_1418_);
v___x_1440_ = lean_ptr_addr(v_fst_1424_);
v___x_1441_ = lean_usize_dec_eq(v___x_1439_, v___x_1440_);
if (v___x_1441_ == 0)
{
lean_object* v___x_1442_; 
lean_inc(v_binderName_1417_);
lean_del_object(v___x_1437_);
lean_del_object(v___x_1432_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1442_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_1417_, v_binderInfo_1420_, v_fst_1424_, v_fst_1434_, v_snd_1435_, v_a_1380_, v_a_1381_, v_a_1430_);
return v___x_1442_;
}
else
{
size_t v___x_1443_; size_t v___x_1444_; uint8_t v___x_1445_; 
v___x_1443_ = lean_ptr_addr(v_body_1419_);
v___x_1444_ = lean_ptr_addr(v_fst_1434_);
v___x_1445_ = lean_usize_dec_eq(v___x_1443_, v___x_1444_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; 
lean_inc(v_binderName_1417_);
lean_del_object(v___x_1437_);
lean_del_object(v___x_1432_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1446_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_1417_, v_binderInfo_1420_, v_fst_1424_, v_fst_1434_, v_snd_1435_, v_a_1380_, v_a_1381_, v_a_1430_);
return v___x_1446_;
}
else
{
lean_object* v___x_1448_; 
lean_dec(v_fst_1434_);
lean_dec(v_fst_1424_);
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 0, v_e_1377_);
v___x_1448_ = v___x_1437_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_e_1377_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_snd_1435_);
v___x_1448_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
lean_object* v___x_1450_; 
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 0, v___x_1448_);
v___x_1450_ = v___x_1432_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v___x_1448_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v_a_1430_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1424_);
lean_dec_ref_known(v_e_1377_, 3);
return v___x_1428_;
}
}
else
{
lean_dec_ref_known(v_e_1377_, 3);
lean_dec(v_offset_1378_);
return v___x_1421_;
}
}
case 7:
{
lean_object* v_binderName_1455_; lean_object* v_binderType_1456_; lean_object* v_body_1457_; uint8_t v_binderInfo_1458_; lean_object* v___x_1459_; 
v_binderName_1455_ = lean_ctor_get(v_e_1377_, 0);
v_binderType_1456_ = lean_ctor_get(v_e_1377_, 1);
v_body_1457_ = lean_ctor_get(v_e_1377_, 2);
v_binderInfo_1458_ = lean_ctor_get_uint8(v_e_1377_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1378_);
lean_inc_ref(v_binderType_1456_);
v___x_1459_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_binderType_1456_, v_offset_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
if (lean_ptr_tag(v___x_1459_) == 0)
{
lean_object* v_a_1460_; lean_object* v_a_1461_; lean_object* v_fst_1462_; lean_object* v_snd_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v_a_1460_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_a_1460_);
v_a_1461_ = lean_ctor_get(v___x_1459_, 1);
lean_inc(v_a_1461_);
lean_dec_ref_known(v___x_1459_, 2);
v_fst_1462_ = lean_ctor_get(v_a_1460_, 0);
lean_inc(v_fst_1462_);
v_snd_1463_ = lean_ctor_get(v_a_1460_, 1);
lean_inc(v_snd_1463_);
lean_dec(v_a_1460_);
v___x_1464_ = lean_unsigned_to_nat(1u);
v___x_1465_ = lean_nat_add(v_offset_1378_, v___x_1464_);
lean_dec(v_offset_1378_);
lean_inc_ref(v_body_1457_);
v___x_1466_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_body_1457_, v___x_1465_, v_snd_1463_, v_a_1380_, v_a_1381_, v_a_1461_);
if (lean_ptr_tag(v___x_1466_) == 0)
{
lean_object* v_a_1467_; lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1492_; 
v_a_1467_ = lean_ctor_get(v___x_1466_, 0);
v_a_1468_ = lean_ctor_get(v___x_1466_, 1);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1466_);
if (v_isSharedCheck_1492_ == 0)
{
v___x_1470_ = v___x_1466_;
v_isShared_1471_ = v_isSharedCheck_1492_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_inc(v_a_1467_);
lean_dec(v___x_1466_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1492_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v_fst_1472_; lean_object* v_snd_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1491_; 
v_fst_1472_ = lean_ctor_get(v_a_1467_, 0);
v_snd_1473_ = lean_ctor_get(v_a_1467_, 1);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_a_1467_);
if (v_isSharedCheck_1491_ == 0)
{
v___x_1475_ = v_a_1467_;
v_isShared_1476_ = v_isSharedCheck_1491_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_snd_1473_);
lean_inc(v_fst_1472_);
lean_dec(v_a_1467_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1491_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
size_t v___x_1477_; size_t v___x_1478_; uint8_t v___x_1479_; 
v___x_1477_ = lean_ptr_addr(v_binderType_1456_);
v___x_1478_ = lean_ptr_addr(v_fst_1462_);
v___x_1479_ = lean_usize_dec_eq(v___x_1477_, v___x_1478_);
if (v___x_1479_ == 0)
{
lean_object* v___x_1480_; 
lean_inc(v_binderName_1455_);
lean_del_object(v___x_1475_);
lean_del_object(v___x_1470_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1480_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_1455_, v_binderInfo_1458_, v_fst_1462_, v_fst_1472_, v_snd_1473_, v_a_1380_, v_a_1381_, v_a_1468_);
return v___x_1480_;
}
else
{
size_t v___x_1481_; size_t v___x_1482_; uint8_t v___x_1483_; 
v___x_1481_ = lean_ptr_addr(v_body_1457_);
v___x_1482_ = lean_ptr_addr(v_fst_1472_);
v___x_1483_ = lean_usize_dec_eq(v___x_1481_, v___x_1482_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; 
lean_inc(v_binderName_1455_);
lean_del_object(v___x_1475_);
lean_del_object(v___x_1470_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1484_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_1455_, v_binderInfo_1458_, v_fst_1462_, v_fst_1472_, v_snd_1473_, v_a_1380_, v_a_1381_, v_a_1468_);
return v___x_1484_;
}
else
{
lean_object* v___x_1486_; 
lean_dec(v_fst_1472_);
lean_dec(v_fst_1462_);
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 0, v_e_1377_);
v___x_1486_ = v___x_1475_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v_e_1377_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v_snd_1473_);
v___x_1486_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
lean_object* v___x_1488_; 
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 0, v___x_1486_);
v___x_1488_ = v___x_1470_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1486_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v_a_1468_);
v___x_1488_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
return v___x_1488_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1462_);
lean_dec_ref_known(v_e_1377_, 3);
return v___x_1466_;
}
}
else
{
lean_dec_ref_known(v_e_1377_, 3);
lean_dec(v_offset_1378_);
return v___x_1459_;
}
}
case 8:
{
lean_object* v_declName_1493_; lean_object* v_type_1494_; lean_object* v_value_1495_; lean_object* v_body_1496_; uint8_t v_nondep_1497_; lean_object* v___x_1498_; 
v_declName_1493_ = lean_ctor_get(v_e_1377_, 0);
v_type_1494_ = lean_ctor_get(v_e_1377_, 1);
v_value_1495_ = lean_ctor_get(v_e_1377_, 2);
v_body_1496_ = lean_ctor_get(v_e_1377_, 3);
v_nondep_1497_ = lean_ctor_get_uint8(v_e_1377_, sizeof(void*)*4 + 8);
lean_inc(v_offset_1378_);
lean_inc_ref(v_type_1494_);
v___x_1498_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_type_1494_, v_offset_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
if (lean_ptr_tag(v___x_1498_) == 0)
{
lean_object* v_a_1499_; lean_object* v_a_1500_; lean_object* v_fst_1501_; lean_object* v_snd_1502_; lean_object* v___x_1503_; 
v_a_1499_ = lean_ctor_get(v___x_1498_, 0);
lean_inc(v_a_1499_);
v_a_1500_ = lean_ctor_get(v___x_1498_, 1);
lean_inc(v_a_1500_);
lean_dec_ref_known(v___x_1498_, 2);
v_fst_1501_ = lean_ctor_get(v_a_1499_, 0);
lean_inc(v_fst_1501_);
v_snd_1502_ = lean_ctor_get(v_a_1499_, 1);
lean_inc(v_snd_1502_);
lean_dec(v_a_1499_);
lean_inc(v_offset_1378_);
lean_inc_ref(v_value_1495_);
v___x_1503_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_value_1495_, v_offset_1378_, v_snd_1502_, v_a_1380_, v_a_1381_, v_a_1500_);
if (lean_ptr_tag(v___x_1503_) == 0)
{
lean_object* v_a_1504_; lean_object* v_a_1505_; lean_object* v_fst_1506_; lean_object* v_snd_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
v_a_1504_ = lean_ctor_get(v___x_1503_, 0);
lean_inc(v_a_1504_);
v_a_1505_ = lean_ctor_get(v___x_1503_, 1);
lean_inc(v_a_1505_);
lean_dec_ref_known(v___x_1503_, 2);
v_fst_1506_ = lean_ctor_get(v_a_1504_, 0);
lean_inc(v_fst_1506_);
v_snd_1507_ = lean_ctor_get(v_a_1504_, 1);
lean_inc(v_snd_1507_);
lean_dec(v_a_1504_);
v___x_1508_ = lean_unsigned_to_nat(1u);
v___x_1509_ = lean_nat_add(v_offset_1378_, v___x_1508_);
lean_dec(v_offset_1378_);
lean_inc_ref(v_body_1496_);
v___x_1510_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_body_1496_, v___x_1509_, v_snd_1507_, v_a_1380_, v_a_1381_, v_a_1505_);
if (lean_ptr_tag(v___x_1510_) == 0)
{
lean_object* v_a_1511_; lean_object* v_a_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1540_; 
v_a_1511_ = lean_ctor_get(v___x_1510_, 0);
v_a_1512_ = lean_ctor_get(v___x_1510_, 1);
v_isSharedCheck_1540_ = !lean_is_exclusive(v___x_1510_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1514_ = v___x_1510_;
v_isShared_1515_ = v_isSharedCheck_1540_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_a_1512_);
lean_inc(v_a_1511_);
lean_dec(v___x_1510_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1540_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v_fst_1516_; lean_object* v_snd_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1539_; 
v_fst_1516_ = lean_ctor_get(v_a_1511_, 0);
v_snd_1517_ = lean_ctor_get(v_a_1511_, 1);
v_isSharedCheck_1539_ = !lean_is_exclusive(v_a_1511_);
if (v_isSharedCheck_1539_ == 0)
{
v___x_1519_ = v_a_1511_;
v_isShared_1520_ = v_isSharedCheck_1539_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_snd_1517_);
lean_inc(v_fst_1516_);
lean_dec(v_a_1511_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1539_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
size_t v___x_1521_; size_t v___x_1522_; uint8_t v___x_1523_; 
v___x_1521_ = lean_ptr_addr(v_type_1494_);
v___x_1522_ = lean_ptr_addr(v_fst_1501_);
v___x_1523_ = lean_usize_dec_eq(v___x_1521_, v___x_1522_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; 
lean_inc(v_declName_1493_);
lean_del_object(v___x_1519_);
lean_del_object(v___x_1514_);
lean_dec_ref_known(v_e_1377_, 4);
v___x_1524_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_1493_, v_fst_1501_, v_fst_1506_, v_fst_1516_, v_nondep_1497_, v_snd_1517_, v_a_1380_, v_a_1381_, v_a_1512_);
return v___x_1524_;
}
else
{
size_t v___x_1525_; size_t v___x_1526_; uint8_t v___x_1527_; 
v___x_1525_ = lean_ptr_addr(v_value_1495_);
v___x_1526_ = lean_ptr_addr(v_fst_1506_);
v___x_1527_ = lean_usize_dec_eq(v___x_1525_, v___x_1526_);
if (v___x_1527_ == 0)
{
lean_object* v___x_1528_; 
lean_inc(v_declName_1493_);
lean_del_object(v___x_1519_);
lean_del_object(v___x_1514_);
lean_dec_ref_known(v_e_1377_, 4);
v___x_1528_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_1493_, v_fst_1501_, v_fst_1506_, v_fst_1516_, v_nondep_1497_, v_snd_1517_, v_a_1380_, v_a_1381_, v_a_1512_);
return v___x_1528_;
}
else
{
size_t v___x_1529_; size_t v___x_1530_; uint8_t v___x_1531_; 
v___x_1529_ = lean_ptr_addr(v_body_1496_);
v___x_1530_ = lean_ptr_addr(v_fst_1516_);
v___x_1531_ = lean_usize_dec_eq(v___x_1529_, v___x_1530_);
if (v___x_1531_ == 0)
{
lean_object* v___x_1532_; 
lean_inc(v_declName_1493_);
lean_del_object(v___x_1519_);
lean_del_object(v___x_1514_);
lean_dec_ref_known(v_e_1377_, 4);
v___x_1532_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_1493_, v_fst_1501_, v_fst_1506_, v_fst_1516_, v_nondep_1497_, v_snd_1517_, v_a_1380_, v_a_1381_, v_a_1512_);
return v___x_1532_;
}
else
{
lean_object* v___x_1534_; 
lean_dec(v_fst_1516_);
lean_dec(v_fst_1506_);
lean_dec(v_fst_1501_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 0, v_e_1377_);
v___x_1534_ = v___x_1519_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_e_1377_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v_snd_1517_);
v___x_1534_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1536_; 
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 0, v___x_1534_);
v___x_1536_ = v___x_1514_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1534_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_a_1512_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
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
lean_dec(v_fst_1506_);
lean_dec(v_fst_1501_);
lean_dec_ref_known(v_e_1377_, 4);
return v___x_1510_;
}
}
else
{
lean_dec(v_fst_1501_);
lean_dec_ref_known(v_e_1377_, 4);
lean_dec(v_offset_1378_);
return v___x_1503_;
}
}
else
{
lean_dec_ref_known(v_e_1377_, 4);
lean_dec(v_offset_1378_);
return v___x_1498_;
}
}
case 10:
{
lean_object* v_data_1541_; lean_object* v_expr_1542_; lean_object* v___x_1543_; 
v_data_1541_ = lean_ctor_get(v_e_1377_, 0);
v_expr_1542_ = lean_ctor_get(v_e_1377_, 1);
lean_inc_ref(v_expr_1542_);
v___x_1543_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_expr_1542_, v_offset_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
if (lean_ptr_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; lean_object* v_a_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1565_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
v_a_1545_ = lean_ctor_get(v___x_1543_, 1);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1547_ = v___x_1543_;
v_isShared_1548_ = v_isSharedCheck_1565_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_a_1545_);
lean_inc(v_a_1544_);
lean_dec(v___x_1543_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1565_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v_fst_1549_; lean_object* v_snd_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1564_; 
v_fst_1549_ = lean_ctor_get(v_a_1544_, 0);
v_snd_1550_ = lean_ctor_get(v_a_1544_, 1);
v_isSharedCheck_1564_ = !lean_is_exclusive(v_a_1544_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1552_ = v_a_1544_;
v_isShared_1553_ = v_isSharedCheck_1564_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_snd_1550_);
lean_inc(v_fst_1549_);
lean_dec(v_a_1544_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1564_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
size_t v___x_1554_; size_t v___x_1555_; uint8_t v___x_1556_; 
v___x_1554_ = lean_ptr_addr(v_expr_1542_);
v___x_1555_ = lean_ptr_addr(v_fst_1549_);
v___x_1556_ = lean_usize_dec_eq(v___x_1554_, v___x_1555_);
if (v___x_1556_ == 0)
{
lean_object* v___x_1557_; 
lean_inc(v_data_1541_);
lean_del_object(v___x_1552_);
lean_del_object(v___x_1547_);
lean_dec_ref_known(v_e_1377_, 2);
v___x_1557_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(v_data_1541_, v_fst_1549_, v_snd_1550_, v_a_1380_, v_a_1381_, v_a_1545_);
return v___x_1557_;
}
else
{
lean_object* v___x_1559_; 
lean_dec(v_fst_1549_);
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 0, v_e_1377_);
v___x_1559_ = v___x_1552_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v_e_1377_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v_snd_1550_);
v___x_1559_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
lean_object* v___x_1561_; 
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___x_1559_);
v___x_1561_ = v___x_1547_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1559_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_a_1545_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1377_, 2);
return v___x_1543_;
}
}
case 11:
{
lean_object* v_typeName_1566_; lean_object* v_idx_1567_; lean_object* v_struct_1568_; lean_object* v___x_1569_; 
v_typeName_1566_ = lean_ctor_get(v_e_1377_, 0);
v_idx_1567_ = lean_ctor_get(v_e_1377_, 1);
v_struct_1568_ = lean_ctor_get(v_e_1377_, 2);
lean_inc_ref(v_struct_1568_);
v___x_1569_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1375_, v_xs_1376_, v_struct_1568_, v_offset_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
if (lean_ptr_tag(v___x_1569_) == 0)
{
lean_object* v_a_1570_; lean_object* v_a_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1591_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
v_a_1571_ = lean_ctor_get(v___x_1569_, 1);
v_isSharedCheck_1591_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1591_ == 0)
{
v___x_1573_ = v___x_1569_;
v_isShared_1574_ = v_isSharedCheck_1591_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_a_1571_);
lean_inc(v_a_1570_);
lean_dec(v___x_1569_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1591_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
lean_object* v_fst_1575_; lean_object* v_snd_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1590_; 
v_fst_1575_ = lean_ctor_get(v_a_1570_, 0);
v_snd_1576_ = lean_ctor_get(v_a_1570_, 1);
v_isSharedCheck_1590_ = !lean_is_exclusive(v_a_1570_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1578_ = v_a_1570_;
v_isShared_1579_ = v_isSharedCheck_1590_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_snd_1576_);
lean_inc(v_fst_1575_);
lean_dec(v_a_1570_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1590_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
size_t v___x_1580_; size_t v___x_1581_; uint8_t v___x_1582_; 
v___x_1580_ = lean_ptr_addr(v_struct_1568_);
v___x_1581_ = lean_ptr_addr(v_fst_1575_);
v___x_1582_ = lean_usize_dec_eq(v___x_1580_, v___x_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; 
lean_inc(v_idx_1567_);
lean_inc(v_typeName_1566_);
lean_del_object(v___x_1578_);
lean_del_object(v___x_1573_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1583_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(v_typeName_1566_, v_idx_1567_, v_fst_1575_, v_snd_1576_, v_a_1380_, v_a_1381_, v_a_1571_);
return v___x_1583_;
}
else
{
lean_object* v___x_1585_; 
lean_dec(v_fst_1575_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 0, v_e_1377_);
v___x_1585_ = v___x_1578_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_e_1377_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v_snd_1576_);
v___x_1585_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
lean_object* v___x_1587_; 
if (v_isShared_1574_ == 0)
{
lean_ctor_set(v___x_1573_, 0, v___x_1585_);
v___x_1587_ = v___x_1573_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v___x_1585_);
lean_ctor_set(v_reuseFailAlloc_1588_, 1, v_a_1571_);
v___x_1587_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
return v___x_1587_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1377_, 3);
return v___x_1569_;
}
}
default: 
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
lean_dec(v_offset_1378_);
lean_dec_ref(v_e_1377_);
v___x_1592_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3);
v___x_1593_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(v___x_1592_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
return v___x_1593_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(lean_object* v_n_1594_, lean_object* v_xs_1595_, lean_object* v_e_1596_, lean_object* v_offset_1597_, lean_object* v_a_1598_, uint8_t v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_){
_start:
{
lean_object* v_key_1602_; lean_object* v___x_1603_; 
lean_inc(v_offset_1597_);
lean_inc_ref(v_e_1596_);
v_key_1602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1602_, 0, v_e_1596_);
lean_ctor_set(v_key_1602_, 1, v_offset_1597_);
v___x_1603_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_a_1598_, v_key_1602_);
if (lean_obj_tag(v___x_1603_) == 1)
{
lean_object* v_val_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
lean_dec_ref_known(v_key_1602_, 2);
lean_dec(v_offset_1597_);
lean_dec_ref(v_e_1596_);
v_val_1604_ = lean_ctor_get(v___x_1603_, 0);
lean_inc(v_val_1604_);
lean_dec_ref_known(v___x_1603_, 1);
v___x_1605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1605_, 0, v_val_1604_);
lean_ctor_set(v___x_1605_, 1, v_a_1598_);
v___x_1606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
lean_ctor_set(v___x_1606_, 1, v_a_1601_);
return v___x_1606_;
}
else
{
lean_dec(v___x_1603_);
switch(lean_ptr_tag(v_e_1596_))
{
case 0:
{
lean_object* v_deBruijnIndex_1607_; uint8_t v___x_1608_; 
v_deBruijnIndex_1607_ = lean_ctor_get(v_e_1596_, 0);
v___x_1608_ = lean_nat_dec_le(v_offset_1597_, v_deBruijnIndex_1607_);
if (v___x_1608_ == 0)
{
lean_object* v___x_1609_; 
lean_dec(v_offset_1597_);
v___x_1609_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1609_;
}
else
{
lean_object* v_size_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; uint8_t v___x_1616_; 
lean_inc(v_deBruijnIndex_1607_);
lean_dec_ref_known(v_e_1596_, 1);
v_size_1610_ = lean_ctor_get(v_xs_1595_, 2);
v___x_1611_ = l_Lean_instInhabitedExpr;
v___x_1612_ = lean_nat_sub(v_deBruijnIndex_1607_, v_offset_1597_);
lean_dec(v_offset_1597_);
lean_dec(v_deBruijnIndex_1607_);
v___x_1613_ = lean_nat_sub(v_n_1594_, v___x_1612_);
lean_dec(v___x_1612_);
v___x_1614_ = lean_unsigned_to_nat(1u);
v___x_1615_ = lean_nat_sub(v___x_1613_, v___x_1614_);
lean_dec(v___x_1613_);
v___x_1616_ = lean_nat_dec_lt(v___x_1615_, v_size_1610_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; lean_object* v___x_1618_; 
lean_dec(v___x_1615_);
v___x_1617_ = l_outOfBounds___redArg(v___x_1611_);
v___x_1618_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v___x_1617_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1618_;
}
else
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1611_, v_xs_1595_, v___x_1615_);
lean_dec(v___x_1615_);
v___x_1620_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v___x_1619_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1620_;
}
}
}
case 9:
{
lean_object* v___x_1621_; 
lean_dec(v_offset_1597_);
v___x_1621_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1621_;
}
case 2:
{
lean_object* v___x_1622_; 
lean_dec(v_offset_1597_);
v___x_1622_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1622_;
}
case 1:
{
lean_object* v___x_1623_; 
lean_dec(v_offset_1597_);
v___x_1623_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1623_;
}
case 4:
{
lean_object* v___x_1624_; 
lean_dec(v_offset_1597_);
v___x_1624_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1624_;
}
case 3:
{
lean_object* v___x_1625_; 
lean_dec(v_offset_1597_);
v___x_1625_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1625_;
}
default: 
{
lean_object* v___x_1626_; uint8_t v___x_1627_; 
v___x_1626_ = l_Lean_Expr_looseBVarRange(v_e_1596_);
v___x_1627_ = lean_nat_dec_le(v___x_1626_, v_offset_1597_);
lean_dec(v___x_1626_);
if (v___x_1627_ == 0)
{
switch(lean_ptr_tag(v_e_1596_))
{
case 9:
{
lean_object* v___x_1628_; 
lean_dec(v_offset_1597_);
v___x_1628_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1628_;
}
case 2:
{
lean_object* v___x_1629_; 
lean_dec(v_offset_1597_);
v___x_1629_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1629_;
}
case 0:
{
lean_object* v___x_1630_; 
lean_dec(v_offset_1597_);
v___x_1630_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1630_;
}
case 1:
{
lean_object* v___x_1631_; 
lean_dec(v_offset_1597_);
v___x_1631_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1631_;
}
case 4:
{
lean_object* v___x_1632_; 
lean_dec(v_offset_1597_);
v___x_1632_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1632_;
}
case 3:
{
lean_object* v___x_1633_; 
lean_dec(v_offset_1597_);
v___x_1633_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1633_;
}
default: 
{
lean_object* v___x_1634_; 
v___x_1634_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(v_n_1594_, v_xs_1595_, v_e_1596_, v_offset_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
if (lean_ptr_tag(v___x_1634_) == 0)
{
lean_object* v_a_1635_; lean_object* v_a_1636_; lean_object* v_fst_1637_; lean_object* v_snd_1638_; lean_object* v___x_1639_; 
v_a_1635_ = lean_ctor_get(v___x_1634_, 0);
lean_inc(v_a_1635_);
v_a_1636_ = lean_ctor_get(v___x_1634_, 1);
lean_inc(v_a_1636_);
lean_dec_ref_known(v___x_1634_, 2);
v_fst_1637_ = lean_ctor_get(v_a_1635_, 0);
lean_inc(v_fst_1637_);
v_snd_1638_ = lean_ctor_get(v_a_1635_, 1);
lean_inc(v_snd_1638_);
lean_dec(v_a_1635_);
v___x_1639_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_fst_1637_, v_snd_1638_, v_a_1599_, v_a_1600_, v_a_1636_);
return v___x_1639_;
}
else
{
lean_dec_ref_known(v_key_1602_, 2);
return v___x_1634_;
}
}
}
}
else
{
lean_object* v___x_1640_; 
lean_dec(v_offset_1597_);
v___x_1640_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1602_, v_e_1596_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
return v___x_1640_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0___boxed(lean_object* v_n_1641_, lean_object* v_xs_1642_, lean_object* v_e_1643_, lean_object* v_offset_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_){
_start:
{
uint8_t v_a_boxed_1649_; lean_object* v_res_1650_; 
v_a_boxed_1649_ = lean_unbox(v_a_1646_);
v_res_1650_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0(v_n_1641_, v_xs_1642_, v_e_1643_, v_offset_1644_, v_a_1645_, v_a_boxed_1649_, v_a_1647_, v_a_1648_);
lean_dec_ref(v_a_1647_);
lean_dec_ref(v_xs_1642_);
lean_dec(v_n_1641_);
return v_res_1650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___boxed(lean_object* v_n_1651_, lean_object* v_xs_1652_, lean_object* v_e_1653_, lean_object* v_offset_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_){
_start:
{
uint8_t v_a_boxed_1659_; lean_object* v_res_1660_; 
v_a_boxed_1659_ = lean_unbox(v_a_1656_);
v_res_1660_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(v_n_1651_, v_xs_1652_, v_e_1653_, v_offset_1654_, v_a_1655_, v_a_boxed_1659_, v_a_1657_, v_a_1658_);
lean_dec_ref(v_a_1657_);
lean_dec_ref(v_xs_1652_);
lean_dec(v_n_1651_);
return v_res_1660_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1661_ = lean_box(0);
v___x_1662_ = lean_unsigned_to_nat(16u);
v___x_1663_ = lean_mk_array(v___x_1662_, v___x_1661_);
return v___x_1663_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1664_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0);
v___x_1665_ = lean_unsigned_to_nat(0u);
v___x_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
lean_ctor_set(v___x_1666_, 1, v___x_1664_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0(lean_object* v_e_1667_, lean_object* v_size_1668_, lean_object* v___x_1669_, lean_object* v_xs_1670_, uint8_t v_debug_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
lean_object* v___x_1674_; 
v___x_1674_ = lean_unsigned_to_nat(0u);
switch(lean_ptr_tag(v_e_1667_))
{
case 0:
{
lean_object* v_deBruijnIndex_1675_; uint8_t v___x_1676_; 
v_deBruijnIndex_1675_ = lean_ctor_get(v_e_1667_, 0);
v___x_1676_ = lean_nat_dec_le(v___x_1674_, v_deBruijnIndex_1675_);
if (v___x_1676_ == 0)
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1677_, 0, v_e_1667_);
lean_ctor_set(v___x_1677_, 1, v___y_1673_);
return v___x_1677_;
}
else
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; uint8_t v___x_1681_; 
lean_inc(v_deBruijnIndex_1675_);
lean_dec_ref_known(v_e_1667_, 1);
v___x_1678_ = lean_nat_sub(v_size_1668_, v_deBruijnIndex_1675_);
lean_dec(v_deBruijnIndex_1675_);
v___x_1679_ = lean_unsigned_to_nat(1u);
v___x_1680_ = lean_nat_sub(v___x_1678_, v___x_1679_);
lean_dec(v___x_1678_);
v___x_1681_ = lean_nat_dec_lt(v___x_1680_, v_size_1668_);
if (v___x_1681_ == 0)
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
lean_dec(v___x_1680_);
v___x_1682_ = l_outOfBounds___redArg(v___x_1669_);
v___x_1683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1682_);
lean_ctor_set(v___x_1683_, 1, v___y_1673_);
return v___x_1683_;
}
else
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1684_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1669_, v_xs_1670_, v___x_1680_);
lean_dec(v___x_1680_);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
lean_ctor_set(v___x_1685_, 1, v___y_1673_);
return v___x_1685_;
}
}
}
case 9:
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1686_, 0, v_e_1667_);
lean_ctor_set(v___x_1686_, 1, v___y_1673_);
return v___x_1686_;
}
case 2:
{
lean_object* v___x_1687_; 
v___x_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1687_, 0, v_e_1667_);
lean_ctor_set(v___x_1687_, 1, v___y_1673_);
return v___x_1687_;
}
case 1:
{
lean_object* v___x_1688_; 
v___x_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1688_, 0, v_e_1667_);
lean_ctor_set(v___x_1688_, 1, v___y_1673_);
return v___x_1688_;
}
case 4:
{
lean_object* v___x_1689_; 
v___x_1689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1689_, 0, v_e_1667_);
lean_ctor_set(v___x_1689_, 1, v___y_1673_);
return v___x_1689_;
}
case 3:
{
lean_object* v___x_1690_; 
v___x_1690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1690_, 0, v_e_1667_);
lean_ctor_set(v___x_1690_, 1, v___y_1673_);
return v___x_1690_;
}
default: 
{
lean_object* v___x_1691_; uint8_t v___x_1692_; 
v___x_1691_ = l_Lean_Expr_looseBVarRange(v_e_1667_);
v___x_1692_ = lean_nat_dec_le(v___x_1691_, v___x_1674_);
lean_dec(v___x_1691_);
if (v___x_1692_ == 0)
{
switch(lean_ptr_tag(v_e_1667_))
{
case 9:
{
lean_object* v___x_1693_; 
v___x_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1693_, 0, v_e_1667_);
lean_ctor_set(v___x_1693_, 1, v___y_1673_);
return v___x_1693_;
}
case 2:
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1694_, 0, v_e_1667_);
lean_ctor_set(v___x_1694_, 1, v___y_1673_);
return v___x_1694_;
}
case 0:
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1695_, 0, v_e_1667_);
lean_ctor_set(v___x_1695_, 1, v___y_1673_);
return v___x_1695_;
}
case 1:
{
lean_object* v___x_1696_; 
v___x_1696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1696_, 0, v_e_1667_);
lean_ctor_set(v___x_1696_, 1, v___y_1673_);
return v___x_1696_;
}
case 4:
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v_e_1667_);
lean_ctor_set(v___x_1697_, 1, v___y_1673_);
return v___x_1697_;
}
case 3:
{
lean_object* v___x_1698_; 
v___x_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1698_, 0, v_e_1667_);
lean_ctor_set(v___x_1698_, 1, v___y_1673_);
return v___x_1698_;
}
default: 
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__1);
v___x_1700_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0(v_size_1668_, v_xs_1670_, v_e_1667_, v___x_1674_, v___x_1699_, v_debug_1671_, v___y_1672_, v___y_1673_);
if (lean_ptr_tag(v___x_1700_) == 0)
{
lean_object* v_a_1701_; lean_object* v_a_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1710_; 
v_a_1701_ = lean_ctor_get(v___x_1700_, 0);
v_a_1702_ = lean_ctor_get(v___x_1700_, 1);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1704_ = v___x_1700_;
v_isShared_1705_ = v_isSharedCheck_1710_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_a_1702_);
lean_inc(v_a_1701_);
lean_dec(v___x_1700_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1710_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v_fst_1706_; lean_object* v___x_1708_; 
v_fst_1706_ = lean_ctor_get(v_a_1701_, 0);
lean_inc(v_fst_1706_);
lean_dec(v_a_1701_);
if (v_isShared_1705_ == 0)
{
lean_ctor_set(v___x_1704_, 0, v_fst_1706_);
v___x_1708_ = v___x_1704_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_fst_1706_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v_a_1702_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
else
{
lean_object* v_a_1711_; lean_object* v_a_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1719_; 
v_a_1711_ = lean_ctor_get(v___x_1700_, 0);
v_a_1712_ = lean_ctor_get(v___x_1700_, 1);
v_isSharedCheck_1719_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1714_ = v___x_1700_;
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_a_1712_);
lean_inc(v_a_1711_);
lean_dec(v___x_1700_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1715_ == 0)
{
v___x_1717_ = v___x_1714_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_a_1711_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v_a_1712_);
v___x_1717_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
return v___x_1717_;
}
}
}
}
}
}
else
{
lean_object* v___x_1720_; 
v___x_1720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1720_, 0, v_e_1667_);
lean_ctor_set(v___x_1720_, 1, v___y_1673_);
return v___x_1720_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___boxed(lean_object* v_e_1721_, lean_object* v_size_1722_, lean_object* v___x_1723_, lean_object* v_xs_1724_, lean_object* v_debug_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
uint8_t v_debug_boxed_1728_; lean_object* v_res_1729_; 
v_debug_boxed_1728_ = lean_unbox(v_debug_1725_);
v_res_1729_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0(v_e_1721_, v_size_1722_, v___x_1723_, v_xs_1724_, v_debug_boxed_1728_, v___y_1726_, v___y_1727_);
lean_dec_ref(v___y_1726_);
lean_dec_ref(v_xs_1724_);
lean_dec_ref(v___x_1723_);
lean_dec(v_size_1722_);
return v_res_1729_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2(void){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1732_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2));
v___x_1733_ = lean_unsigned_to_nat(16u);
v___x_1734_ = lean_unsigned_to_nat(62u);
v___x_1735_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__1));
v___x_1736_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__0));
v___x_1737_ = l_mkPanicMessageWithDecl(v___x_1736_, v___x_1735_, v___x_1734_, v___x_1733_, v___x_1732_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(lean_object* v_xs_1738_, lean_object* v_e_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_){
_start:
{
lean_object* v_size_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; uint8_t v_debug_1750_; lean_object* v___x_1751_; lean_object* v___f_1752_; lean_object* v___x_1753_; lean_object* v_env_1754_; uint8_t v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v_size_1747_ = lean_ctor_get(v_xs_1738_, 2);
lean_inc(v_size_1747_);
v___x_1748_ = l_Lean_instInhabitedExpr;
v___x_1749_ = lean_st_ref_get(v_a_1741_);
v_debug_1750_ = lean_ctor_get_uint8(v___x_1749_, sizeof(void*)*13);
lean_dec(v___x_1749_);
v___x_1751_ = lean_box(v_debug_1750_);
v___f_1752_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___boxed), 7, 5);
lean_closure_set(v___f_1752_, 0, v_e_1739_);
lean_closure_set(v___f_1752_, 1, v_size_1747_);
lean_closure_set(v___f_1752_, 2, v___x_1748_);
lean_closure_set(v___f_1752_, 3, v_xs_1738_);
lean_closure_set(v___f_1752_, 4, v___x_1751_);
v___x_1753_ = lean_st_ref_get(v_a_1745_);
v_env_1754_ = lean_ctor_get(v___x_1753_, 0);
lean_inc_ref(v_env_1754_);
lean_dec(v___x_1753_);
v___x_1755_ = 0;
v___x_1756_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1756_, 0, v_env_1754_);
lean_ctor_set_uint8(v___x_1756_, sizeof(void*)*1, v___x_1755_);
lean_ctor_set_uint8(v___x_1756_, sizeof(void*)*1 + 1, v___x_1755_);
v___x_1757_ = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_1752_, v___x_1756_, v_a_1741_);
if (lean_ptr_tag(v___x_1757_) == 0)
{
lean_object* v_a_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1768_; 
v_a_1758_ = lean_ctor_get(v___x_1757_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1757_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1760_ = v___x_1757_;
v_isShared_1761_ = v_isSharedCheck_1768_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_a_1758_);
lean_dec(v___x_1757_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1768_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
if (lean_obj_tag(v_a_1758_) == 0)
{
lean_object* v___x_1762_; lean_object* v___x_1763_; 
lean_dec_ref_known(v_a_1758_, 1);
lean_del_object(v___x_1760_);
v___x_1762_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2);
v___x_1763_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v___x_1762_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_);
return v___x_1763_;
}
else
{
lean_object* v_a_1764_; lean_object* v___x_1766_; 
v_a_1764_ = lean_ctor_get(v_a_1758_, 0);
lean_inc(v_a_1764_);
lean_dec_ref_known(v_a_1758_, 1);
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 0, v_a_1764_);
v___x_1766_ = v___x_1760_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_a_1764_);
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
else
{
lean_object* v_a_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1776_; 
v_a_1769_ = lean_ctor_get(v___x_1757_, 0);
v_isSharedCheck_1776_ = !lean_is_exclusive(v___x_1757_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1771_ = v___x_1757_;
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_a_1769_);
lean_dec(v___x_1757_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1774_; 
if (v_isShared_1772_ == 0)
{
v___x_1774_ = v___x_1771_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v_a_1769_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___boxed(lean_object* v_xs_1777_, lean_object* v_e_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(v_xs_1777_, v_e_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_);
lean_dec(v_a_1784_);
lean_dec_ref(v_a_1783_);
lean_dec(v_a_1782_);
lean_dec_ref(v_a_1781_);
lean_dec(v_a_1780_);
lean_dec_ref(v_a_1779_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv(lean_object* v_xs_1787_, lean_object* v_e_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_){
_start:
{
lean_object* v___x_1797_; 
v___x_1797_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(v_xs_1787_, v_e_1788_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_);
return v___x_1797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___boxed(lean_object* v_xs_1798_, lean_object* v_e_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
lean_object* v_res_1808_; 
v_res_1808_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv(v_xs_1798_, v_e_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
lean_dec(v_a_1806_);
lean_dec_ref(v_a_1805_);
lean_dec(v_a_1804_);
lean_dec_ref(v_a_1803_);
lean_dec(v_a_1802_);
lean_dec_ref(v_a_1801_);
lean_dec(v_a_1800_);
return v_res_1808_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1809_, lean_object* v_m_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v___x_1812_; 
v___x_1812_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_m_1810_, v_a_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1813_, lean_object* v_m_1814_, lean_object* v_a_1815_){
_start:
{
lean_object* v_res_1816_; 
v_res_1816_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2(v_00_u03b2_1813_, v_m_1814_, v_a_1815_);
lean_dec_ref(v_a_1815_);
lean_dec_ref(v_m_1814_);
return v_res_1816_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10(lean_object* v_00_u03b2_1817_, lean_object* v_a_1818_, lean_object* v_x_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___redArg(v_a_1818_, v_x_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10___boxed(lean_object* v_00_u03b2_1821_, lean_object* v_a_1822_, lean_object* v_x_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2_spec__10(v_00_u03b2_1821_, v_a_1822_, v_x_1823_);
lean_dec(v_x_1823_);
lean_dec_ref(v_a_1822_);
return v_res_1824_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = l_instMonadEIO___redArg();
return v___x_1825_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(lean_object* v_msg_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v_toApplicative_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1905_; 
v___x_1839_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__0);
v___x_1840_ = l_StateRefT_x27_instMonad___redArg(v___x_1839_);
v_toApplicative_1841_ = lean_ctor_get(v___x_1840_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1840_);
if (v_isSharedCheck_1905_ == 0)
{
lean_object* v_unused_1906_; 
v_unused_1906_ = lean_ctor_get(v___x_1840_, 1);
lean_dec(v_unused_1906_);
v___x_1843_ = v___x_1840_;
v_isShared_1844_ = v_isSharedCheck_1905_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_toApplicative_1841_);
lean_dec(v___x_1840_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1905_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v_toFunctor_1845_; lean_object* v_toSeq_1846_; lean_object* v_toSeqLeft_1847_; lean_object* v_toSeqRight_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1903_; 
v_toFunctor_1845_ = lean_ctor_get(v_toApplicative_1841_, 0);
v_toSeq_1846_ = lean_ctor_get(v_toApplicative_1841_, 2);
v_toSeqLeft_1847_ = lean_ctor_get(v_toApplicative_1841_, 3);
v_toSeqRight_1848_ = lean_ctor_get(v_toApplicative_1841_, 4);
v_isSharedCheck_1903_ = !lean_is_exclusive(v_toApplicative_1841_);
if (v_isSharedCheck_1903_ == 0)
{
lean_object* v_unused_1904_; 
v_unused_1904_ = lean_ctor_get(v_toApplicative_1841_, 1);
lean_dec(v_unused_1904_);
v___x_1850_ = v_toApplicative_1841_;
v_isShared_1851_ = v_isSharedCheck_1903_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_toSeqRight_1848_);
lean_inc(v_toSeqLeft_1847_);
lean_inc(v_toSeq_1846_);
lean_inc(v_toFunctor_1845_);
lean_dec(v_toApplicative_1841_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1903_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___f_1852_; lean_object* v___f_1853_; lean_object* v___f_1854_; lean_object* v___f_1855_; lean_object* v___x_1856_; lean_object* v___f_1857_; lean_object* v___f_1858_; lean_object* v___f_1859_; lean_object* v___x_1861_; 
v___f_1852_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__1));
v___f_1853_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1845_);
v___f_1854_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1854_, 0, v_toFunctor_1845_);
v___f_1855_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1855_, 0, v_toFunctor_1845_);
v___x_1856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1856_, 0, v___f_1854_);
lean_ctor_set(v___x_1856_, 1, v___f_1855_);
v___f_1857_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1857_, 0, v_toSeqRight_1848_);
v___f_1858_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1858_, 0, v_toSeqLeft_1847_);
v___f_1859_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1859_, 0, v_toSeq_1846_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 4, v___f_1857_);
lean_ctor_set(v___x_1850_, 3, v___f_1858_);
lean_ctor_set(v___x_1850_, 2, v___f_1859_);
lean_ctor_set(v___x_1850_, 1, v___f_1852_);
lean_ctor_set(v___x_1850_, 0, v___x_1856_);
v___x_1861_ = v___x_1850_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v___x_1856_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v___f_1852_);
lean_ctor_set(v_reuseFailAlloc_1902_, 2, v___f_1859_);
lean_ctor_set(v_reuseFailAlloc_1902_, 3, v___f_1858_);
lean_ctor_set(v_reuseFailAlloc_1902_, 4, v___f_1857_);
v___x_1861_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1863_; 
if (v_isShared_1844_ == 0)
{
lean_ctor_set(v___x_1843_, 1, v___f_1853_);
lean_ctor_set(v___x_1843_, 0, v___x_1861_);
v___x_1863_ = v___x_1843_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v___x_1861_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v___f_1853_);
v___x_1863_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
lean_object* v___x_1864_; lean_object* v_toApplicative_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1899_; 
v___x_1864_ = l_StateRefT_x27_instMonad___redArg(v___x_1863_);
v_toApplicative_1865_ = lean_ctor_get(v___x_1864_, 0);
v_isSharedCheck_1899_ = !lean_is_exclusive(v___x_1864_);
if (v_isSharedCheck_1899_ == 0)
{
lean_object* v_unused_1900_; 
v_unused_1900_ = lean_ctor_get(v___x_1864_, 1);
lean_dec(v_unused_1900_);
v___x_1867_ = v___x_1864_;
v_isShared_1868_ = v_isSharedCheck_1899_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_toApplicative_1865_);
lean_dec(v___x_1864_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1899_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v_toFunctor_1869_; lean_object* v_toSeq_1870_; lean_object* v_toSeqLeft_1871_; lean_object* v_toSeqRight_1872_; lean_object* v___x_1874_; uint8_t v_isShared_1875_; uint8_t v_isSharedCheck_1897_; 
v_toFunctor_1869_ = lean_ctor_get(v_toApplicative_1865_, 0);
v_toSeq_1870_ = lean_ctor_get(v_toApplicative_1865_, 2);
v_toSeqLeft_1871_ = lean_ctor_get(v_toApplicative_1865_, 3);
v_toSeqRight_1872_ = lean_ctor_get(v_toApplicative_1865_, 4);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_toApplicative_1865_);
if (v_isSharedCheck_1897_ == 0)
{
lean_object* v_unused_1898_; 
v_unused_1898_ = lean_ctor_get(v_toApplicative_1865_, 1);
lean_dec(v_unused_1898_);
v___x_1874_ = v_toApplicative_1865_;
v_isShared_1875_ = v_isSharedCheck_1897_;
goto v_resetjp_1873_;
}
else
{
lean_inc(v_toSeqRight_1872_);
lean_inc(v_toSeqLeft_1871_);
lean_inc(v_toSeq_1870_);
lean_inc(v_toFunctor_1869_);
lean_dec(v_toApplicative_1865_);
v___x_1874_ = lean_box(0);
v_isShared_1875_ = v_isSharedCheck_1897_;
goto v_resetjp_1873_;
}
v_resetjp_1873_:
{
lean_object* v___f_1876_; lean_object* v___f_1877_; lean_object* v___f_1878_; lean_object* v___f_1879_; lean_object* v___x_1880_; lean_object* v___f_1881_; lean_object* v___f_1882_; lean_object* v___f_1883_; lean_object* v___x_1885_; 
v___f_1876_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__3));
v___f_1877_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1869_);
v___f_1878_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1878_, 0, v_toFunctor_1869_);
v___f_1879_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1879_, 0, v_toFunctor_1869_);
v___x_1880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___f_1878_);
lean_ctor_set(v___x_1880_, 1, v___f_1879_);
v___f_1881_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1881_, 0, v_toSeqRight_1872_);
v___f_1882_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1882_, 0, v_toSeqLeft_1871_);
v___f_1883_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1883_, 0, v_toSeq_1870_);
if (v_isShared_1875_ == 0)
{
lean_ctor_set(v___x_1874_, 4, v___f_1881_);
lean_ctor_set(v___x_1874_, 3, v___f_1882_);
lean_ctor_set(v___x_1874_, 2, v___f_1883_);
lean_ctor_set(v___x_1874_, 1, v___f_1876_);
lean_ctor_set(v___x_1874_, 0, v___x_1880_);
v___x_1885_ = v___x_1874_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v___x_1880_);
lean_ctor_set(v_reuseFailAlloc_1896_, 1, v___f_1876_);
lean_ctor_set(v_reuseFailAlloc_1896_, 2, v___f_1883_);
lean_ctor_set(v_reuseFailAlloc_1896_, 3, v___f_1882_);
lean_ctor_set(v_reuseFailAlloc_1896_, 4, v___f_1881_);
v___x_1885_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
lean_object* v___x_1887_; 
if (v_isShared_1868_ == 0)
{
lean_ctor_set(v___x_1867_, 1, v___f_1877_);
lean_ctor_set(v___x_1867_, 0, v___x_1885_);
v___x_1887_ = v___x_1867_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v___x_1885_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v___f_1877_);
v___x_1887_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_12147__overap_1893_; lean_object* v___x_1894_; 
v___x_1888_ = l_StateRefT_x27_instMonad___redArg(v___x_1887_);
v___x_1889_ = l_ReaderT_instMonad___redArg(v___x_1888_);
v___x_1890_ = l_StateRefT_x27_instMonad___redArg(v___x_1889_);
v___x_1891_ = l_Lean_instInhabitedExpr;
v___x_1892_ = l_instInhabitedOfMonad___redArg(v___x_1890_, v___x_1891_);
v___x_12147__overap_1893_ = lean_panic_fn_borrowed(v___x_1892_, v_msg_1830_);
lean_dec(v___x_1892_);
lean_inc(v___y_1837_);
lean_inc_ref(v___y_1836_);
lean_inc(v___y_1835_);
lean_inc_ref(v___y_1834_);
lean_inc(v___y_1833_);
lean_inc_ref(v___y_1832_);
lean_inc(v___y_1831_);
v___x_1894_ = lean_apply_8(v___x_12147__overap_1893_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, lean_box(0));
return v___x_1894_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0___boxed(lean_object* v_msg_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v_msg_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
return v_res_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(lean_object* v_f_1917_, lean_object* v_a_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v___y_1927_; lean_object* v___x_1930_; uint8_t v_debug_1931_; 
v___x_1930_ = lean_st_ref_get(v___y_1920_);
v_debug_1931_ = lean_ctor_get_uint8(v___x_1930_, sizeof(void*)*13);
lean_dec(v___x_1930_);
if (v_debug_1931_ == 0)
{
v___y_1927_ = v___y_1920_;
goto v___jp_1926_;
}
else
{
lean_object* v___x_1932_; 
v___x_1932_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_1917_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_);
if (lean_ptr_tag(v___x_1932_) == 0)
{
lean_object* v___x_1933_; 
lean_dec_ref_known(v___x_1932_, 1);
v___x_1933_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_);
if (lean_ptr_tag(v___x_1933_) == 0)
{
lean_dec_ref_known(v___x_1933_, 1);
v___y_1927_ = v___y_1920_;
goto v___jp_1926_;
}
else
{
lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1941_; 
lean_dec_ref(v_a_1918_);
lean_dec_ref(v_f_1917_);
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1936_ = v___x_1933_;
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v___x_1933_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1939_; 
if (v_isShared_1937_ == 0)
{
v___x_1939_ = v___x_1936_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_a_1934_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
}
}
else
{
lean_object* v_a_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1949_; 
lean_dec_ref(v_a_1918_);
lean_dec_ref(v_f_1917_);
v_a_1942_ = lean_ctor_get(v___x_1932_, 0);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1932_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1944_ = v___x_1932_;
v_isShared_1945_ = v_isSharedCheck_1949_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_a_1942_);
lean_dec(v___x_1932_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1949_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
lean_object* v___x_1947_; 
if (v_isShared_1945_ == 0)
{
v___x_1947_ = v___x_1944_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v_a_1942_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
return v___x_1947_;
}
}
}
}
v___jp_1926_:
{
lean_object* v___x_1928_; lean_object* v___x_1929_; 
v___x_1928_ = l_Lean_Expr_app___override(v_f_1917_, v_a_1918_);
v___x_1929_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1928_, v___y_1927_);
return v___x_1929_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg___boxed(lean_object* v_f_1950_, lean_object* v_a_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
lean_object* v_res_1959_; 
v_res_1959_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v_f_1950_, v_a_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_);
lean_dec(v___y_1957_);
lean_dec_ref(v___y_1956_);
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
return v_res_1959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1(lean_object* v_f_1960_, lean_object* v_a_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v_f_1960_, v_a_1961_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___boxed(lean_object* v_f_1971_, lean_object* v_a_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1(v_f_1971_, v_a_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
lean_dec(v___y_1979_);
lean_dec_ref(v___y_1978_);
lean_dec(v___y_1977_);
lean_dec_ref(v___y_1976_);
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v___y_1973_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(lean_object* v_d_1982_, lean_object* v_e_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_){
_start:
{
lean_object* v___y_1992_; lean_object* v___x_1995_; uint8_t v_debug_1996_; 
v___x_1995_ = lean_st_ref_get(v___y_1985_);
v_debug_1996_ = lean_ctor_get_uint8(v___x_1995_, sizeof(void*)*13);
lean_dec(v___x_1995_);
if (v_debug_1996_ == 0)
{
v___y_1992_ = v___y_1985_;
goto v___jp_1991_;
}
else
{
lean_object* v___x_1997_; 
v___x_1997_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_e_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_);
if (lean_ptr_tag(v___x_1997_) == 0)
{
lean_dec_ref_known(v___x_1997_, 1);
v___y_1992_ = v___y_1985_;
goto v___jp_1991_;
}
else
{
lean_object* v_a_1998_; lean_object* v___x_2000_; uint8_t v_isShared_2001_; uint8_t v_isSharedCheck_2005_; 
lean_dec_ref(v_e_1983_);
lean_dec(v_d_1982_);
v_a_1998_ = lean_ctor_get(v___x_1997_, 0);
v_isSharedCheck_2005_ = !lean_is_exclusive(v___x_1997_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_2000_ = v___x_1997_;
v_isShared_2001_ = v_isSharedCheck_2005_;
goto v_resetjp_1999_;
}
else
{
lean_inc(v_a_1998_);
lean_dec(v___x_1997_);
v___x_2000_ = lean_box(0);
v_isShared_2001_ = v_isSharedCheck_2005_;
goto v_resetjp_1999_;
}
v_resetjp_1999_:
{
lean_object* v___x_2003_; 
if (v_isShared_2001_ == 0)
{
v___x_2003_ = v___x_2000_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v_a_1998_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
}
}
v___jp_1991_:
{
lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1993_ = l_Lean_Expr_mdata___override(v_d_1982_, v_e_1983_);
v___x_1994_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1993_, v___y_1992_);
return v___x_1994_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg___boxed(lean_object* v_d_2006_, lean_object* v_e_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_){
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(v_d_2006_, v_e_2007_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_);
lean_dec(v___y_2013_);
lean_dec_ref(v___y_2012_);
lean_dec(v___y_2011_);
lean_dec_ref(v___y_2010_);
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2(lean_object* v_d_2016_, lean_object* v_e_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v___x_2026_; 
v___x_2026_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(v_d_2016_, v_e_2017_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
return v___x_2026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___boxed(lean_object* v_d_2027_, lean_object* v_e_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
lean_object* v_res_2037_; 
v_res_2037_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2(v_d_2027_, v_e_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec_ref(v___y_2030_);
lean_dec(v___y_2029_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(lean_object* v_structName_2038_, lean_object* v_idx_2039_, lean_object* v_struct_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
lean_object* v___y_2049_; lean_object* v___x_2052_; uint8_t v_debug_2053_; 
v___x_2052_ = lean_st_ref_get(v___y_2042_);
v_debug_2053_ = lean_ctor_get_uint8(v___x_2052_, sizeof(void*)*13);
lean_dec(v___x_2052_);
if (v_debug_2053_ == 0)
{
v___y_2049_ = v___y_2042_;
goto v___jp_2048_;
}
else
{
lean_object* v___x_2054_; 
v___x_2054_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_struct_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
if (lean_ptr_tag(v___x_2054_) == 0)
{
lean_dec_ref_known(v___x_2054_, 1);
v___y_2049_ = v___y_2042_;
goto v___jp_2048_;
}
else
{
lean_object* v_a_2055_; lean_object* v___x_2057_; uint8_t v_isShared_2058_; uint8_t v_isSharedCheck_2062_; 
lean_dec_ref(v_struct_2040_);
lean_dec(v_idx_2039_);
lean_dec(v_structName_2038_);
v_a_2055_ = lean_ctor_get(v___x_2054_, 0);
v_isSharedCheck_2062_ = !lean_is_exclusive(v___x_2054_);
if (v_isSharedCheck_2062_ == 0)
{
v___x_2057_ = v___x_2054_;
v_isShared_2058_ = v_isSharedCheck_2062_;
goto v_resetjp_2056_;
}
else
{
lean_inc(v_a_2055_);
lean_dec(v___x_2054_);
v___x_2057_ = lean_box(0);
v_isShared_2058_ = v_isSharedCheck_2062_;
goto v_resetjp_2056_;
}
v_resetjp_2056_:
{
lean_object* v___x_2060_; 
if (v_isShared_2058_ == 0)
{
v___x_2060_ = v___x_2057_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_a_2055_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
}
}
v___jp_2048_:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; 
v___x_2050_ = l_Lean_Expr_proj___override(v_structName_2038_, v_idx_2039_, v_struct_2040_);
v___x_2051_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2050_, v___y_2049_);
return v___x_2051_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg___boxed(lean_object* v_structName_2063_, lean_object* v_idx_2064_, lean_object* v_struct_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(v_structName_2063_, v_idx_2064_, v_struct_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3(lean_object* v_structName_2074_, lean_object* v_idx_2075_, lean_object* v_struct_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(v_structName_2074_, v_idx_2075_, v_struct_2076_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
return v___x_2085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___boxed(lean_object* v_structName_2086_, lean_object* v_idx_2087_, lean_object* v_struct_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_){
_start:
{
lean_object* v_res_2097_; 
v_res_2097_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3(v_structName_2086_, v_idx_2087_, v_struct_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_);
lean_dec(v___y_2095_);
lean_dec_ref(v___y_2094_);
lean_dec(v___y_2093_);
lean_dec_ref(v___y_2092_);
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(lean_object* v_msgData_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v___x_2104_; lean_object* v_env_2105_; uint8_t v___x_2106_; lean_object* v_env_2107_; lean_object* v___x_2108_; lean_object* v_toCold_2109_; lean_object* v_mctx_2110_; lean_object* v_lctx_2111_; lean_object* v_options_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2104_ = lean_st_ref_get(v___y_2102_);
v_env_2105_ = lean_ctor_get(v___x_2104_, 0);
lean_inc_ref(v_env_2105_);
lean_dec(v___x_2104_);
v___x_2106_ = 0;
v_env_2107_ = l_Lean_Environment_setRecordingDeps(v_env_2105_, v___x_2106_);
v___x_2108_ = lean_st_ref_get(v___y_2100_);
v_toCold_2109_ = lean_ctor_get(v___y_2101_, 0);
v_mctx_2110_ = lean_ctor_get(v___x_2108_, 0);
lean_inc_ref(v_mctx_2110_);
lean_dec(v___x_2108_);
v_lctx_2111_ = lean_ctor_get(v___y_2099_, 2);
v_options_2112_ = lean_ctor_get(v_toCold_2109_, 2);
lean_inc_ref(v_options_2112_);
lean_inc_ref(v_lctx_2111_);
v___x_2113_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2113_, 0, v_env_2107_);
lean_ctor_set(v___x_2113_, 1, v_mctx_2110_);
lean_ctor_set(v___x_2113_, 2, v_lctx_2111_);
lean_ctor_set(v___x_2113_, 3, v_options_2112_);
v___x_2114_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2113_);
lean_ctor_set(v___x_2114_, 1, v_msgData_2098_);
v___x_2115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2115_, 0, v___x_2114_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5___boxed(lean_object* v_msgData_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
lean_object* v_res_2122_; 
v_res_2122_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(v_msgData_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_);
lean_dec(v___y_2120_);
lean_dec_ref(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec_ref(v___y_2117_);
return v_res_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(lean_object* v_msg_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_){
_start:
{
lean_object* v_ref_2129_; lean_object* v___x_2130_; lean_object* v_a_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2139_; 
v_ref_2129_ = lean_ctor_get(v___y_2126_, 2);
v___x_2130_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(v_msg_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v_a_2131_ = lean_ctor_get(v___x_2130_, 0);
v_isSharedCheck_2139_ = !lean_is_exclusive(v___x_2130_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2133_ = v___x_2130_;
v_isShared_2134_ = v_isSharedCheck_2139_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_a_2131_);
lean_dec(v___x_2130_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2139_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v___x_2135_; lean_object* v___x_2137_; 
lean_inc(v_ref_2129_);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v_ref_2129_);
lean_ctor_set(v___x_2135_, 1, v_a_2131_);
if (v_isShared_2134_ == 0)
{
lean_ctor_set_tag(v___x_2133_, 1);
lean_ctor_set(v___x_2133_, 0, v___x_2135_);
v___x_2137_ = v___x_2133_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v___x_2135_);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg___boxed(lean_object* v_msg_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_){
_start:
{
lean_object* v_res_2146_; 
v_res_2146_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(v_msg_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_);
lean_dec(v___y_2144_);
lean_dec_ref(v___y_2143_);
lean_dec(v___y_2142_);
lean_dec_ref(v___y_2141_);
return v_res_2146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(lean_object* v_a_2147_, lean_object* v_x_2148_){
_start:
{
if (!lean_is_scalar(v_x_2148_))
{
lean_object* v_key_2150_; lean_object* v_value_2151_; lean_object* v_tail_2152_; lean_object* v_fst_2153_; lean_object* v_snd_2154_; lean_object* v_fst_2155_; lean_object* v_snd_2156_; size_t v___x_2157_; size_t v___x_2158_; uint8_t v___x_2159_; 
v_key_2150_ = lean_ctor_get(v_x_2148_, 0);
v_value_2151_ = lean_ctor_get(v_x_2148_, 1);
v_tail_2152_ = lean_ctor_get(v_x_2148_, 2);
v_fst_2153_ = lean_ctor_get(v_key_2150_, 0);
v_snd_2154_ = lean_ctor_get(v_key_2150_, 1);
v_fst_2155_ = lean_ctor_get(v_a_2147_, 0);
v_snd_2156_ = lean_ctor_get(v_a_2147_, 1);
v___x_2157_ = lean_ptr_addr(v_fst_2153_);
v___x_2158_ = lean_ptr_addr(v_fst_2155_);
v___x_2159_ = lean_usize_dec_eq(v___x_2157_, v___x_2158_);
if (v___x_2159_ == 0)
{
v_x_2148_ = v_tail_2152_;
goto _start;
}
else
{
size_t v___x_2161_; size_t v___x_2162_; uint8_t v___x_2163_; 
v___x_2161_ = lean_ptr_addr(v_snd_2154_);
v___x_2162_ = lean_ptr_addr(v_snd_2156_);
v___x_2163_ = lean_usize_dec_eq(v___x_2161_, v___x_2162_);
if (v___x_2163_ == 0)
{
v_x_2148_ = v_tail_2152_;
goto _start;
}
else
{
lean_object* v___x_2165_; 
lean_inc(v_value_2151_);
v___x_2165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2165_, 0, v_value_2151_);
return v___x_2165_;
}
}
}
else
{
lean_object* v___x_2149_; 
v___x_2149_ = lean_box(0);
return v___x_2149_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg___boxed(lean_object* v_a_2166_, lean_object* v_x_2167_){
_start:
{
lean_object* v_res_2168_; 
v_res_2168_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(v_a_2166_, v_x_2167_);
lean_dec(v_x_2167_);
lean_dec_ref(v_a_2166_);
return v_res_2168_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(lean_object* v_m_2169_, lean_object* v_a_2170_){
_start:
{
lean_object* v_buckets_2171_; lean_object* v_fst_2172_; lean_object* v_snd_2173_; lean_object* v___x_2174_; size_t v___x_2175_; size_t v___x_2176_; size_t v___x_2177_; uint64_t v___x_2178_; size_t v___x_2179_; size_t v___x_2180_; uint64_t v___x_2181_; uint64_t v___x_2182_; uint64_t v___x_2183_; uint64_t v___x_2184_; uint64_t v_fold_2185_; uint64_t v___x_2186_; uint64_t v___x_2187_; uint64_t v___x_2188_; size_t v___x_2189_; size_t v___x_2190_; size_t v___x_2191_; size_t v___x_2192_; size_t v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v_buckets_2171_ = lean_ctor_get(v_m_2169_, 1);
v_fst_2172_ = lean_ctor_get(v_a_2170_, 0);
v_snd_2173_ = lean_ctor_get(v_a_2170_, 1);
v___x_2174_ = lean_array_get_size(v_buckets_2171_);
v___x_2175_ = lean_ptr_addr(v_fst_2172_);
v___x_2176_ = ((size_t)3ULL);
v___x_2177_ = lean_usize_shift_right(v___x_2175_, v___x_2176_);
v___x_2178_ = lean_usize_to_uint64(v___x_2177_);
v___x_2179_ = lean_ptr_addr(v_snd_2173_);
v___x_2180_ = lean_usize_shift_right(v___x_2179_, v___x_2176_);
v___x_2181_ = lean_usize_to_uint64(v___x_2180_);
v___x_2182_ = lean_uint64_mix_hash(v___x_2178_, v___x_2181_);
v___x_2183_ = 32ULL;
v___x_2184_ = lean_uint64_shift_right(v___x_2182_, v___x_2183_);
v_fold_2185_ = lean_uint64_xor(v___x_2182_, v___x_2184_);
v___x_2186_ = 16ULL;
v___x_2187_ = lean_uint64_shift_right(v_fold_2185_, v___x_2186_);
v___x_2188_ = lean_uint64_xor(v_fold_2185_, v___x_2187_);
v___x_2189_ = lean_uint64_to_usize(v___x_2188_);
v___x_2190_ = lean_usize_of_nat(v___x_2174_);
v___x_2191_ = ((size_t)1ULL);
v___x_2192_ = lean_usize_sub(v___x_2190_, v___x_2191_);
v___x_2193_ = lean_usize_land(v___x_2189_, v___x_2192_);
v___x_2194_ = lean_array_uget_borrowed(v_buckets_2171_, v___x_2193_);
v___x_2195_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(v_a_2170_, v___x_2194_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg___boxed(lean_object* v_m_2196_, lean_object* v_a_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(v_m_2196_, v_a_2197_);
lean_dec_ref(v_a_2197_);
lean_dec_ref(v_m_2196_);
return v_res_2198_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(lean_object* v_a_2199_, lean_object* v_x_2200_){
_start:
{
if (!lean_is_scalar(v_x_2200_))
{
lean_object* v_key_2202_; lean_object* v_tail_2203_; lean_object* v_fst_2204_; lean_object* v_snd_2205_; lean_object* v_fst_2206_; lean_object* v_snd_2207_; size_t v___x_2208_; size_t v___x_2209_; uint8_t v___x_2210_; 
v_key_2202_ = lean_ctor_get(v_x_2200_, 0);
v_tail_2203_ = lean_ctor_get(v_x_2200_, 2);
v_fst_2204_ = lean_ctor_get(v_key_2202_, 0);
v_snd_2205_ = lean_ctor_get(v_key_2202_, 1);
v_fst_2206_ = lean_ctor_get(v_a_2199_, 0);
v_snd_2207_ = lean_ctor_get(v_a_2199_, 1);
v___x_2208_ = lean_ptr_addr(v_fst_2204_);
v___x_2209_ = lean_ptr_addr(v_fst_2206_);
v___x_2210_ = lean_usize_dec_eq(v___x_2208_, v___x_2209_);
if (v___x_2210_ == 0)
{
v_x_2200_ = v_tail_2203_;
goto _start;
}
else
{
size_t v___x_2212_; size_t v___x_2213_; uint8_t v___x_2214_; 
v___x_2212_ = lean_ptr_addr(v_snd_2205_);
v___x_2213_ = lean_ptr_addr(v_snd_2207_);
v___x_2214_ = lean_usize_dec_eq(v___x_2212_, v___x_2213_);
if (v___x_2214_ == 0)
{
v_x_2200_ = v_tail_2203_;
goto _start;
}
else
{
return v___x_2214_;
}
}
}
else
{
uint8_t v___x_2201_; 
v___x_2201_ = 0;
return v___x_2201_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg___boxed(lean_object* v_a_2216_, lean_object* v_x_2217_){
_start:
{
uint8_t v_res_2218_; lean_object* v_r_2219_; 
v_res_2218_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(v_a_2216_, v_x_2217_);
lean_dec(v_x_2217_);
lean_dec_ref(v_a_2216_);
v_r_2219_ = lean_box(v_res_2218_);
return v_r_2219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(lean_object* v_a_2220_, lean_object* v_b_2221_, lean_object* v_x_2222_){
_start:
{
if (!lean_is_scalar(v_x_2222_))
{
lean_object* v_key_2223_; lean_object* v_value_2224_; lean_object* v_tail_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2245_; 
v_key_2223_ = lean_ctor_get(v_x_2222_, 0);
v_value_2224_ = lean_ctor_get(v_x_2222_, 1);
v_tail_2225_ = lean_ctor_get(v_x_2222_, 2);
v_isSharedCheck_2245_ = !lean_is_exclusive(v_x_2222_);
if (v_isSharedCheck_2245_ == 0)
{
v___x_2227_ = v_x_2222_;
v_isShared_2228_ = v_isSharedCheck_2245_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_tail_2225_);
lean_inc(v_value_2224_);
lean_inc(v_key_2223_);
lean_dec(v_x_2222_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2245_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v_fst_2234_; lean_object* v_snd_2235_; lean_object* v_fst_2236_; lean_object* v_snd_2237_; size_t v___x_2238_; size_t v___x_2239_; uint8_t v___x_2240_; 
v_fst_2234_ = lean_ctor_get(v_key_2223_, 0);
v_snd_2235_ = lean_ctor_get(v_key_2223_, 1);
v_fst_2236_ = lean_ctor_get(v_a_2220_, 0);
v_snd_2237_ = lean_ctor_get(v_a_2220_, 1);
v___x_2238_ = lean_ptr_addr(v_fst_2234_);
v___x_2239_ = lean_ptr_addr(v_fst_2236_);
v___x_2240_ = lean_usize_dec_eq(v___x_2238_, v___x_2239_);
if (v___x_2240_ == 0)
{
goto v___jp_2229_;
}
else
{
size_t v___x_2241_; size_t v___x_2242_; uint8_t v___x_2243_; 
v___x_2241_ = lean_ptr_addr(v_snd_2235_);
v___x_2242_ = lean_ptr_addr(v_snd_2237_);
v___x_2243_ = lean_usize_dec_eq(v___x_2241_, v___x_2242_);
if (v___x_2243_ == 0)
{
goto v___jp_2229_;
}
else
{
lean_object* v___x_2244_; 
lean_del_object(v___x_2227_);
lean_dec(v_value_2224_);
lean_dec(v_key_2223_);
v___x_2244_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2244_, 0, v_a_2220_);
lean_ctor_set(v___x_2244_, 1, v_b_2221_);
lean_ctor_set(v___x_2244_, 2, v_tail_2225_);
return v___x_2244_;
}
}
v___jp_2229_:
{
lean_object* v___x_2230_; lean_object* v___x_2232_; 
v___x_2230_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(v_a_2220_, v_b_2221_, v_tail_2225_);
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 2, v___x_2230_);
v___x_2232_ = v___x_2227_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v_key_2223_);
lean_ctor_set(v_reuseFailAlloc_2233_, 1, v_value_2224_);
lean_ctor_set(v_reuseFailAlloc_2233_, 2, v___x_2230_);
v___x_2232_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
return v___x_2232_;
}
}
}
}
else
{
lean_dec(v_b_2221_);
lean_dec_ref(v_a_2220_);
return v_x_2222_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12___redArg(lean_object* v_x_2246_, lean_object* v_x_2247_){
_start:
{
if (!lean_is_scalar(v_x_2247_))
{
lean_object* v_key_2248_; lean_object* v_value_2249_; lean_object* v_tail_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2282_; 
v_key_2248_ = lean_ctor_get(v_x_2247_, 0);
v_value_2249_ = lean_ctor_get(v_x_2247_, 1);
v_tail_2250_ = lean_ctor_get(v_x_2247_, 2);
v_isSharedCheck_2282_ = !lean_is_exclusive(v_x_2247_);
if (v_isSharedCheck_2282_ == 0)
{
v___x_2252_ = v_x_2247_;
v_isShared_2253_ = v_isSharedCheck_2282_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_tail_2250_);
lean_inc(v_value_2249_);
lean_inc(v_key_2248_);
lean_dec(v_x_2247_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2282_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v_fst_2254_; lean_object* v_snd_2255_; lean_object* v___x_2256_; size_t v___x_2257_; size_t v___x_2258_; size_t v___x_2259_; uint64_t v___x_2260_; size_t v___x_2261_; size_t v___x_2262_; uint64_t v___x_2263_; uint64_t v___x_2264_; uint64_t v___x_2265_; uint64_t v___x_2266_; uint64_t v_fold_2267_; uint64_t v___x_2268_; uint64_t v___x_2269_; uint64_t v___x_2270_; size_t v___x_2271_; size_t v___x_2272_; size_t v___x_2273_; size_t v___x_2274_; size_t v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2278_; 
v_fst_2254_ = lean_ctor_get(v_key_2248_, 0);
v_snd_2255_ = lean_ctor_get(v_key_2248_, 1);
v___x_2256_ = lean_array_get_size(v_x_2246_);
v___x_2257_ = lean_ptr_addr(v_fst_2254_);
v___x_2258_ = ((size_t)3ULL);
v___x_2259_ = lean_usize_shift_right(v___x_2257_, v___x_2258_);
v___x_2260_ = lean_usize_to_uint64(v___x_2259_);
v___x_2261_ = lean_ptr_addr(v_snd_2255_);
v___x_2262_ = lean_usize_shift_right(v___x_2261_, v___x_2258_);
v___x_2263_ = lean_usize_to_uint64(v___x_2262_);
v___x_2264_ = lean_uint64_mix_hash(v___x_2260_, v___x_2263_);
v___x_2265_ = 32ULL;
v___x_2266_ = lean_uint64_shift_right(v___x_2264_, v___x_2265_);
v_fold_2267_ = lean_uint64_xor(v___x_2264_, v___x_2266_);
v___x_2268_ = 16ULL;
v___x_2269_ = lean_uint64_shift_right(v_fold_2267_, v___x_2268_);
v___x_2270_ = lean_uint64_xor(v_fold_2267_, v___x_2269_);
v___x_2271_ = lean_uint64_to_usize(v___x_2270_);
v___x_2272_ = lean_usize_of_nat(v___x_2256_);
v___x_2273_ = ((size_t)1ULL);
v___x_2274_ = lean_usize_sub(v___x_2272_, v___x_2273_);
v___x_2275_ = lean_usize_land(v___x_2271_, v___x_2274_);
v___x_2276_ = lean_array_uget_borrowed(v_x_2246_, v___x_2275_);
lean_inc(v___x_2276_);
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 2, v___x_2276_);
v___x_2278_ = v___x_2252_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2281_; 
v_reuseFailAlloc_2281_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2281_, 0, v_key_2248_);
lean_ctor_set(v_reuseFailAlloc_2281_, 1, v_value_2249_);
lean_ctor_set(v_reuseFailAlloc_2281_, 2, v___x_2276_);
v___x_2278_ = v_reuseFailAlloc_2281_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
lean_object* v___x_2279_; 
v___x_2279_ = lean_array_uset(v_x_2246_, v___x_2275_, v___x_2278_);
v_x_2246_ = v___x_2279_;
v_x_2247_ = v_tail_2250_;
goto _start;
}
}
}
else
{
return v_x_2246_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11___redArg(lean_object* v_i_2283_, lean_object* v_source_2284_, lean_object* v_target_2285_){
_start:
{
lean_object* v___x_2286_; uint8_t v___x_2287_; 
v___x_2286_ = lean_array_get_size(v_source_2284_);
v___x_2287_ = lean_nat_dec_lt(v_i_2283_, v___x_2286_);
if (v___x_2287_ == 0)
{
lean_dec_ref(v_source_2284_);
lean_dec(v_i_2283_);
return v_target_2285_;
}
else
{
lean_object* v_xs_2288_; lean_object* v_es_2289_; lean_object* v___x_2290_; lean_object* v_source_2291_; lean_object* v_target_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
v_xs_2288_ = lean_ensure_exclusive_array(v_source_2284_);
v_es_2289_ = lean_array_fget_borrowed(v_xs_2288_, v_i_2283_);
v___x_2290_ = lean_box(0);
v_source_2291_ = lean_array_fset_exclusive_no_dec(v_xs_2288_, v_i_2283_, v___x_2290_);
v_target_2292_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12___redArg(v_target_2285_, v_es_2289_);
v___x_2293_ = lean_unsigned_to_nat(1u);
v___x_2294_ = lean_nat_add(v_i_2283_, v___x_2293_);
lean_dec(v_i_2283_);
v_i_2283_ = v___x_2294_;
v_source_2284_ = v_source_2291_;
v_target_2285_ = v_target_2292_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10___redArg(lean_object* v_data_2296_){
_start:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v_nbuckets_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; 
v___x_2297_ = lean_array_get_size(v_data_2296_);
v___x_2298_ = lean_unsigned_to_nat(2u);
v_nbuckets_2299_ = lean_nat_mul(v___x_2297_, v___x_2298_);
v___x_2300_ = lean_unsigned_to_nat(0u);
v___x_2301_ = lean_box(0);
v___x_2302_ = lean_mk_array(v_nbuckets_2299_, v___x_2301_);
v___x_2303_ = lean_array_propagate_mark(v_data_2296_, v___x_2302_);
v___x_2304_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11___redArg(v___x_2300_, v_data_2296_, v___x_2303_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7___redArg(lean_object* v_m_2305_, lean_object* v_a_2306_, lean_object* v_b_2307_){
_start:
{
lean_object* v_size_2308_; lean_object* v_buckets_2309_; lean_object* v___x_2311_; uint8_t v_isShared_2312_; uint8_t v_isSharedCheck_2361_; 
v_size_2308_ = lean_ctor_get(v_m_2305_, 0);
v_buckets_2309_ = lean_ctor_get(v_m_2305_, 1);
v_isSharedCheck_2361_ = !lean_is_exclusive(v_m_2305_);
if (v_isSharedCheck_2361_ == 0)
{
v___x_2311_ = v_m_2305_;
v_isShared_2312_ = v_isSharedCheck_2361_;
goto v_resetjp_2310_;
}
else
{
lean_inc(v_buckets_2309_);
lean_inc(v_size_2308_);
lean_dec(v_m_2305_);
v___x_2311_ = lean_box(0);
v_isShared_2312_ = v_isSharedCheck_2361_;
goto v_resetjp_2310_;
}
v_resetjp_2310_:
{
lean_object* v_fst_2313_; lean_object* v_snd_2314_; lean_object* v___x_2315_; size_t v___x_2316_; size_t v___x_2317_; size_t v___x_2318_; uint64_t v___x_2319_; size_t v___x_2320_; size_t v___x_2321_; uint64_t v___x_2322_; uint64_t v___x_2323_; uint64_t v___x_2324_; uint64_t v___x_2325_; uint64_t v_fold_2326_; uint64_t v___x_2327_; uint64_t v___x_2328_; uint64_t v___x_2329_; size_t v___x_2330_; size_t v___x_2331_; size_t v___x_2332_; size_t v___x_2333_; size_t v___x_2334_; lean_object* v_bkt_2335_; uint8_t v___x_2336_; 
v_fst_2313_ = lean_ctor_get(v_a_2306_, 0);
v_snd_2314_ = lean_ctor_get(v_a_2306_, 1);
v___x_2315_ = lean_array_get_size(v_buckets_2309_);
v___x_2316_ = lean_ptr_addr(v_fst_2313_);
v___x_2317_ = ((size_t)3ULL);
v___x_2318_ = lean_usize_shift_right(v___x_2316_, v___x_2317_);
v___x_2319_ = lean_usize_to_uint64(v___x_2318_);
v___x_2320_ = lean_ptr_addr(v_snd_2314_);
v___x_2321_ = lean_usize_shift_right(v___x_2320_, v___x_2317_);
v___x_2322_ = lean_usize_to_uint64(v___x_2321_);
v___x_2323_ = lean_uint64_mix_hash(v___x_2319_, v___x_2322_);
v___x_2324_ = 32ULL;
v___x_2325_ = lean_uint64_shift_right(v___x_2323_, v___x_2324_);
v_fold_2326_ = lean_uint64_xor(v___x_2323_, v___x_2325_);
v___x_2327_ = 16ULL;
v___x_2328_ = lean_uint64_shift_right(v_fold_2326_, v___x_2327_);
v___x_2329_ = lean_uint64_xor(v_fold_2326_, v___x_2328_);
v___x_2330_ = lean_uint64_to_usize(v___x_2329_);
v___x_2331_ = lean_usize_of_nat(v___x_2315_);
v___x_2332_ = ((size_t)1ULL);
v___x_2333_ = lean_usize_sub(v___x_2331_, v___x_2332_);
v___x_2334_ = lean_usize_land(v___x_2330_, v___x_2333_);
v_bkt_2335_ = lean_array_uget_borrowed(v_buckets_2309_, v___x_2334_);
v___x_2336_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(v_a_2306_, v_bkt_2335_);
if (v___x_2336_ == 0)
{
lean_object* v___x_2337_; lean_object* v_size_x27_2338_; lean_object* v___x_2339_; lean_object* v_buckets_x27_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; uint8_t v___x_2346_; 
v___x_2337_ = lean_unsigned_to_nat(1u);
v_size_x27_2338_ = lean_nat_add(v_size_2308_, v___x_2337_);
lean_dec(v_size_2308_);
lean_inc(v_bkt_2335_);
v___x_2339_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2339_, 0, v_a_2306_);
lean_ctor_set(v___x_2339_, 1, v_b_2307_);
lean_ctor_set(v___x_2339_, 2, v_bkt_2335_);
v_buckets_x27_2340_ = lean_array_uset(v_buckets_2309_, v___x_2334_, v___x_2339_);
v___x_2341_ = lean_unsigned_to_nat(4u);
v___x_2342_ = lean_nat_mul(v_size_x27_2338_, v___x_2341_);
v___x_2343_ = lean_unsigned_to_nat(3u);
v___x_2344_ = lean_nat_div(v___x_2342_, v___x_2343_);
lean_dec(v___x_2342_);
v___x_2345_ = lean_array_get_size(v_buckets_x27_2340_);
v___x_2346_ = lean_nat_dec_le(v___x_2344_, v___x_2345_);
lean_dec(v___x_2344_);
if (v___x_2346_ == 0)
{
lean_object* v_val_2347_; lean_object* v___x_2349_; 
v_val_2347_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10___redArg(v_buckets_x27_2340_);
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 1, v_val_2347_);
lean_ctor_set(v___x_2311_, 0, v_size_x27_2338_);
v___x_2349_ = v___x_2311_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_size_x27_2338_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v_val_2347_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
return v___x_2349_;
}
}
else
{
lean_object* v___x_2352_; 
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 1, v_buckets_x27_2340_);
lean_ctor_set(v___x_2311_, 0, v_size_x27_2338_);
v___x_2352_ = v___x_2311_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v_size_x27_2338_);
lean_ctor_set(v_reuseFailAlloc_2353_, 1, v_buckets_x27_2340_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
else
{
lean_object* v___x_2354_; lean_object* v_buckets_x27_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2359_; 
lean_inc(v_bkt_2335_);
v___x_2354_ = lean_box(0);
v_buckets_x27_2355_ = lean_array_uset(v_buckets_2309_, v___x_2334_, v___x_2354_);
v___x_2356_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(v_a_2306_, v_b_2307_, v_bkt_2335_);
v___x_2357_ = lean_array_uset(v_buckets_x27_2355_, v___x_2334_, v___x_2356_);
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 1, v___x_2357_);
v___x_2359_ = v___x_2311_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v_size_2308_);
lean_ctor_set(v_reuseFailAlloc_2360_, 1, v___x_2357_);
v___x_2359_ = v_reuseFailAlloc_2360_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
return v___x_2359_;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1(void){
_start:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; 
v___x_2363_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__0));
v___x_2364_ = l_Lean_stringToMessageData(v___x_2363_);
return v___x_2364_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2(void){
_start:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; 
v___x_2365_ = lean_unsigned_to_nat(32u);
v___x_2366_ = lean_mk_empty_array_with_capacity(v___x_2365_);
v___x_2367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
return v___x_2367_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3(void){
_start:
{
size_t v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2368_ = ((size_t)5ULL);
v___x_2369_ = lean_unsigned_to_nat(0u);
v___x_2370_ = lean_unsigned_to_nat(32u);
v___x_2371_ = lean_mk_empty_array_with_capacity(v___x_2370_);
v___x_2372_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__2);
v___x_2373_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2373_, 0, v___x_2372_);
lean_ctor_set(v___x_2373_, 1, v___x_2371_);
lean_ctor_set(v___x_2373_, 2, v___x_2369_);
lean_ctor_set(v___x_2373_, 3, v___x_2369_);
lean_ctor_set_usize(v___x_2373_, 4, v___x_2368_);
return v___x_2373_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2(void){
_start:
{
lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2376_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__2));
v___x_2377_ = lean_unsigned_to_nat(73u);
v___x_2378_ = lean_unsigned_to_nat(213u);
v___x_2379_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__1));
v___x_2380_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__0));
v___x_2381_ = l_mkPanicMessageWithDecl(v___x_2380_, v___x_2379_, v___x_2378_, v___x_2377_, v___x_2376_);
return v___x_2381_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(lean_object* v_xs_2382_, lean_object* v_e_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_){
_start:
{
switch(lean_ptr_tag(v_e_2383_))
{
case 0:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; 
lean_dec_ref_known(v_e_2383_, 1);
lean_dec_ref(v_xs_2382_);
v___x_2392_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
v___x_2393_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2392_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2393_;
}
case 1:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; 
lean_dec_ref_known(v_e_2383_, 1);
lean_dec_ref(v_xs_2382_);
v___x_2394_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
v___x_2395_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2394_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2395_;
}
case 2:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
lean_dec_ref_known(v_e_2383_, 1);
lean_dec_ref(v_xs_2382_);
v___x_2396_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
v___x_2397_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2396_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2397_;
}
case 3:
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
lean_dec_ref_known(v_e_2383_, 1);
lean_dec_ref(v_xs_2382_);
v___x_2398_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
v___x_2399_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2398_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2399_;
}
case 4:
{
lean_object* v___x_2400_; lean_object* v___x_2401_; 
lean_dec_ref_known(v_e_2383_, 2);
lean_dec_ref(v_xs_2382_);
v___x_2400_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
v___x_2401_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2400_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2401_;
}
case 5:
{
lean_object* v_fn_2402_; lean_object* v_arg_2403_; lean_object* v___x_2404_; 
v_fn_2402_ = lean_ctor_get(v_e_2383_, 0);
v_arg_2403_ = lean_ctor_get(v_e_2383_, 1);
lean_inc_ref(v_fn_2402_);
lean_inc_ref(v_xs_2382_);
v___x_2404_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2382_, v_fn_2402_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
if (lean_ptr_tag(v___x_2404_) == 0)
{
lean_object* v_a_2405_; lean_object* v___x_2406_; 
v_a_2405_ = lean_ctor_get(v___x_2404_, 0);
lean_inc(v_a_2405_);
lean_dec_ref_known(v___x_2404_, 1);
lean_inc_ref(v_arg_2403_);
v___x_2406_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2382_, v_arg_2403_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
if (lean_ptr_tag(v___x_2406_) == 0)
{
lean_object* v_a_2407_; lean_object* v___x_2409_; uint8_t v_isShared_2410_; uint8_t v_isSharedCheck_2422_; 
v_a_2407_ = lean_ctor_get(v___x_2406_, 0);
v_isSharedCheck_2422_ = !lean_is_exclusive(v___x_2406_);
if (v_isSharedCheck_2422_ == 0)
{
v___x_2409_ = v___x_2406_;
v_isShared_2410_ = v_isSharedCheck_2422_;
goto v_resetjp_2408_;
}
else
{
lean_inc(v_a_2407_);
lean_dec(v___x_2406_);
v___x_2409_ = lean_box(0);
v_isShared_2410_ = v_isSharedCheck_2422_;
goto v_resetjp_2408_;
}
v_resetjp_2408_:
{
size_t v___x_2411_; size_t v___x_2412_; uint8_t v___x_2413_; 
v___x_2411_ = lean_ptr_addr(v_fn_2402_);
v___x_2412_ = lean_ptr_addr(v_a_2405_);
v___x_2413_ = lean_usize_dec_eq(v___x_2411_, v___x_2412_);
if (v___x_2413_ == 0)
{
lean_object* v___x_2414_; 
lean_del_object(v___x_2409_);
lean_dec_ref_known(v_e_2383_, 2);
v___x_2414_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v_a_2405_, v_a_2407_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2414_;
}
else
{
size_t v___x_2415_; size_t v___x_2416_; uint8_t v___x_2417_; 
v___x_2415_ = lean_ptr_addr(v_arg_2403_);
v___x_2416_ = lean_ptr_addr(v_a_2407_);
v___x_2417_ = lean_usize_dec_eq(v___x_2415_, v___x_2416_);
if (v___x_2417_ == 0)
{
lean_object* v___x_2418_; 
lean_del_object(v___x_2409_);
lean_dec_ref_known(v_e_2383_, 2);
v___x_2418_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__1___redArg(v_a_2405_, v_a_2407_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2418_;
}
else
{
lean_object* v___x_2420_; 
lean_dec(v_a_2407_);
lean_dec(v_a_2405_);
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 0, v_e_2383_);
v___x_2420_ = v___x_2409_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v_e_2383_);
v___x_2420_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
return v___x_2420_;
}
}
}
}
}
else
{
lean_dec(v_a_2405_);
lean_dec_ref_known(v_e_2383_, 2);
return v___x_2406_;
}
}
else
{
lean_dec_ref_known(v_e_2383_, 2);
lean_dec_ref(v_xs_2382_);
return v___x_2404_;
}
}
case 8:
{
lean_object* v_declName_2423_; lean_object* v_type_2424_; lean_object* v_value_2425_; lean_object* v_body_2426_; uint8_t v_nondep_2427_; lean_object* v___x_2428_; 
v_declName_2423_ = lean_ctor_get(v_e_2383_, 0);
lean_inc(v_declName_2423_);
v_type_2424_ = lean_ctor_get(v_e_2383_, 1);
lean_inc_ref(v_type_2424_);
v_value_2425_ = lean_ctor_get(v_e_2383_, 2);
lean_inc_ref(v_value_2425_);
v_body_2426_ = lean_ctor_get(v_e_2383_, 3);
lean_inc_ref(v_body_2426_);
v_nondep_2427_ = lean_ctor_get_uint8(v_e_2383_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2383_, 4);
lean_inc_ref(v_xs_2382_);
v___x_2428_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2382_, v_type_2424_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
if (lean_ptr_tag(v___x_2428_) == 0)
{
lean_object* v_a_2429_; lean_object* v___x_2430_; 
v_a_2429_ = lean_ctor_get(v___x_2428_, 0);
lean_inc(v_a_2429_);
lean_dec_ref_known(v___x_2428_, 1);
lean_inc_ref(v_xs_2382_);
v___x_2430_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2382_, v_value_2425_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
if (lean_ptr_tag(v___x_2430_) == 0)
{
lean_object* v_a_2431_; lean_object* v___x_2432_; 
v_a_2431_ = lean_ctor_get(v___x_2430_, 0);
lean_inc(v_a_2431_);
lean_dec_ref_known(v___x_2430_, 1);
v___x_2432_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkDecl(v_declName_2423_, v_a_2429_, v_a_2431_, v_nondep_2427_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
if (lean_ptr_tag(v___x_2432_) == 0)
{
lean_object* v_a_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_a_2433_);
lean_dec_ref_known(v___x_2432_, 1);
v___x_2434_ = l_Lean_PersistentArray_push___redArg(v_xs_2382_, v_a_2433_);
v___x_2435_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v___x_2434_, v_body_2426_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2435_;
}
else
{
lean_dec_ref(v_body_2426_);
lean_dec_ref(v_xs_2382_);
return v___x_2432_;
}
}
else
{
lean_dec(v_a_2429_);
lean_dec_ref(v_body_2426_);
lean_dec(v_declName_2423_);
lean_dec_ref(v_xs_2382_);
return v___x_2430_;
}
}
else
{
lean_dec_ref(v_body_2426_);
lean_dec_ref(v_value_2425_);
lean_dec(v_declName_2423_);
lean_dec_ref(v_xs_2382_);
return v___x_2428_;
}
}
case 9:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
lean_dec_ref_known(v_e_2383_, 1);
lean_dec_ref(v_xs_2382_);
v___x_2436_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__2);
v___x_2437_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__0(v___x_2436_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2437_;
}
case 10:
{
lean_object* v_data_2438_; lean_object* v_expr_2439_; lean_object* v___x_2440_; 
v_data_2438_ = lean_ctor_get(v_e_2383_, 0);
v_expr_2439_ = lean_ctor_get(v_e_2383_, 1);
lean_inc_ref(v_expr_2439_);
v___x_2440_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2382_, v_expr_2439_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
if (lean_ptr_tag(v___x_2440_) == 0)
{
lean_object* v_a_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2452_; 
v_a_2441_ = lean_ctor_get(v___x_2440_, 0);
v_isSharedCheck_2452_ = !lean_is_exclusive(v___x_2440_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2443_ = v___x_2440_;
v_isShared_2444_ = v_isSharedCheck_2452_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_a_2441_);
lean_dec(v___x_2440_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2452_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
size_t v___x_2445_; size_t v___x_2446_; uint8_t v___x_2447_; 
v___x_2445_ = lean_ptr_addr(v_expr_2439_);
v___x_2446_ = lean_ptr_addr(v_a_2441_);
v___x_2447_ = lean_usize_dec_eq(v___x_2445_, v___x_2446_);
if (v___x_2447_ == 0)
{
lean_object* v___x_2448_; 
lean_inc(v_data_2438_);
lean_del_object(v___x_2443_);
lean_dec_ref_known(v_e_2383_, 2);
v___x_2448_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__2___redArg(v_data_2438_, v_a_2441_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2448_;
}
else
{
lean_object* v___x_2450_; 
lean_dec(v_a_2441_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 0, v_e_2383_);
v___x_2450_ = v___x_2443_;
goto v_reusejp_2449_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v_e_2383_);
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
else
{
lean_dec_ref_known(v_e_2383_, 2);
return v___x_2440_;
}
}
case 11:
{
lean_object* v_typeName_2453_; lean_object* v_idx_2454_; lean_object* v_struct_2455_; lean_object* v___x_2456_; 
v_typeName_2453_ = lean_ctor_get(v_e_2383_, 0);
v_idx_2454_ = lean_ctor_get(v_e_2383_, 1);
v_struct_2455_ = lean_ctor_get(v_e_2383_, 2);
lean_inc_ref(v_struct_2455_);
v___x_2456_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2382_, v_struct_2455_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
if (lean_ptr_tag(v___x_2456_) == 0)
{
lean_object* v_a_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2468_; 
v_a_2457_ = lean_ctor_get(v___x_2456_, 0);
v_isSharedCheck_2468_ = !lean_is_exclusive(v___x_2456_);
if (v_isSharedCheck_2468_ == 0)
{
v___x_2459_ = v___x_2456_;
v_isShared_2460_ = v_isSharedCheck_2468_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_a_2457_);
lean_dec(v___x_2456_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2468_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
size_t v___x_2461_; size_t v___x_2462_; uint8_t v___x_2463_; 
v___x_2461_ = lean_ptr_addr(v_struct_2455_);
v___x_2462_ = lean_ptr_addr(v_a_2457_);
v___x_2463_ = lean_usize_dec_eq(v___x_2461_, v___x_2462_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; 
lean_inc(v_idx_2454_);
lean_inc(v_typeName_2453_);
lean_del_object(v___x_2459_);
lean_dec_ref_known(v_e_2383_, 3);
v___x_2464_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit_spec__3___redArg(v_typeName_2453_, v_idx_2454_, v_a_2457_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2464_;
}
else
{
lean_object* v___x_2466_; 
lean_dec(v_a_2457_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 0, v_e_2383_);
v___x_2466_ = v___x_2459_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v_e_2383_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
return v___x_2466_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_2383_, 3);
return v___x_2456_;
}
}
default: 
{
lean_object* v___x_2469_; 
v___x_2469_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg(v_xs_2382_, v_e_2383_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
return v___x_2469_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(lean_object* v_xs_2470_, lean_object* v_e_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_){
_start:
{
switch(lean_ptr_tag(v_e_2471_))
{
case 0:
{
lean_object* v_deBruijnIndex_2480_; lean_object* v_size_2481_; uint8_t v___x_2482_; 
v_deBruijnIndex_2480_ = lean_ctor_get(v_e_2471_, 0);
lean_inc(v_deBruijnIndex_2480_);
lean_dec_ref_known(v_e_2471_, 1);
v_size_2481_ = lean_ctor_get(v_xs_2470_, 2);
v___x_2482_ = lean_nat_dec_lt(v_deBruijnIndex_2480_, v_size_2481_);
if (v___x_2482_ == 0)
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
lean_dec(v_deBruijnIndex_2480_);
lean_dec_ref(v_xs_2470_);
v___x_2483_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__1);
v___x_2484_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(v___x_2483_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_);
return v___x_2484_;
}
else
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2485_ = l_Lean_instInhabitedExpr;
v___x_2486_ = lean_nat_sub(v_size_2481_, v_deBruijnIndex_2480_);
lean_dec(v_deBruijnIndex_2480_);
v___x_2487_ = lean_unsigned_to_nat(1u);
v___x_2488_ = lean_nat_sub(v___x_2486_, v___x_2487_);
lean_dec(v___x_2486_);
v___x_2489_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2485_, v_xs_2470_, v___x_2488_);
lean_dec(v___x_2488_);
lean_dec_ref(v_xs_2470_);
v___x_2490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2489_);
return v___x_2490_;
}
}
case 1:
{
lean_object* v___x_2491_; 
lean_dec_ref(v_xs_2470_);
v___x_2491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2491_, 0, v_e_2471_);
return v___x_2491_;
}
case 2:
{
lean_object* v___x_2492_; 
lean_dec_ref(v_xs_2470_);
v___x_2492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2492_, 0, v_e_2471_);
return v___x_2492_;
}
case 3:
{
lean_object* v___x_2493_; 
lean_dec_ref(v_xs_2470_);
v___x_2493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2493_, 0, v_e_2471_);
return v___x_2493_;
}
case 4:
{
lean_object* v___x_2494_; 
lean_dec_ref(v_xs_2470_);
v___x_2494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2494_, 0, v_e_2471_);
return v___x_2494_;
}
case 9:
{
lean_object* v___x_2495_; 
lean_dec_ref(v_xs_2470_);
v___x_2495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2495_, 0, v_e_2471_);
return v___x_2495_;
}
default: 
{
uint8_t v___x_2496_; 
v___x_2496_ = l_Lean_Expr_hasLooseBVars(v_e_2471_);
if (v___x_2496_ == 0)
{
lean_object* v___x_2497_; 
lean_dec_ref(v_xs_2470_);
lean_inc_ref(v_e_2471_);
v___x_2497_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet(v_e_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_);
if (lean_ptr_tag(v___x_2497_) == 0)
{
lean_object* v_a_2498_; lean_object* v___x_2500_; uint8_t v_isShared_2501_; uint8_t v_isSharedCheck_2538_; 
v_a_2498_ = lean_ctor_get(v___x_2497_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2497_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2500_ = v___x_2497_;
v_isShared_2501_ = v_isSharedCheck_2538_;
goto v_resetjp_2499_;
}
else
{
lean_inc(v_a_2498_);
lean_dec(v___x_2497_);
v___x_2500_ = lean_box(0);
v_isShared_2501_ = v_isSharedCheck_2538_;
goto v_resetjp_2499_;
}
v_resetjp_2499_:
{
uint8_t v___x_2502_; 
v___x_2502_ = lean_unbox(v_a_2498_);
lean_dec(v_a_2498_);
if (v___x_2502_ == 0)
{
lean_object* v___x_2504_; 
if (v_isShared_2501_ == 0)
{
lean_ctor_set(v___x_2500_, 0, v_e_2471_);
v___x_2504_ = v___x_2500_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v_e_2471_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
else
{
lean_object* v___x_2506_; lean_object* v_cacheClosed_2507_; lean_object* v___x_2508_; 
v___x_2506_ = lean_st_ref_get(v_a_2472_);
v_cacheClosed_2507_ = lean_ctor_get(v___x_2506_, 1);
lean_inc_ref(v_cacheClosed_2507_);
lean_dec(v___x_2506_);
v___x_2508_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__0___redArg(v_cacheClosed_2507_, v_e_2471_);
lean_dec_ref(v_cacheClosed_2507_);
if (lean_obj_tag(v___x_2508_) == 1)
{
lean_object* v_val_2509_; lean_object* v___x_2511_; 
lean_dec_ref(v_e_2471_);
v_val_2509_ = lean_ctor_get(v___x_2508_, 0);
lean_inc(v_val_2509_);
lean_dec_ref_known(v___x_2508_, 1);
if (v_isShared_2501_ == 0)
{
lean_ctor_set(v___x_2500_, 0, v_val_2509_);
v___x_2511_ = v___x_2500_;
goto v_reusejp_2510_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v_val_2509_);
v___x_2511_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2510_;
}
v_reusejp_2510_:
{
return v___x_2511_;
}
}
else
{
lean_object* v___x_2513_; lean_object* v___x_2514_; 
lean_dec(v___x_2508_);
lean_del_object(v___x_2500_);
v___x_2513_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3);
lean_inc_ref(v_e_2471_);
v___x_2514_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(v___x_2513_, v_e_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_);
if (lean_ptr_tag(v___x_2514_) == 0)
{
lean_object* v_a_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2537_; 
v_a_2515_ = lean_ctor_get(v___x_2514_, 0);
v_isSharedCheck_2537_ = !lean_is_exclusive(v___x_2514_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2517_ = v___x_2514_;
v_isShared_2518_ = v_isSharedCheck_2537_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_a_2515_);
lean_dec(v___x_2514_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2537_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v___x_2519_; lean_object* v_cache_2520_; lean_object* v_cacheClosed_2521_; lean_object* v_hasLetCache_2522_; lean_object* v_decls_2523_; lean_object* v_valueMap_2524_; lean_object* v___x_2526_; uint8_t v_isShared_2527_; uint8_t v_isSharedCheck_2536_; 
v___x_2519_ = lean_st_ref_take(v_a_2472_);
v_cache_2520_ = lean_ctor_get(v___x_2519_, 0);
v_cacheClosed_2521_ = lean_ctor_get(v___x_2519_, 1);
v_hasLetCache_2522_ = lean_ctor_get(v___x_2519_, 2);
v_decls_2523_ = lean_ctor_get(v___x_2519_, 3);
v_valueMap_2524_ = lean_ctor_get(v___x_2519_, 4);
v_isSharedCheck_2536_ = !lean_is_exclusive(v___x_2519_);
if (v_isSharedCheck_2536_ == 0)
{
v___x_2526_ = v___x_2519_;
v_isShared_2527_ = v_isSharedCheck_2536_;
goto v_resetjp_2525_;
}
else
{
lean_inc(v_valueMap_2524_);
lean_inc(v_decls_2523_);
lean_inc(v_hasLetCache_2522_);
lean_inc(v_cacheClosed_2521_);
lean_inc(v_cache_2520_);
lean_dec(v___x_2519_);
v___x_2526_ = lean_box(0);
v_isShared_2527_ = v_isSharedCheck_2536_;
goto v_resetjp_2525_;
}
v_resetjp_2525_:
{
lean_object* v___x_2528_; lean_object* v___x_2530_; 
lean_inc(v_a_2515_);
v___x_2528_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_hasLiftableLet_spec__1___redArg(v_cacheClosed_2521_, v_e_2471_, v_a_2515_);
if (v_isShared_2527_ == 0)
{
lean_ctor_set(v___x_2526_, 1, v___x_2528_);
v___x_2530_ = v___x_2526_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_cache_2520_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v___x_2528_);
lean_ctor_set(v_reuseFailAlloc_2535_, 2, v_hasLetCache_2522_);
lean_ctor_set(v_reuseFailAlloc_2535_, 3, v_decls_2523_);
lean_ctor_set(v_reuseFailAlloc_2535_, 4, v_valueMap_2524_);
v___x_2530_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
lean_object* v___x_2531_; lean_object* v___x_2533_; 
v___x_2531_ = lean_st_ref_put(v_a_2472_, v___x_2530_);
if (v_isShared_2518_ == 0)
{
v___x_2533_ = v___x_2517_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v_a_2515_);
v___x_2533_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
return v___x_2533_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_2471_);
return v___x_2514_;
}
}
}
}
}
else
{
lean_object* v_a_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2546_; 
lean_dec_ref(v_e_2471_);
v_a_2539_ = lean_ctor_get(v___x_2497_, 0);
v_isSharedCheck_2546_ = !lean_is_exclusive(v___x_2497_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2541_ = v___x_2497_;
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_a_2539_);
lean_dec(v___x_2497_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_a_2539_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
}
else
{
lean_object* v_key_2547_; lean_object* v___x_2548_; lean_object* v_cache_2549_; lean_object* v___x_2550_; 
lean_inc_ref(v_e_2471_);
lean_inc_ref(v_xs_2470_);
v_key_2547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_2547_, 0, v_xs_2470_);
lean_ctor_set(v_key_2547_, 1, v_e_2471_);
v___x_2548_ = lean_st_ref_get(v_a_2472_);
v_cache_2549_ = lean_ctor_get(v___x_2548_, 0);
lean_inc_ref(v_cache_2549_);
lean_dec(v___x_2548_);
v___x_2550_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(v_cache_2549_, v_key_2547_);
lean_dec_ref(v_cache_2549_);
if (lean_obj_tag(v___x_2550_) == 1)
{
lean_object* v_val_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2558_; 
lean_dec_ref_known(v_key_2547_, 2);
lean_dec_ref(v_e_2471_);
lean_dec_ref(v_xs_2470_);
v_val_2551_ = lean_ctor_get(v___x_2550_, 0);
v_isSharedCheck_2558_ = !lean_is_exclusive(v___x_2550_);
if (v_isSharedCheck_2558_ == 0)
{
v___x_2553_ = v___x_2550_;
v_isShared_2554_ = v_isSharedCheck_2558_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_val_2551_);
lean_dec(v___x_2550_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2558_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2556_; 
if (v_isShared_2554_ == 0)
{
lean_ctor_set_tag(v___x_2553_, 0);
v___x_2556_ = v___x_2553_;
goto v_reusejp_2555_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v_val_2551_);
v___x_2556_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2555_;
}
v_reusejp_2555_:
{
return v___x_2556_;
}
}
}
else
{
lean_object* v___x_2559_; 
lean_dec(v___x_2550_);
v___x_2559_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(v_xs_2470_, v_e_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_);
if (lean_ptr_tag(v___x_2559_) == 0)
{
lean_object* v_a_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2582_; 
v_a_2560_ = lean_ctor_get(v___x_2559_, 0);
v_isSharedCheck_2582_ = !lean_is_exclusive(v___x_2559_);
if (v_isSharedCheck_2582_ == 0)
{
v___x_2562_ = v___x_2559_;
v_isShared_2563_ = v_isSharedCheck_2582_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_a_2560_);
lean_dec(v___x_2559_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2582_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v___x_2564_; lean_object* v_cache_2565_; lean_object* v_cacheClosed_2566_; lean_object* v_hasLetCache_2567_; lean_object* v_decls_2568_; lean_object* v_valueMap_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2581_; 
v___x_2564_ = lean_st_ref_take(v_a_2472_);
v_cache_2565_ = lean_ctor_get(v___x_2564_, 0);
v_cacheClosed_2566_ = lean_ctor_get(v___x_2564_, 1);
v_hasLetCache_2567_ = lean_ctor_get(v___x_2564_, 2);
v_decls_2568_ = lean_ctor_get(v___x_2564_, 3);
v_valueMap_2569_ = lean_ctor_get(v___x_2564_, 4);
v_isSharedCheck_2581_ = !lean_is_exclusive(v___x_2564_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2571_ = v___x_2564_;
v_isShared_2572_ = v_isSharedCheck_2581_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_valueMap_2569_);
lean_inc(v_decls_2568_);
lean_inc(v_hasLetCache_2567_);
lean_inc(v_cacheClosed_2566_);
lean_inc(v_cache_2565_);
lean_dec(v___x_2564_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2581_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v___x_2573_; lean_object* v___x_2575_; 
lean_inc(v_a_2560_);
v___x_2573_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7___redArg(v_cache_2565_, v_key_2547_, v_a_2560_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 0, v___x_2573_);
v___x_2575_ = v___x_2571_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v___x_2573_);
lean_ctor_set(v_reuseFailAlloc_2580_, 1, v_cacheClosed_2566_);
lean_ctor_set(v_reuseFailAlloc_2580_, 2, v_hasLetCache_2567_);
lean_ctor_set(v_reuseFailAlloc_2580_, 3, v_decls_2568_);
lean_ctor_set(v_reuseFailAlloc_2580_, 4, v_valueMap_2569_);
v___x_2575_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
lean_object* v___x_2576_; lean_object* v___x_2578_; 
v___x_2576_ = lean_st_ref_put(v_a_2472_, v___x_2575_);
if (v_isShared_2563_ == 0)
{
v___x_2578_ = v___x_2562_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_a_2560_);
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
}
else
{
lean_dec_ref_known(v_key_2547_, 2);
return v___x_2559_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___boxed(lean_object* v_xs_2583_, lean_object* v_e_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_){
_start:
{
lean_object* v_res_2593_; 
v_res_2593_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v_xs_2583_, v_e_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_);
lean_dec(v_a_2591_);
lean_dec_ref(v_a_2590_);
lean_dec(v_a_2589_);
lean_dec_ref(v_a_2588_);
lean_dec(v_a_2587_);
lean_dec_ref(v_a_2586_);
lean_dec(v_a_2585_);
return v_res_2593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___boxed(lean_object* v_xs_2594_, lean_object* v_e_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_, lean_object* v_a_2603_){
_start:
{
lean_object* v_res_2604_; 
v_res_2604_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit(v_xs_2594_, v_e_2595_, v_a_2596_, v_a_2597_, v_a_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
lean_dec(v_a_2602_);
lean_dec_ref(v_a_2601_);
lean_dec(v_a_2600_);
lean_dec_ref(v_a_2599_);
lean_dec(v_a_2598_);
lean_dec_ref(v_a_2597_);
lean_dec(v_a_2596_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5(lean_object* v_00_u03b1_2605_, lean_object* v_msg_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_){
_start:
{
lean_object* v___x_2615_; 
v___x_2615_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___redArg(v_msg_2606_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_);
return v___x_2615_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5___boxed(lean_object* v_00_u03b1_2616_, lean_object* v_msg_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v_res_2626_; 
v_res_2626_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5(v_00_u03b1_2616_, v_msg_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
lean_dec(v___y_2624_);
lean_dec_ref(v___y_2623_);
lean_dec(v___y_2622_);
lean_dec_ref(v___y_2621_);
lean_dec(v___y_2620_);
lean_dec_ref(v___y_2619_);
lean_dec(v___y_2618_);
return v_res_2626_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6(lean_object* v_00_u03b2_2627_, lean_object* v_m_2628_, lean_object* v_a_2629_){
_start:
{
lean_object* v___x_2630_; 
v___x_2630_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___redArg(v_m_2628_, v_a_2629_);
return v___x_2630_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6___boxed(lean_object* v_00_u03b2_2631_, lean_object* v_m_2632_, lean_object* v_a_2633_){
_start:
{
lean_object* v_res_2634_; 
v_res_2634_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6(v_00_u03b2_2631_, v_m_2632_, v_a_2633_);
lean_dec_ref(v_a_2633_);
lean_dec_ref(v_m_2632_);
return v_res_2634_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7(lean_object* v_00_u03b2_2635_, lean_object* v_m_2636_, lean_object* v_a_2637_, lean_object* v_b_2638_){
_start:
{
lean_object* v___x_2639_; 
v___x_2639_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7___redArg(v_m_2636_, v_a_2637_, v_b_2638_);
return v___x_2639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7(lean_object* v_00_u03b2_2640_, lean_object* v_a_2641_, lean_object* v_x_2642_){
_start:
{
lean_object* v___x_2643_; 
v___x_2643_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___redArg(v_a_2641_, v_x_2642_);
return v___x_2643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7___boxed(lean_object* v_00_u03b2_2644_, lean_object* v_a_2645_, lean_object* v_x_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__6_spec__7(v_00_u03b2_2644_, v_a_2645_, v_x_2646_);
lean_dec(v_x_2646_);
lean_dec_ref(v_a_2645_);
return v_res_2647_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9(lean_object* v_00_u03b2_2648_, lean_object* v_a_2649_, lean_object* v_x_2650_){
_start:
{
uint8_t v___x_2651_; 
v___x_2651_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___redArg(v_a_2649_, v_x_2650_);
return v___x_2651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9___boxed(lean_object* v_00_u03b2_2652_, lean_object* v_a_2653_, lean_object* v_x_2654_){
_start:
{
uint8_t v_res_2655_; lean_object* v_r_2656_; 
v_res_2655_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__9(v_00_u03b2_2652_, v_a_2653_, v_x_2654_);
lean_dec(v_x_2654_);
lean_dec_ref(v_a_2653_);
v_r_2656_ = lean_box(v_res_2655_);
return v_r_2656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10(lean_object* v_00_u03b2_2657_, lean_object* v_data_2658_){
_start:
{
lean_object* v___x_2659_; 
v___x_2659_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10___redArg(v_data_2658_);
return v___x_2659_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11(lean_object* v_00_u03b2_2660_, lean_object* v_a_2661_, lean_object* v_b_2662_, lean_object* v_x_2663_){
_start:
{
lean_object* v___x_2664_; 
v___x_2664_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__11___redArg(v_a_2661_, v_b_2662_, v_x_2663_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11(lean_object* v_00_u03b2_2665_, lean_object* v_i_2666_, lean_object* v_source_2667_, lean_object* v_target_2668_){
_start:
{
lean_object* v___x_2669_; 
v___x_2669_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11___redArg(v_i_2666_, v_source_2667_, v_target_2668_);
return v___x_2669_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_2670_, lean_object* v_x_2671_, lean_object* v_x_2672_){
_start:
{
lean_object* v___x_2673_; 
v___x_2673_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__7_spec__10_spec__11_spec__12___redArg(v_x_2671_, v_x_2672_);
return v___x_2673_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2674_; 
v___x_2674_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2674_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(lean_object* v_msg_2675_, uint8_t v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_){
_start:
{
lean_object* v___x_2679_; lean_object* v___f_2680_; lean_object* v___f_2681_; lean_object* v___f_2682_; lean_object* v___x_8593__overap_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2679_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___closed__0);
v___f_2680_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2680_, 0, v___x_2679_);
v___f_2681_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2681_, 0, v___f_2680_);
v___f_2682_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2682_, 0, v___f_2681_);
v___x_8593__overap_2683_ = lean_panic_fn_borrowed(v___f_2682_, v_msg_2675_);
lean_dec_ref(v___f_2682_);
v___x_2684_ = lean_box(v___y_2676_);
lean_inc_ref(v___y_2677_);
v___x_2685_ = lean_apply_3(v___x_8593__overap_2683_, v___x_2684_, v___y_2677_, v___y_2678_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3___boxed(lean_object* v_msg_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_){
_start:
{
uint8_t v___y_12889__boxed_2690_; lean_object* v_res_2691_; 
v___y_12889__boxed_2690_ = lean_unbox(v___y_2687_);
v_res_2691_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v_msg_2686_, v___y_12889__boxed_2690_, v___y_2688_, v___y_2689_);
lean_dec_ref(v___y_2688_);
return v_res_2691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(lean_object* v_idx_2692_, lean_object* v___y_2693_){
_start:
{
lean_object* v___x_2694_; lean_object* v___x_2695_; 
v___x_2694_ = l_Lean_Expr_bvar___override(v_idx_2692_);
v___x_2695_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_2694_, v___y_2693_);
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4(lean_object* v_idx_2696_, uint8_t v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
lean_object* v___x_2700_; 
v___x_2700_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v_idx_2696_, v___y_2699_);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___boxed(lean_object* v_idx_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_){
_start:
{
uint8_t v___y_12917__boxed_2705_; lean_object* v_res_2706_; 
v___y_12917__boxed_2705_ = lean_unbox(v___y_2702_);
v_res_2706_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4(v_idx_2701_, v___y_12917__boxed_2705_, v___y_2703_, v___y_2704_);
lean_dec_ref(v___y_2703_);
return v_res_2706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(lean_object* v_x_2707_, lean_object* v_t_2708_, lean_object* v_v_2709_, lean_object* v_b_2710_, uint8_t v_nondep_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_){
_start:
{
lean_object* v___y_2720_; lean_object* v___x_2723_; uint8_t v_debug_2724_; 
v___x_2723_ = lean_st_ref_get(v___y_2713_);
v_debug_2724_ = lean_ctor_get_uint8(v___x_2723_, sizeof(void*)*13);
lean_dec(v___x_2723_);
if (v_debug_2724_ == 0)
{
v___y_2720_ = v___y_2713_;
goto v___jp_2719_;
}
else
{
lean_object* v___x_2725_; 
v___x_2725_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2708_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_);
if (lean_ptr_tag(v___x_2725_) == 0)
{
lean_object* v___x_2726_; 
lean_dec_ref_known(v___x_2725_, 1);
v___x_2726_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_v_2709_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_);
if (lean_ptr_tag(v___x_2726_) == 0)
{
lean_object* v___x_2727_; 
lean_dec_ref_known(v___x_2726_, 1);
v___x_2727_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2710_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_);
if (lean_ptr_tag(v___x_2727_) == 0)
{
lean_dec_ref_known(v___x_2727_, 1);
v___y_2720_ = v___y_2713_;
goto v___jp_2719_;
}
else
{
lean_object* v_a_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2735_; 
lean_dec_ref(v_b_2710_);
lean_dec_ref(v_v_2709_);
lean_dec_ref(v_t_2708_);
lean_dec(v_x_2707_);
v_a_2728_ = lean_ctor_get(v___x_2727_, 0);
v_isSharedCheck_2735_ = !lean_is_exclusive(v___x_2727_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2730_ = v___x_2727_;
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_a_2728_);
lean_dec(v___x_2727_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___x_2733_; 
if (v_isShared_2731_ == 0)
{
v___x_2733_ = v___x_2730_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_a_2728_);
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
lean_object* v_a_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2743_; 
lean_dec_ref(v_b_2710_);
lean_dec_ref(v_v_2709_);
lean_dec_ref(v_t_2708_);
lean_dec(v_x_2707_);
v_a_2736_ = lean_ctor_get(v___x_2726_, 0);
v_isSharedCheck_2743_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2743_ == 0)
{
v___x_2738_ = v___x_2726_;
v_isShared_2739_ = v_isSharedCheck_2743_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_a_2736_);
lean_dec(v___x_2726_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2743_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v___x_2741_; 
if (v_isShared_2739_ == 0)
{
v___x_2741_ = v___x_2738_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v_a_2736_);
v___x_2741_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
return v___x_2741_;
}
}
}
}
else
{
lean_object* v_a_2744_; lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2751_; 
lean_dec_ref(v_b_2710_);
lean_dec_ref(v_v_2709_);
lean_dec_ref(v_t_2708_);
lean_dec(v_x_2707_);
v_a_2744_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2751_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2751_ == 0)
{
v___x_2746_ = v___x_2725_;
v_isShared_2747_ = v_isSharedCheck_2751_;
goto v_resetjp_2745_;
}
else
{
lean_inc(v_a_2744_);
lean_dec(v___x_2725_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2751_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
lean_object* v___x_2749_; 
if (v_isShared_2747_ == 0)
{
v___x_2749_ = v___x_2746_;
goto v_reusejp_2748_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v_a_2744_);
v___x_2749_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2748_;
}
v_reusejp_2748_:
{
return v___x_2749_;
}
}
}
}
v___jp_2719_:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2721_ = l_Lean_Expr_letE___override(v_x_2707_, v_t_2708_, v_v_2709_, v_b_2710_, v_nondep_2711_);
v___x_2722_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2721_, v___y_2720_);
return v___x_2722_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg___boxed(lean_object* v_x_2752_, lean_object* v_t_2753_, lean_object* v_v_2754_, lean_object* v_b_2755_, lean_object* v_nondep_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_){
_start:
{
uint8_t v_nondep_boxed_2764_; lean_object* v_res_2765_; 
v_nondep_boxed_2764_ = lean_unbox(v_nondep_2756_);
v_res_2765_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_x_2752_, v_t_2753_, v_v_2754_, v_b_2755_, v_nondep_boxed_2764_, v___y_2757_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_);
lean_dec(v___y_2762_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2760_);
lean_dec_ref(v___y_2759_);
lean_dec(v___y_2758_);
lean_dec_ref(v___y_2757_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6(lean_object* v_x_2766_, lean_object* v_t_2767_, lean_object* v_v_2768_, lean_object* v_b_2769_, uint8_t v_nondep_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_){
_start:
{
lean_object* v___x_2779_; 
v___x_2779_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_x_2766_, v_t_2767_, v_v_2768_, v_b_2769_, v_nondep_2770_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_);
return v___x_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___boxed(lean_object* v_x_2780_, lean_object* v_t_2781_, lean_object* v_v_2782_, lean_object* v_b_2783_, lean_object* v_nondep_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_){
_start:
{
uint8_t v_nondep_boxed_2793_; lean_object* v_res_2794_; 
v_nondep_boxed_2793_ = lean_unbox(v_nondep_2784_);
v_res_2794_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6(v_x_2780_, v_t_2781_, v_v_2782_, v_b_2783_, v_nondep_boxed_2793_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2791_);
lean_dec(v___y_2791_);
lean_dec_ref(v___y_2790_);
lean_dec(v___y_2789_);
lean_dec_ref(v___y_2788_);
lean_dec(v___y_2787_);
lean_dec_ref(v___y_2786_);
lean_dec(v___y_2785_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(lean_object* v_a_2795_, lean_object* v_x_2796_){
_start:
{
if (!lean_is_scalar(v_x_2796_))
{
lean_object* v_key_2798_; lean_object* v_value_2799_; lean_object* v_tail_2800_; uint8_t v___x_2801_; 
v_key_2798_ = lean_ctor_get(v_x_2796_, 0);
v_value_2799_ = lean_ctor_get(v_x_2796_, 1);
v_tail_2800_ = lean_ctor_get(v_x_2796_, 2);
v___x_2801_ = l_Lean_instBEqFVarId_beq(v_key_2798_, v_a_2795_);
if (v___x_2801_ == 0)
{
v_x_2796_ = v_tail_2800_;
goto _start;
}
else
{
lean_object* v___x_2803_; 
lean_inc(v_value_2799_);
v___x_2803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2803_, 0, v_value_2799_);
return v___x_2803_;
}
}
else
{
lean_object* v___x_2797_; 
v___x_2797_ = lean_box(0);
return v___x_2797_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg___boxed(lean_object* v_a_2804_, lean_object* v_x_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(v_a_2804_, v_x_2805_);
lean_dec(v_x_2805_);
lean_dec(v_a_2804_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(lean_object* v_m_2807_, lean_object* v_a_2808_){
_start:
{
lean_object* v_buckets_2809_; lean_object* v___x_2810_; uint64_t v___x_2811_; uint64_t v___x_2812_; uint64_t v___x_2813_; uint64_t v_fold_2814_; uint64_t v___x_2815_; uint64_t v___x_2816_; uint64_t v___x_2817_; size_t v___x_2818_; size_t v___x_2819_; size_t v___x_2820_; size_t v___x_2821_; size_t v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; 
v_buckets_2809_ = lean_ctor_get(v_m_2807_, 1);
v___x_2810_ = lean_array_get_size(v_buckets_2809_);
v___x_2811_ = l_Lean_instHashableFVarId_hash(v_a_2808_);
v___x_2812_ = 32ULL;
v___x_2813_ = lean_uint64_shift_right(v___x_2811_, v___x_2812_);
v_fold_2814_ = lean_uint64_xor(v___x_2811_, v___x_2813_);
v___x_2815_ = 16ULL;
v___x_2816_ = lean_uint64_shift_right(v_fold_2814_, v___x_2815_);
v___x_2817_ = lean_uint64_xor(v_fold_2814_, v___x_2816_);
v___x_2818_ = lean_uint64_to_usize(v___x_2817_);
v___x_2819_ = lean_usize_of_nat(v___x_2810_);
v___x_2820_ = ((size_t)1ULL);
v___x_2821_ = lean_usize_sub(v___x_2819_, v___x_2820_);
v___x_2822_ = lean_usize_land(v___x_2818_, v___x_2821_);
v___x_2823_ = lean_array_uget_borrowed(v_buckets_2809_, v___x_2822_);
v___x_2824_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(v_a_2808_, v___x_2823_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg___boxed(lean_object* v_m_2825_, lean_object* v_a_2826_){
_start:
{
lean_object* v_res_2827_; 
v_res_2827_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v_m_2825_, v_a_2826_);
lean_dec(v_a_2826_);
lean_dec_ref(v_m_2825_);
return v_res_2827_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2(void){
_start:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; 
v___x_2830_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__1));
v___x_2831_ = lean_unsigned_to_nat(10u);
v___x_2832_ = lean_unsigned_to_nat(236u);
v___x_2833_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__0));
v___x_2834_ = ((lean_object*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_visit___closed__0));
v___x_2835_ = l_mkPanicMessageWithDecl(v___x_2834_, v___x_2833_, v___x_2832_, v___x_2831_, v___x_2830_);
return v___x_2835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(lean_object* v___x_2836_, lean_object* v_i_2837_, lean_object* v_e_2838_, lean_object* v_offset_2839_, lean_object* v_a_2840_, uint8_t v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_){
_start:
{
switch(lean_ptr_tag(v_e_2838_))
{
case 5:
{
lean_object* v_fn_2844_; lean_object* v_arg_2845_; lean_object* v___x_2846_; 
v_fn_2844_ = lean_ctor_get(v_e_2838_, 0);
v_arg_2845_ = lean_ctor_get(v_e_2838_, 1);
lean_inc(v_offset_2839_);
lean_inc_ref(v_fn_2844_);
v___x_2846_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_fn_2844_, v_offset_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_);
if (lean_ptr_tag(v___x_2846_) == 0)
{
lean_object* v_a_2847_; lean_object* v_a_2848_; lean_object* v_fst_2849_; lean_object* v_snd_2850_; lean_object* v___x_2851_; 
v_a_2847_ = lean_ctor_get(v___x_2846_, 0);
lean_inc(v_a_2847_);
v_a_2848_ = lean_ctor_get(v___x_2846_, 1);
lean_inc(v_a_2848_);
lean_dec_ref_known(v___x_2846_, 2);
v_fst_2849_ = lean_ctor_get(v_a_2847_, 0);
lean_inc(v_fst_2849_);
v_snd_2850_ = lean_ctor_get(v_a_2847_, 1);
lean_inc(v_snd_2850_);
lean_dec(v_a_2847_);
lean_inc_ref(v_arg_2845_);
v___x_2851_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_arg_2845_, v_offset_2839_, v_snd_2850_, v_a_2841_, v_a_2842_, v_a_2848_);
if (lean_ptr_tag(v___x_2851_) == 0)
{
lean_object* v_a_2852_; lean_object* v_a_2853_; lean_object* v___x_2855_; uint8_t v_isShared_2856_; uint8_t v_isSharedCheck_2877_; 
v_a_2852_ = lean_ctor_get(v___x_2851_, 0);
v_a_2853_ = lean_ctor_get(v___x_2851_, 1);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2851_);
if (v_isSharedCheck_2877_ == 0)
{
v___x_2855_ = v___x_2851_;
v_isShared_2856_ = v_isSharedCheck_2877_;
goto v_resetjp_2854_;
}
else
{
lean_inc(v_a_2853_);
lean_inc(v_a_2852_);
lean_dec(v___x_2851_);
v___x_2855_ = lean_box(0);
v_isShared_2856_ = v_isSharedCheck_2877_;
goto v_resetjp_2854_;
}
v_resetjp_2854_:
{
lean_object* v_fst_2857_; lean_object* v_snd_2858_; lean_object* v___x_2860_; uint8_t v_isShared_2861_; uint8_t v_isSharedCheck_2876_; 
v_fst_2857_ = lean_ctor_get(v_a_2852_, 0);
v_snd_2858_ = lean_ctor_get(v_a_2852_, 1);
v_isSharedCheck_2876_ = !lean_is_exclusive(v_a_2852_);
if (v_isSharedCheck_2876_ == 0)
{
v___x_2860_ = v_a_2852_;
v_isShared_2861_ = v_isSharedCheck_2876_;
goto v_resetjp_2859_;
}
else
{
lean_inc(v_snd_2858_);
lean_inc(v_fst_2857_);
lean_dec(v_a_2852_);
v___x_2860_ = lean_box(0);
v_isShared_2861_ = v_isSharedCheck_2876_;
goto v_resetjp_2859_;
}
v_resetjp_2859_:
{
size_t v___x_2862_; size_t v___x_2863_; uint8_t v___x_2864_; 
v___x_2862_ = lean_ptr_addr(v_fn_2844_);
v___x_2863_ = lean_ptr_addr(v_fst_2849_);
v___x_2864_ = lean_usize_dec_eq(v___x_2862_, v___x_2863_);
if (v___x_2864_ == 0)
{
lean_object* v___x_2865_; 
lean_del_object(v___x_2860_);
lean_del_object(v___x_2855_);
lean_dec_ref_known(v_e_2838_, 2);
v___x_2865_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_2849_, v_fst_2857_, v_snd_2858_, v_a_2841_, v_a_2842_, v_a_2853_);
return v___x_2865_;
}
else
{
size_t v___x_2866_; size_t v___x_2867_; uint8_t v___x_2868_; 
v___x_2866_ = lean_ptr_addr(v_arg_2845_);
v___x_2867_ = lean_ptr_addr(v_fst_2857_);
v___x_2868_ = lean_usize_dec_eq(v___x_2866_, v___x_2867_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; 
lean_del_object(v___x_2860_);
lean_del_object(v___x_2855_);
lean_dec_ref_known(v_e_2838_, 2);
v___x_2869_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__1(v_fst_2849_, v_fst_2857_, v_snd_2858_, v_a_2841_, v_a_2842_, v_a_2853_);
return v___x_2869_;
}
else
{
lean_object* v___x_2871_; 
lean_dec(v_fst_2857_);
lean_dec(v_fst_2849_);
if (v_isShared_2861_ == 0)
{
lean_ctor_set(v___x_2860_, 0, v_e_2838_);
v___x_2871_ = v___x_2860_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v_e_2838_);
lean_ctor_set(v_reuseFailAlloc_2875_, 1, v_snd_2858_);
v___x_2871_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
lean_object* v___x_2873_; 
if (v_isShared_2856_ == 0)
{
lean_ctor_set(v___x_2855_, 0, v___x_2871_);
v___x_2873_ = v___x_2855_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v___x_2871_);
lean_ctor_set(v_reuseFailAlloc_2874_, 1, v_a_2853_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2849_);
lean_dec_ref_known(v_e_2838_, 2);
return v___x_2851_;
}
}
else
{
lean_dec_ref_known(v_e_2838_, 2);
lean_dec(v_offset_2839_);
return v___x_2846_;
}
}
case 6:
{
lean_object* v_binderName_2878_; lean_object* v_binderType_2879_; lean_object* v_body_2880_; uint8_t v_binderInfo_2881_; lean_object* v___x_2882_; 
v_binderName_2878_ = lean_ctor_get(v_e_2838_, 0);
v_binderType_2879_ = lean_ctor_get(v_e_2838_, 1);
v_body_2880_ = lean_ctor_get(v_e_2838_, 2);
v_binderInfo_2881_ = lean_ctor_get_uint8(v_e_2838_, sizeof(void*)*3 + 8);
lean_inc(v_offset_2839_);
lean_inc_ref(v_binderType_2879_);
v___x_2882_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_binderType_2879_, v_offset_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_);
if (lean_ptr_tag(v___x_2882_) == 0)
{
lean_object* v_a_2883_; lean_object* v_a_2884_; lean_object* v_fst_2885_; lean_object* v_snd_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v_a_2883_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_a_2883_);
v_a_2884_ = lean_ctor_get(v___x_2882_, 1);
lean_inc(v_a_2884_);
lean_dec_ref_known(v___x_2882_, 2);
v_fst_2885_ = lean_ctor_get(v_a_2883_, 0);
lean_inc(v_fst_2885_);
v_snd_2886_ = lean_ctor_get(v_a_2883_, 1);
lean_inc(v_snd_2886_);
lean_dec(v_a_2883_);
v___x_2887_ = lean_unsigned_to_nat(1u);
v___x_2888_ = lean_nat_add(v_offset_2839_, v___x_2887_);
lean_dec(v_offset_2839_);
lean_inc_ref(v_body_2880_);
v___x_2889_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_body_2880_, v___x_2888_, v_snd_2886_, v_a_2841_, v_a_2842_, v_a_2884_);
if (lean_ptr_tag(v___x_2889_) == 0)
{
lean_object* v_a_2890_; lean_object* v_a_2891_; lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_2915_; 
v_a_2890_ = lean_ctor_get(v___x_2889_, 0);
v_a_2891_ = lean_ctor_get(v___x_2889_, 1);
v_isSharedCheck_2915_ = !lean_is_exclusive(v___x_2889_);
if (v_isSharedCheck_2915_ == 0)
{
v___x_2893_ = v___x_2889_;
v_isShared_2894_ = v_isSharedCheck_2915_;
goto v_resetjp_2892_;
}
else
{
lean_inc(v_a_2891_);
lean_inc(v_a_2890_);
lean_dec(v___x_2889_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_2915_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
lean_object* v_fst_2895_; lean_object* v_snd_2896_; lean_object* v___x_2898_; uint8_t v_isShared_2899_; uint8_t v_isSharedCheck_2914_; 
v_fst_2895_ = lean_ctor_get(v_a_2890_, 0);
v_snd_2896_ = lean_ctor_get(v_a_2890_, 1);
v_isSharedCheck_2914_ = !lean_is_exclusive(v_a_2890_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2898_ = v_a_2890_;
v_isShared_2899_ = v_isSharedCheck_2914_;
goto v_resetjp_2897_;
}
else
{
lean_inc(v_snd_2896_);
lean_inc(v_fst_2895_);
lean_dec(v_a_2890_);
v___x_2898_ = lean_box(0);
v_isShared_2899_ = v_isSharedCheck_2914_;
goto v_resetjp_2897_;
}
v_resetjp_2897_:
{
size_t v___x_2900_; size_t v___x_2901_; uint8_t v___x_2902_; 
v___x_2900_ = lean_ptr_addr(v_binderType_2879_);
v___x_2901_ = lean_ptr_addr(v_fst_2885_);
v___x_2902_ = lean_usize_dec_eq(v___x_2900_, v___x_2901_);
if (v___x_2902_ == 0)
{
lean_object* v___x_2903_; 
lean_inc(v_binderName_2878_);
lean_del_object(v___x_2898_);
lean_del_object(v___x_2893_);
lean_dec_ref_known(v_e_2838_, 3);
v___x_2903_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_2878_, v_binderInfo_2881_, v_fst_2885_, v_fst_2895_, v_snd_2896_, v_a_2841_, v_a_2842_, v_a_2891_);
return v___x_2903_;
}
else
{
size_t v___x_2904_; size_t v___x_2905_; uint8_t v___x_2906_; 
v___x_2904_ = lean_ptr_addr(v_body_2880_);
v___x_2905_ = lean_ptr_addr(v_fst_2895_);
v___x_2906_ = lean_usize_dec_eq(v___x_2904_, v___x_2905_);
if (v___x_2906_ == 0)
{
lean_object* v___x_2907_; 
lean_inc(v_binderName_2878_);
lean_del_object(v___x_2898_);
lean_del_object(v___x_2893_);
lean_dec_ref_known(v_e_2838_, 3);
v___x_2907_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__2(v_binderName_2878_, v_binderInfo_2881_, v_fst_2885_, v_fst_2895_, v_snd_2896_, v_a_2841_, v_a_2842_, v_a_2891_);
return v___x_2907_;
}
else
{
lean_object* v___x_2909_; 
lean_dec(v_fst_2895_);
lean_dec(v_fst_2885_);
if (v_isShared_2899_ == 0)
{
lean_ctor_set(v___x_2898_, 0, v_e_2838_);
v___x_2909_ = v___x_2898_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v_e_2838_);
lean_ctor_set(v_reuseFailAlloc_2913_, 1, v_snd_2896_);
v___x_2909_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
lean_object* v___x_2911_; 
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 0, v___x_2909_);
v___x_2911_ = v___x_2893_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v___x_2909_);
lean_ctor_set(v_reuseFailAlloc_2912_, 1, v_a_2891_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2885_);
lean_dec_ref_known(v_e_2838_, 3);
return v___x_2889_;
}
}
else
{
lean_dec_ref_known(v_e_2838_, 3);
lean_dec(v_offset_2839_);
return v___x_2882_;
}
}
case 7:
{
lean_object* v_binderName_2916_; lean_object* v_binderType_2917_; lean_object* v_body_2918_; uint8_t v_binderInfo_2919_; lean_object* v___x_2920_; 
v_binderName_2916_ = lean_ctor_get(v_e_2838_, 0);
v_binderType_2917_ = lean_ctor_get(v_e_2838_, 1);
v_body_2918_ = lean_ctor_get(v_e_2838_, 2);
v_binderInfo_2919_ = lean_ctor_get_uint8(v_e_2838_, sizeof(void*)*3 + 8);
lean_inc(v_offset_2839_);
lean_inc_ref(v_binderType_2917_);
v___x_2920_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_binderType_2917_, v_offset_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_);
if (lean_ptr_tag(v___x_2920_) == 0)
{
lean_object* v_a_2921_; lean_object* v_a_2922_; lean_object* v_fst_2923_; lean_object* v_snd_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; 
v_a_2921_ = lean_ctor_get(v___x_2920_, 0);
lean_inc(v_a_2921_);
v_a_2922_ = lean_ctor_get(v___x_2920_, 1);
lean_inc(v_a_2922_);
lean_dec_ref_known(v___x_2920_, 2);
v_fst_2923_ = lean_ctor_get(v_a_2921_, 0);
lean_inc(v_fst_2923_);
v_snd_2924_ = lean_ctor_get(v_a_2921_, 1);
lean_inc(v_snd_2924_);
lean_dec(v_a_2921_);
v___x_2925_ = lean_unsigned_to_nat(1u);
v___x_2926_ = lean_nat_add(v_offset_2839_, v___x_2925_);
lean_dec(v_offset_2839_);
lean_inc_ref(v_body_2918_);
v___x_2927_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_body_2918_, v___x_2926_, v_snd_2924_, v_a_2841_, v_a_2842_, v_a_2922_);
if (lean_ptr_tag(v___x_2927_) == 0)
{
lean_object* v_a_2928_; lean_object* v_a_2929_; lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_2953_; 
v_a_2928_ = lean_ctor_get(v___x_2927_, 0);
v_a_2929_ = lean_ctor_get(v___x_2927_, 1);
v_isSharedCheck_2953_ = !lean_is_exclusive(v___x_2927_);
if (v_isSharedCheck_2953_ == 0)
{
v___x_2931_ = v___x_2927_;
v_isShared_2932_ = v_isSharedCheck_2953_;
goto v_resetjp_2930_;
}
else
{
lean_inc(v_a_2929_);
lean_inc(v_a_2928_);
lean_dec(v___x_2927_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_2953_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v_fst_2933_; lean_object* v_snd_2934_; lean_object* v___x_2936_; uint8_t v_isShared_2937_; uint8_t v_isSharedCheck_2952_; 
v_fst_2933_ = lean_ctor_get(v_a_2928_, 0);
v_snd_2934_ = lean_ctor_get(v_a_2928_, 1);
v_isSharedCheck_2952_ = !lean_is_exclusive(v_a_2928_);
if (v_isSharedCheck_2952_ == 0)
{
v___x_2936_ = v_a_2928_;
v_isShared_2937_ = v_isSharedCheck_2952_;
goto v_resetjp_2935_;
}
else
{
lean_inc(v_snd_2934_);
lean_inc(v_fst_2933_);
lean_dec(v_a_2928_);
v___x_2936_ = lean_box(0);
v_isShared_2937_ = v_isSharedCheck_2952_;
goto v_resetjp_2935_;
}
v_resetjp_2935_:
{
size_t v___x_2938_; size_t v___x_2939_; uint8_t v___x_2940_; 
v___x_2938_ = lean_ptr_addr(v_binderType_2917_);
v___x_2939_ = lean_ptr_addr(v_fst_2923_);
v___x_2940_ = lean_usize_dec_eq(v___x_2938_, v___x_2939_);
if (v___x_2940_ == 0)
{
lean_object* v___x_2941_; 
lean_inc(v_binderName_2916_);
lean_del_object(v___x_2936_);
lean_del_object(v___x_2931_);
lean_dec_ref_known(v_e_2838_, 3);
v___x_2941_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_2916_, v_binderInfo_2919_, v_fst_2923_, v_fst_2933_, v_snd_2934_, v_a_2841_, v_a_2842_, v_a_2929_);
return v___x_2941_;
}
else
{
size_t v___x_2942_; size_t v___x_2943_; uint8_t v___x_2944_; 
v___x_2942_ = lean_ptr_addr(v_body_2918_);
v___x_2943_ = lean_ptr_addr(v_fst_2933_);
v___x_2944_ = lean_usize_dec_eq(v___x_2942_, v___x_2943_);
if (v___x_2944_ == 0)
{
lean_object* v___x_2945_; 
lean_inc(v_binderName_2916_);
lean_del_object(v___x_2936_);
lean_del_object(v___x_2931_);
lean_dec_ref_known(v_e_2838_, 3);
v___x_2945_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__3(v_binderName_2916_, v_binderInfo_2919_, v_fst_2923_, v_fst_2933_, v_snd_2934_, v_a_2841_, v_a_2842_, v_a_2929_);
return v___x_2945_;
}
else
{
lean_object* v___x_2947_; 
lean_dec(v_fst_2933_);
lean_dec(v_fst_2923_);
if (v_isShared_2937_ == 0)
{
lean_ctor_set(v___x_2936_, 0, v_e_2838_);
v___x_2947_ = v___x_2936_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v_e_2838_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v_snd_2934_);
v___x_2947_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
lean_object* v___x_2949_; 
if (v_isShared_2932_ == 0)
{
lean_ctor_set(v___x_2931_, 0, v___x_2947_);
v___x_2949_ = v___x_2931_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v___x_2947_);
lean_ctor_set(v_reuseFailAlloc_2950_, 1, v_a_2929_);
v___x_2949_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
return v___x_2949_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_2923_);
lean_dec_ref_known(v_e_2838_, 3);
return v___x_2927_;
}
}
else
{
lean_dec_ref_known(v_e_2838_, 3);
lean_dec(v_offset_2839_);
return v___x_2920_;
}
}
case 8:
{
lean_object* v_declName_2954_; lean_object* v_type_2955_; lean_object* v_value_2956_; lean_object* v_body_2957_; uint8_t v_nondep_2958_; lean_object* v___x_2959_; 
v_declName_2954_ = lean_ctor_get(v_e_2838_, 0);
v_type_2955_ = lean_ctor_get(v_e_2838_, 1);
v_value_2956_ = lean_ctor_get(v_e_2838_, 2);
v_body_2957_ = lean_ctor_get(v_e_2838_, 3);
v_nondep_2958_ = lean_ctor_get_uint8(v_e_2838_, sizeof(void*)*4 + 8);
lean_inc(v_offset_2839_);
lean_inc_ref(v_type_2955_);
v___x_2959_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_type_2955_, v_offset_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_);
if (lean_ptr_tag(v___x_2959_) == 0)
{
lean_object* v_a_2960_; lean_object* v_a_2961_; lean_object* v_fst_2962_; lean_object* v_snd_2963_; lean_object* v___x_2964_; 
v_a_2960_ = lean_ctor_get(v___x_2959_, 0);
lean_inc(v_a_2960_);
v_a_2961_ = lean_ctor_get(v___x_2959_, 1);
lean_inc(v_a_2961_);
lean_dec_ref_known(v___x_2959_, 2);
v_fst_2962_ = lean_ctor_get(v_a_2960_, 0);
lean_inc(v_fst_2962_);
v_snd_2963_ = lean_ctor_get(v_a_2960_, 1);
lean_inc(v_snd_2963_);
lean_dec(v_a_2960_);
lean_inc(v_offset_2839_);
lean_inc_ref(v_value_2956_);
v___x_2964_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_value_2956_, v_offset_2839_, v_snd_2963_, v_a_2841_, v_a_2842_, v_a_2961_);
if (lean_ptr_tag(v___x_2964_) == 0)
{
lean_object* v_a_2965_; lean_object* v_a_2966_; lean_object* v_fst_2967_; lean_object* v_snd_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; 
v_a_2965_ = lean_ctor_get(v___x_2964_, 0);
lean_inc(v_a_2965_);
v_a_2966_ = lean_ctor_get(v___x_2964_, 1);
lean_inc(v_a_2966_);
lean_dec_ref_known(v___x_2964_, 2);
v_fst_2967_ = lean_ctor_get(v_a_2965_, 0);
lean_inc(v_fst_2967_);
v_snd_2968_ = lean_ctor_get(v_a_2965_, 1);
lean_inc(v_snd_2968_);
lean_dec(v_a_2965_);
v___x_2969_ = lean_unsigned_to_nat(1u);
v___x_2970_ = lean_nat_add(v_offset_2839_, v___x_2969_);
lean_dec(v_offset_2839_);
lean_inc_ref(v_body_2957_);
v___x_2971_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_body_2957_, v___x_2970_, v_snd_2968_, v_a_2841_, v_a_2842_, v_a_2966_);
if (lean_ptr_tag(v___x_2971_) == 0)
{
lean_object* v_a_2972_; lean_object* v_a_2973_; lean_object* v___x_2975_; uint8_t v_isShared_2976_; uint8_t v_isSharedCheck_3001_; 
v_a_2972_ = lean_ctor_get(v___x_2971_, 0);
v_a_2973_ = lean_ctor_get(v___x_2971_, 1);
v_isSharedCheck_3001_ = !lean_is_exclusive(v___x_2971_);
if (v_isSharedCheck_3001_ == 0)
{
v___x_2975_ = v___x_2971_;
v_isShared_2976_ = v_isSharedCheck_3001_;
goto v_resetjp_2974_;
}
else
{
lean_inc(v_a_2973_);
lean_inc(v_a_2972_);
lean_dec(v___x_2971_);
v___x_2975_ = lean_box(0);
v_isShared_2976_ = v_isSharedCheck_3001_;
goto v_resetjp_2974_;
}
v_resetjp_2974_:
{
lean_object* v_fst_2977_; lean_object* v_snd_2978_; lean_object* v___x_2980_; uint8_t v_isShared_2981_; uint8_t v_isSharedCheck_3000_; 
v_fst_2977_ = lean_ctor_get(v_a_2972_, 0);
v_snd_2978_ = lean_ctor_get(v_a_2972_, 1);
v_isSharedCheck_3000_ = !lean_is_exclusive(v_a_2972_);
if (v_isSharedCheck_3000_ == 0)
{
v___x_2980_ = v_a_2972_;
v_isShared_2981_ = v_isSharedCheck_3000_;
goto v_resetjp_2979_;
}
else
{
lean_inc(v_snd_2978_);
lean_inc(v_fst_2977_);
lean_dec(v_a_2972_);
v___x_2980_ = lean_box(0);
v_isShared_2981_ = v_isSharedCheck_3000_;
goto v_resetjp_2979_;
}
v_resetjp_2979_:
{
size_t v___x_2982_; size_t v___x_2983_; uint8_t v___x_2984_; 
v___x_2982_ = lean_ptr_addr(v_type_2955_);
v___x_2983_ = lean_ptr_addr(v_fst_2962_);
v___x_2984_ = lean_usize_dec_eq(v___x_2982_, v___x_2983_);
if (v___x_2984_ == 0)
{
lean_object* v___x_2985_; 
lean_inc(v_declName_2954_);
lean_del_object(v___x_2980_);
lean_del_object(v___x_2975_);
lean_dec_ref_known(v_e_2838_, 4);
v___x_2985_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_2954_, v_fst_2962_, v_fst_2967_, v_fst_2977_, v_nondep_2958_, v_snd_2978_, v_a_2841_, v_a_2842_, v_a_2973_);
return v___x_2985_;
}
else
{
size_t v___x_2986_; size_t v___x_2987_; uint8_t v___x_2988_; 
v___x_2986_ = lean_ptr_addr(v_value_2956_);
v___x_2987_ = lean_ptr_addr(v_fst_2967_);
v___x_2988_ = lean_usize_dec_eq(v___x_2986_, v___x_2987_);
if (v___x_2988_ == 0)
{
lean_object* v___x_2989_; 
lean_inc(v_declName_2954_);
lean_del_object(v___x_2980_);
lean_del_object(v___x_2975_);
lean_dec_ref_known(v_e_2838_, 4);
v___x_2989_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_2954_, v_fst_2962_, v_fst_2967_, v_fst_2977_, v_nondep_2958_, v_snd_2978_, v_a_2841_, v_a_2842_, v_a_2973_);
return v___x_2989_;
}
else
{
size_t v___x_2990_; size_t v___x_2991_; uint8_t v___x_2992_; 
v___x_2990_ = lean_ptr_addr(v_body_2957_);
v___x_2991_ = lean_ptr_addr(v_fst_2977_);
v___x_2992_ = lean_usize_dec_eq(v___x_2990_, v___x_2991_);
if (v___x_2992_ == 0)
{
lean_object* v___x_2993_; 
lean_inc(v_declName_2954_);
lean_del_object(v___x_2980_);
lean_del_object(v___x_2975_);
lean_dec_ref_known(v_e_2838_, 4);
v___x_2993_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__4(v_declName_2954_, v_fst_2962_, v_fst_2967_, v_fst_2977_, v_nondep_2958_, v_snd_2978_, v_a_2841_, v_a_2842_, v_a_2973_);
return v___x_2993_;
}
else
{
lean_object* v___x_2995_; 
lean_dec(v_fst_2977_);
lean_dec(v_fst_2967_);
lean_dec(v_fst_2962_);
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 0, v_e_2838_);
v___x_2995_ = v___x_2980_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v_e_2838_);
lean_ctor_set(v_reuseFailAlloc_2999_, 1, v_snd_2978_);
v___x_2995_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2997_; 
if (v_isShared_2976_ == 0)
{
lean_ctor_set(v___x_2975_, 0, v___x_2995_);
v___x_2997_ = v___x_2975_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v___x_2995_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_a_2973_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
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
lean_dec(v_fst_2967_);
lean_dec(v_fst_2962_);
lean_dec_ref_known(v_e_2838_, 4);
return v___x_2971_;
}
}
else
{
lean_dec(v_fst_2962_);
lean_dec_ref_known(v_e_2838_, 4);
lean_dec(v_offset_2839_);
return v___x_2964_;
}
}
else
{
lean_dec_ref_known(v_e_2838_, 4);
lean_dec(v_offset_2839_);
return v___x_2959_;
}
}
case 10:
{
lean_object* v_data_3002_; lean_object* v_expr_3003_; lean_object* v___x_3004_; 
v_data_3002_ = lean_ctor_get(v_e_2838_, 0);
v_expr_3003_ = lean_ctor_get(v_e_2838_, 1);
lean_inc_ref(v_expr_3003_);
v___x_3004_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_expr_3003_, v_offset_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_);
if (lean_ptr_tag(v___x_3004_) == 0)
{
lean_object* v_a_3005_; lean_object* v_a_3006_; lean_object* v___x_3008_; uint8_t v_isShared_3009_; uint8_t v_isSharedCheck_3026_; 
v_a_3005_ = lean_ctor_get(v___x_3004_, 0);
v_a_3006_ = lean_ctor_get(v___x_3004_, 1);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_3004_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3008_ = v___x_3004_;
v_isShared_3009_ = v_isSharedCheck_3026_;
goto v_resetjp_3007_;
}
else
{
lean_inc(v_a_3006_);
lean_inc(v_a_3005_);
lean_dec(v___x_3004_);
v___x_3008_ = lean_box(0);
v_isShared_3009_ = v_isSharedCheck_3026_;
goto v_resetjp_3007_;
}
v_resetjp_3007_:
{
lean_object* v_fst_3010_; lean_object* v_snd_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3025_; 
v_fst_3010_ = lean_ctor_get(v_a_3005_, 0);
v_snd_3011_ = lean_ctor_get(v_a_3005_, 1);
v_isSharedCheck_3025_ = !lean_is_exclusive(v_a_3005_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3013_ = v_a_3005_;
v_isShared_3014_ = v_isSharedCheck_3025_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_snd_3011_);
lean_inc(v_fst_3010_);
lean_dec(v_a_3005_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3025_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
size_t v___x_3015_; size_t v___x_3016_; uint8_t v___x_3017_; 
v___x_3015_ = lean_ptr_addr(v_expr_3003_);
v___x_3016_ = lean_ptr_addr(v_fst_3010_);
v___x_3017_ = lean_usize_dec_eq(v___x_3015_, v___x_3016_);
if (v___x_3017_ == 0)
{
lean_object* v___x_3018_; 
lean_inc(v_data_3002_);
lean_del_object(v___x_3013_);
lean_del_object(v___x_3008_);
lean_dec_ref_known(v_e_2838_, 2);
v___x_3018_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__5(v_data_3002_, v_fst_3010_, v_snd_3011_, v_a_2841_, v_a_2842_, v_a_3006_);
return v___x_3018_;
}
else
{
lean_object* v___x_3020_; 
lean_dec(v_fst_3010_);
if (v_isShared_3014_ == 0)
{
lean_ctor_set(v___x_3013_, 0, v_e_2838_);
v___x_3020_ = v___x_3013_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_e_2838_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v_snd_3011_);
v___x_3020_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
lean_object* v___x_3022_; 
if (v_isShared_3009_ == 0)
{
lean_ctor_set(v___x_3008_, 0, v___x_3020_);
v___x_3022_ = v___x_3008_;
goto v_reusejp_3021_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v___x_3020_);
lean_ctor_set(v_reuseFailAlloc_3023_, 1, v_a_3006_);
v___x_3022_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3021_;
}
v_reusejp_3021_:
{
return v___x_3022_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2838_, 2);
return v___x_3004_;
}
}
case 11:
{
lean_object* v_typeName_3027_; lean_object* v_idx_3028_; lean_object* v_struct_3029_; lean_object* v___x_3030_; 
v_typeName_3027_ = lean_ctor_get(v_e_2838_, 0);
v_idx_3028_ = lean_ctor_get(v_e_2838_, 1);
v_struct_3029_ = lean_ctor_get(v_e_2838_, 2);
lean_inc_ref(v_struct_3029_);
v___x_3030_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_2836_, v_i_2837_, v_struct_3029_, v_offset_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_);
if (lean_ptr_tag(v___x_3030_) == 0)
{
lean_object* v_a_3031_; lean_object* v_a_3032_; lean_object* v___x_3034_; uint8_t v_isShared_3035_; uint8_t v_isSharedCheck_3052_; 
v_a_3031_ = lean_ctor_get(v___x_3030_, 0);
v_a_3032_ = lean_ctor_get(v___x_3030_, 1);
v_isSharedCheck_3052_ = !lean_is_exclusive(v___x_3030_);
if (v_isSharedCheck_3052_ == 0)
{
v___x_3034_ = v___x_3030_;
v_isShared_3035_ = v_isSharedCheck_3052_;
goto v_resetjp_3033_;
}
else
{
lean_inc(v_a_3032_);
lean_inc(v_a_3031_);
lean_dec(v___x_3030_);
v___x_3034_ = lean_box(0);
v_isShared_3035_ = v_isSharedCheck_3052_;
goto v_resetjp_3033_;
}
v_resetjp_3033_:
{
lean_object* v_fst_3036_; lean_object* v_snd_3037_; lean_object* v___x_3039_; uint8_t v_isShared_3040_; uint8_t v_isSharedCheck_3051_; 
v_fst_3036_ = lean_ctor_get(v_a_3031_, 0);
v_snd_3037_ = lean_ctor_get(v_a_3031_, 1);
v_isSharedCheck_3051_ = !lean_is_exclusive(v_a_3031_);
if (v_isSharedCheck_3051_ == 0)
{
v___x_3039_ = v_a_3031_;
v_isShared_3040_ = v_isSharedCheck_3051_;
goto v_resetjp_3038_;
}
else
{
lean_inc(v_snd_3037_);
lean_inc(v_fst_3036_);
lean_dec(v_a_3031_);
v___x_3039_ = lean_box(0);
v_isShared_3040_ = v_isSharedCheck_3051_;
goto v_resetjp_3038_;
}
v_resetjp_3038_:
{
size_t v___x_3041_; size_t v___x_3042_; uint8_t v___x_3043_; 
v___x_3041_ = lean_ptr_addr(v_struct_3029_);
v___x_3042_ = lean_ptr_addr(v_fst_3036_);
v___x_3043_ = lean_usize_dec_eq(v___x_3041_, v___x_3042_);
if (v___x_3043_ == 0)
{
lean_object* v___x_3044_; 
lean_inc(v_idx_3028_);
lean_inc(v_typeName_3027_);
lean_del_object(v___x_3039_);
lean_del_object(v___x_3034_);
lean_dec_ref_known(v_e_2838_, 3);
v___x_3044_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__6(v_typeName_3027_, v_idx_3028_, v_fst_3036_, v_snd_3037_, v_a_2841_, v_a_2842_, v_a_3032_);
return v___x_3044_;
}
else
{
lean_object* v___x_3046_; 
lean_dec(v_fst_3036_);
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 0, v_e_2838_);
v___x_3046_ = v___x_3039_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3050_; 
v_reuseFailAlloc_3050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3050_, 0, v_e_2838_);
lean_ctor_set(v_reuseFailAlloc_3050_, 1, v_snd_3037_);
v___x_3046_ = v_reuseFailAlloc_3050_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
lean_object* v___x_3048_; 
if (v_isShared_3035_ == 0)
{
lean_ctor_set(v___x_3034_, 0, v___x_3046_);
v___x_3048_ = v___x_3034_;
goto v_reusejp_3047_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v___x_3046_);
lean_ctor_set(v_reuseFailAlloc_3049_, 1, v_a_3032_);
v___x_3048_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3047_;
}
v_reusejp_3047_:
{
return v___x_3048_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2838_, 3);
return v___x_3030_;
}
}
default: 
{
lean_object* v___x_3053_; lean_object* v___x_3054_; 
lean_dec(v_offset_2839_);
lean_dec_ref(v_e_2838_);
v___x_3053_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0___closed__3);
v___x_3054_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__7(v___x_3053_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_);
return v___x_3054_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(lean_object* v___x_3055_, lean_object* v_i_3056_, lean_object* v_e_3057_, lean_object* v_offset_3058_, lean_object* v_a_3059_, uint8_t v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_){
_start:
{
lean_object* v_key_3063_; lean_object* v_a_3065_; lean_object* v___x_3078_; 
lean_inc(v_offset_3058_);
lean_inc_ref(v_e_3057_);
v_key_3063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_3063_, 0, v_e_3057_);
lean_ctor_set(v_key_3063_, 1, v_offset_3058_);
v___x_3078_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__0_spec__0_spec__2___redArg(v_a_3059_, v_key_3063_);
if (lean_obj_tag(v___x_3078_) == 1)
{
lean_object* v_val_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
lean_dec_ref_known(v_key_3063_, 2);
lean_dec(v_offset_3058_);
lean_dec_ref(v_e_3057_);
v_val_3079_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_val_3079_);
lean_dec_ref_known(v___x_3078_, 1);
v___x_3080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3080_, 0, v_val_3079_);
lean_ctor_set(v___x_3080_, 1, v_a_3059_);
v___x_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3080_);
lean_ctor_set(v___x_3081_, 1, v_a_3062_);
return v___x_3081_;
}
else
{
lean_dec(v___x_3078_);
switch(lean_ptr_tag(v_e_3057_))
{
case 1:
{
lean_object* v_fvarId_3082_; lean_object* v___x_3083_; 
v_fvarId_3082_ = lean_ctor_get(v_e_3057_, 0);
v___x_3083_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v___x_3055_, v_fvarId_3082_);
if (lean_obj_tag(v___x_3083_) == 1)
{
lean_object* v_val_3084_; uint8_t v___x_3085_; 
v_val_3084_ = lean_ctor_get(v___x_3083_, 0);
lean_inc(v_val_3084_);
lean_dec_ref_known(v___x_3083_, 1);
v___x_3085_ = lean_nat_dec_lt(v_val_3084_, v_i_3056_);
if (v___x_3085_ == 0)
{
lean_object* v___x_3086_; lean_object* v___x_3087_; 
lean_dec(v_val_3084_);
v___x_3086_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2);
v___x_3087_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v___x_3086_, v_a_3060_, v_a_3061_, v_a_3062_);
if (lean_ptr_tag(v___x_3087_) == 0)
{
lean_object* v_a_3088_; 
v_a_3088_ = lean_ctor_get(v___x_3087_, 0);
if (lean_obj_tag(v_a_3088_) == 1)
{
lean_object* v_a_3089_; lean_object* v_val_3090_; lean_object* v___x_3091_; 
lean_inc_ref(v_a_3088_);
lean_dec_ref_known(v_e_3057_, 1);
lean_dec(v_offset_3058_);
v_a_3089_ = lean_ctor_get(v___x_3087_, 1);
lean_inc(v_a_3089_);
lean_dec_ref_known(v___x_3087_, 2);
v_val_3090_ = lean_ctor_get(v_a_3088_, 0);
lean_inc(v_val_3090_);
lean_dec_ref_known(v_a_3088_, 1);
v___x_3091_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_val_3090_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3089_);
return v___x_3091_;
}
else
{
lean_object* v_a_3092_; 
v_a_3092_ = lean_ctor_get(v___x_3087_, 1);
lean_inc(v_a_3092_);
lean_dec_ref_known(v___x_3087_, 2);
v_a_3065_ = v_a_3092_;
goto v___jp_3064_;
}
}
else
{
lean_object* v_a_3093_; lean_object* v_a_3094_; lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3101_; 
lean_dec_ref_known(v_e_3057_, 1);
lean_dec_ref_known(v_key_3063_, 2);
lean_dec_ref(v_a_3059_);
lean_dec(v_offset_3058_);
v_a_3093_ = lean_ctor_get(v___x_3087_, 0);
v_a_3094_ = lean_ctor_get(v___x_3087_, 1);
v_isSharedCheck_3101_ = !lean_is_exclusive(v___x_3087_);
if (v_isSharedCheck_3101_ == 0)
{
v___x_3096_ = v___x_3087_;
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
else
{
lean_inc(v_a_3094_);
lean_inc(v_a_3093_);
lean_dec(v___x_3087_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
lean_object* v___x_3099_; 
if (v_isShared_3097_ == 0)
{
v___x_3099_ = v___x_3096_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v_a_3093_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v_a_3094_);
v___x_3099_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
return v___x_3099_;
}
}
}
}
else
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; 
lean_dec_ref_known(v_e_3057_, 1);
v___x_3102_ = lean_nat_add(v_offset_3058_, v_i_3056_);
lean_dec(v_offset_3058_);
v___x_3103_ = lean_nat_sub(v___x_3102_, v_val_3084_);
lean_dec(v_val_3084_);
lean_dec(v___x_3102_);
v___x_3104_ = lean_unsigned_to_nat(1u);
v___x_3105_ = lean_nat_sub(v___x_3103_, v___x_3104_);
lean_dec(v___x_3103_);
v___x_3106_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v___x_3105_, v_a_3062_);
if (lean_ptr_tag(v___x_3106_) == 0)
{
lean_object* v_a_3107_; lean_object* v_a_3108_; lean_object* v___x_3109_; 
v_a_3107_ = lean_ctor_get(v___x_3106_, 0);
lean_inc(v_a_3107_);
v_a_3108_ = lean_ctor_get(v___x_3106_, 1);
lean_inc(v_a_3108_);
lean_dec_ref_known(v___x_3106_, 2);
v___x_3109_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_a_3107_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3108_);
return v___x_3109_;
}
else
{
lean_object* v_a_3110_; lean_object* v_a_3111_; lean_object* v___x_3113_; uint8_t v_isShared_3114_; uint8_t v_isSharedCheck_3118_; 
lean_dec_ref_known(v_key_3063_, 2);
lean_dec_ref(v_a_3059_);
v_a_3110_ = lean_ctor_get(v___x_3106_, 0);
v_a_3111_ = lean_ctor_get(v___x_3106_, 1);
v_isSharedCheck_3118_ = !lean_is_exclusive(v___x_3106_);
if (v_isSharedCheck_3118_ == 0)
{
v___x_3113_ = v___x_3106_;
v_isShared_3114_ = v_isSharedCheck_3118_;
goto v_resetjp_3112_;
}
else
{
lean_inc(v_a_3111_);
lean_inc(v_a_3110_);
lean_dec(v___x_3106_);
v___x_3113_ = lean_box(0);
v_isShared_3114_ = v_isSharedCheck_3118_;
goto v_resetjp_3112_;
}
v_resetjp_3112_:
{
lean_object* v___x_3116_; 
if (v_isShared_3114_ == 0)
{
v___x_3116_ = v___x_3113_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v_a_3110_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v_a_3111_);
v___x_3116_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
return v___x_3116_;
}
}
}
}
}
else
{
lean_object* v___x_3119_; 
lean_dec(v___x_3083_);
lean_dec(v_offset_3058_);
v___x_3119_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
return v___x_3119_;
}
}
case 9:
{
lean_object* v___x_3120_; 
lean_dec(v_offset_3058_);
v___x_3120_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
return v___x_3120_;
}
case 2:
{
lean_object* v___x_3121_; 
lean_dec(v_offset_3058_);
v___x_3121_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
return v___x_3121_;
}
case 0:
{
lean_object* v___x_3122_; 
lean_dec(v_offset_3058_);
v___x_3122_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
return v___x_3122_;
}
case 4:
{
lean_object* v___x_3123_; 
lean_dec(v_offset_3058_);
v___x_3123_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
return v___x_3123_;
}
case 3:
{
lean_object* v___x_3124_; 
lean_dec(v_offset_3058_);
v___x_3124_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
return v___x_3124_;
}
default: 
{
uint8_t v___x_3125_; 
v___x_3125_ = l_Lean_Expr_hasFVar(v_e_3057_);
if (v___x_3125_ == 0)
{
lean_object* v___x_3126_; 
lean_dec(v_offset_3058_);
v___x_3126_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_);
return v___x_3126_;
}
else
{
v_a_3065_ = v_a_3062_;
goto v___jp_3064_;
}
}
}
}
v___jp_3064_:
{
switch(lean_ptr_tag(v_e_3057_))
{
case 9:
{
lean_object* v___x_3066_; 
lean_dec(v_offset_3058_);
v___x_3066_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3065_);
return v___x_3066_;
}
case 2:
{
lean_object* v___x_3067_; 
lean_dec(v_offset_3058_);
v___x_3067_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3065_);
return v___x_3067_;
}
case 0:
{
lean_object* v___x_3068_; 
lean_dec(v_offset_3058_);
v___x_3068_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3065_);
return v___x_3068_;
}
case 1:
{
lean_object* v___x_3069_; 
lean_dec(v_offset_3058_);
v___x_3069_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3065_);
return v___x_3069_;
}
case 4:
{
lean_object* v___x_3070_; 
lean_dec(v_offset_3058_);
v___x_3070_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3065_);
return v___x_3070_;
}
case 3:
{
lean_object* v___x_3071_; 
lean_dec(v_offset_3058_);
v___x_3071_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_e_3057_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3065_);
return v___x_3071_;
}
default: 
{
lean_object* v___x_3072_; 
v___x_3072_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v___x_3055_, v_i_3056_, v_e_3057_, v_offset_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3065_);
if (lean_ptr_tag(v___x_3072_) == 0)
{
lean_object* v_a_3073_; lean_object* v_a_3074_; lean_object* v_fst_3075_; lean_object* v_snd_3076_; lean_object* v___x_3077_; 
v_a_3073_ = lean_ctor_get(v___x_3072_, 0);
lean_inc(v_a_3073_);
v_a_3074_ = lean_ctor_get(v___x_3072_, 1);
lean_inc(v_a_3074_);
lean_dec_ref_known(v___x_3072_, 2);
v_fst_3075_ = lean_ctor_get(v_a_3073_, 0);
lean_inc(v_fst_3075_);
v_snd_3076_ = lean_ctor_get(v_a_3073_, 1);
lean_inc(v_snd_3076_);
lean_dec(v_a_3073_);
v___x_3077_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_3063_, v_fst_3075_, v_snd_3076_, v_a_3060_, v_a_3061_, v_a_3074_);
return v___x_3077_;
}
else
{
lean_dec_ref_known(v_key_3063_, 2);
return v___x_3072_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___boxed(lean_object* v___x_3127_, lean_object* v_i_3128_, lean_object* v_e_3129_, lean_object* v_offset_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_){
_start:
{
uint8_t v_a_boxed_3135_; lean_object* v_res_3136_; 
v_a_boxed_3135_ = lean_unbox(v_a_3132_);
v_res_3136_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9(v___x_3127_, v_i_3128_, v_e_3129_, v_offset_3130_, v_a_3131_, v_a_boxed_3135_, v_a_3133_, v_a_3134_);
lean_dec_ref(v_a_3133_);
lean_dec(v_i_3128_);
lean_dec_ref(v___x_3127_);
return v_res_3136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5___boxed(lean_object* v___x_3137_, lean_object* v_i_3138_, lean_object* v_e_3139_, lean_object* v_offset_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_, lean_object* v_a_3144_){
_start:
{
uint8_t v_a_boxed_3145_; lean_object* v_res_3146_; 
v_a_boxed_3145_ = lean_unbox(v_a_3142_);
v_res_3146_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v___x_3137_, v_i_3138_, v_e_3139_, v_offset_3140_, v_a_3141_, v_a_boxed_3145_, v_a_3143_, v_a_3144_);
lean_dec_ref(v_a_3143_);
lean_dec(v_i_3138_);
lean_dec_ref(v___x_3137_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0(lean_object* v_e_3147_, lean_object* v___x_3148_, lean_object* v___x_3149_, lean_object* v_fst_3150_, lean_object* v___x_3151_, uint8_t v_debug_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_){
_start:
{
lean_object* v_a_3156_; 
switch(lean_ptr_tag(v_e_3147_))
{
case 1:
{
lean_object* v_fvarId_3186_; lean_object* v___x_3187_; 
v_fvarId_3186_ = lean_ctor_get(v_e_3147_, 0);
v___x_3187_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v_fst_3150_, v_fvarId_3186_);
if (lean_obj_tag(v___x_3187_) == 1)
{
lean_object* v_val_3188_; uint8_t v___x_3189_; 
v_val_3188_ = lean_ctor_get(v___x_3187_, 0);
lean_inc(v_val_3188_);
lean_dec_ref_known(v___x_3187_, 1);
v___x_3189_ = lean_nat_dec_lt(v_val_3188_, v___x_3151_);
if (v___x_3189_ == 0)
{
lean_object* v___x_3190_; lean_object* v___x_3191_; 
lean_dec(v_val_3188_);
v___x_3190_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2);
v___x_3191_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v___x_3190_, v_debug_3152_, v___y_3153_, v___y_3154_);
if (lean_ptr_tag(v___x_3191_) == 0)
{
lean_object* v_a_3192_; 
v_a_3192_ = lean_ctor_get(v___x_3191_, 0);
if (lean_obj_tag(v_a_3192_) == 1)
{
lean_object* v_a_3193_; lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3201_; 
lean_inc_ref(v_a_3192_);
lean_dec_ref_known(v_e_3147_, 1);
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v_a_3193_ = lean_ctor_get(v___x_3191_, 1);
v_isSharedCheck_3201_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3201_ == 0)
{
lean_object* v_unused_3202_; 
v_unused_3202_ = lean_ctor_get(v___x_3191_, 0);
lean_dec(v_unused_3202_);
v___x_3195_ = v___x_3191_;
v_isShared_3196_ = v_isSharedCheck_3201_;
goto v_resetjp_3194_;
}
else
{
lean_inc(v_a_3193_);
lean_dec(v___x_3191_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3201_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v_val_3197_; lean_object* v___x_3199_; 
v_val_3197_ = lean_ctor_get(v_a_3192_, 0);
lean_inc(v_val_3197_);
lean_dec_ref_known(v_a_3192_, 1);
if (v_isShared_3196_ == 0)
{
lean_ctor_set(v___x_3195_, 0, v_val_3197_);
v___x_3199_ = v___x_3195_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_val_3197_);
lean_ctor_set(v_reuseFailAlloc_3200_, 1, v_a_3193_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
return v___x_3199_;
}
}
}
else
{
lean_object* v_a_3203_; 
v_a_3203_ = lean_ctor_get(v___x_3191_, 1);
lean_inc(v_a_3203_);
lean_dec_ref_known(v___x_3191_, 2);
v_a_3156_ = v_a_3203_;
goto v___jp_3155_;
}
}
else
{
lean_object* v_a_3204_; lean_object* v_a_3205_; lean_object* v___x_3207_; uint8_t v_isShared_3208_; uint8_t v_isSharedCheck_3212_; 
lean_dec_ref_known(v_e_3147_, 1);
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v_a_3204_ = lean_ctor_get(v___x_3191_, 0);
v_a_3205_ = lean_ctor_get(v___x_3191_, 1);
v_isSharedCheck_3212_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3212_ == 0)
{
v___x_3207_ = v___x_3191_;
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
else
{
lean_inc(v_a_3205_);
lean_inc(v_a_3204_);
lean_dec(v___x_3191_);
v___x_3207_ = lean_box(0);
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
v_resetjp_3206_:
{
lean_object* v___x_3210_; 
if (v_isShared_3208_ == 0)
{
v___x_3210_ = v___x_3207_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v_a_3204_);
lean_ctor_set(v_reuseFailAlloc_3211_, 1, v_a_3205_);
v___x_3210_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
return v___x_3210_;
}
}
}
}
else
{
lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; 
lean_dec_ref_known(v_e_3147_, 1);
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3213_ = lean_nat_sub(v___x_3151_, v_val_3188_);
lean_dec(v_val_3188_);
v___x_3214_ = lean_unsigned_to_nat(1u);
v___x_3215_ = lean_nat_sub(v___x_3213_, v___x_3214_);
lean_dec(v___x_3213_);
v___x_3216_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v___x_3215_, v___y_3154_);
return v___x_3216_;
}
}
else
{
lean_object* v___x_3217_; 
lean_dec(v___x_3187_);
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3217_, 0, v_e_3147_);
lean_ctor_set(v___x_3217_, 1, v___y_3154_);
return v___x_3217_;
}
}
case 9:
{
lean_object* v___x_3218_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3218_, 0, v_e_3147_);
lean_ctor_set(v___x_3218_, 1, v___y_3154_);
return v___x_3218_;
}
case 2:
{
lean_object* v___x_3219_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3219_, 0, v_e_3147_);
lean_ctor_set(v___x_3219_, 1, v___y_3154_);
return v___x_3219_;
}
case 0:
{
lean_object* v___x_3220_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3220_, 0, v_e_3147_);
lean_ctor_set(v___x_3220_, 1, v___y_3154_);
return v___x_3220_;
}
case 4:
{
lean_object* v___x_3221_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3221_, 0, v_e_3147_);
lean_ctor_set(v___x_3221_, 1, v___y_3154_);
return v___x_3221_;
}
case 3:
{
lean_object* v___x_3222_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3222_, 0, v_e_3147_);
lean_ctor_set(v___x_3222_, 1, v___y_3154_);
return v___x_3222_;
}
default: 
{
uint8_t v___x_3223_; 
v___x_3223_ = l_Lean_Expr_hasFVar(v_e_3147_);
if (v___x_3223_ == 0)
{
lean_object* v___x_3224_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3224_, 0, v_e_3147_);
lean_ctor_set(v___x_3224_, 1, v___y_3154_);
return v___x_3224_;
}
else
{
v_a_3156_ = v___y_3154_;
goto v___jp_3155_;
}
}
}
v___jp_3155_:
{
switch(lean_ptr_tag(v_e_3147_))
{
case 9:
{
lean_object* v___x_3157_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3157_, 0, v_e_3147_);
lean_ctor_set(v___x_3157_, 1, v_a_3156_);
return v___x_3157_;
}
case 2:
{
lean_object* v___x_3158_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3158_, 0, v_e_3147_);
lean_ctor_set(v___x_3158_, 1, v_a_3156_);
return v___x_3158_;
}
case 0:
{
lean_object* v___x_3159_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3159_, 0, v_e_3147_);
lean_ctor_set(v___x_3159_, 1, v_a_3156_);
return v___x_3159_;
}
case 1:
{
lean_object* v___x_3160_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3160_, 0, v_e_3147_);
lean_ctor_set(v___x_3160_, 1, v_a_3156_);
return v___x_3160_;
}
case 4:
{
lean_object* v___x_3161_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3161_, 0, v_e_3147_);
lean_ctor_set(v___x_3161_, 1, v_a_3156_);
return v___x_3161_;
}
case 3:
{
lean_object* v___x_3162_; 
lean_dec(v___x_3149_);
lean_dec(v___x_3148_);
v___x_3162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3162_, 0, v_e_3147_);
lean_ctor_set(v___x_3162_, 1, v_a_3156_);
return v___x_3162_;
}
default: 
{
lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3163_ = lean_box(0);
v___x_3164_ = lean_mk_array(v___x_3148_, v___x_3163_);
lean_inc(v___x_3149_);
v___x_3165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3149_);
lean_ctor_set(v___x_3165_, 1, v___x_3164_);
v___x_3166_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v_fst_3150_, v___x_3151_, v_e_3147_, v___x_3149_, v___x_3165_, v_debug_3152_, v___y_3153_, v_a_3156_);
if (lean_ptr_tag(v___x_3166_) == 0)
{
lean_object* v_a_3167_; lean_object* v_a_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3176_; 
v_a_3167_ = lean_ctor_get(v___x_3166_, 0);
v_a_3168_ = lean_ctor_get(v___x_3166_, 1);
v_isSharedCheck_3176_ = !lean_is_exclusive(v___x_3166_);
if (v_isSharedCheck_3176_ == 0)
{
v___x_3170_ = v___x_3166_;
v_isShared_3171_ = v_isSharedCheck_3176_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_a_3168_);
lean_inc(v_a_3167_);
lean_dec(v___x_3166_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3176_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v_fst_3172_; lean_object* v___x_3174_; 
v_fst_3172_ = lean_ctor_get(v_a_3167_, 0);
lean_inc(v_fst_3172_);
lean_dec(v_a_3167_);
if (v_isShared_3171_ == 0)
{
lean_ctor_set(v___x_3170_, 0, v_fst_3172_);
v___x_3174_ = v___x_3170_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3175_; 
v_reuseFailAlloc_3175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3175_, 0, v_fst_3172_);
lean_ctor_set(v_reuseFailAlloc_3175_, 1, v_a_3168_);
v___x_3174_ = v_reuseFailAlloc_3175_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
return v___x_3174_;
}
}
}
else
{
lean_object* v_a_3177_; lean_object* v_a_3178_; lean_object* v___x_3180_; uint8_t v_isShared_3181_; uint8_t v_isSharedCheck_3185_; 
v_a_3177_ = lean_ctor_get(v___x_3166_, 0);
v_a_3178_ = lean_ctor_get(v___x_3166_, 1);
v_isSharedCheck_3185_ = !lean_is_exclusive(v___x_3166_);
if (v_isSharedCheck_3185_ == 0)
{
v___x_3180_ = v___x_3166_;
v_isShared_3181_ = v_isSharedCheck_3185_;
goto v_resetjp_3179_;
}
else
{
lean_inc(v_a_3178_);
lean_inc(v_a_3177_);
lean_dec(v___x_3166_);
v___x_3180_ = lean_box(0);
v_isShared_3181_ = v_isSharedCheck_3185_;
goto v_resetjp_3179_;
}
v_resetjp_3179_:
{
lean_object* v___x_3183_; 
if (v_isShared_3181_ == 0)
{
v___x_3183_ = v___x_3180_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v_a_3177_);
lean_ctor_set(v_reuseFailAlloc_3184_, 1, v_a_3178_);
v___x_3183_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
return v___x_3183_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0___boxed(lean_object* v_e_3225_, lean_object* v___x_3226_, lean_object* v___x_3227_, lean_object* v_fst_3228_, lean_object* v___x_3229_, lean_object* v_debug_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_){
_start:
{
uint8_t v_debug_boxed_3233_; lean_object* v_res_3234_; 
v_debug_boxed_3233_ = lean_unbox(v_debug_3230_);
v_res_3234_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0(v_e_3225_, v___x_3226_, v___x_3227_, v_fst_3228_, v___x_3229_, v_debug_boxed_3233_, v___y_3231_, v___y_3232_);
lean_dec_ref(v___y_3231_);
lean_dec(v___x_3229_);
lean_dec(v_fst_3228_);
return v_res_3234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0(lean_object* v_piece_3235_, lean_object* v___x_3236_, lean_object* v___x_3237_, lean_object* v_i_3238_, uint8_t v_debug_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_){
_start:
{
lean_object* v_a_3243_; 
switch(lean_ptr_tag(v_piece_3235_))
{
case 1:
{
lean_object* v_fvarId_3272_; lean_object* v___x_3273_; 
v_fvarId_3272_ = lean_ctor_get(v_piece_3235_, 0);
v___x_3273_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v___x_3237_, v_fvarId_3272_);
if (lean_obj_tag(v___x_3273_) == 1)
{
lean_object* v_val_3274_; uint8_t v___x_3275_; 
v_val_3274_ = lean_ctor_get(v___x_3273_, 0);
lean_inc(v_val_3274_);
lean_dec_ref_known(v___x_3273_, 1);
v___x_3275_ = lean_nat_dec_lt(v_val_3274_, v_i_3238_);
if (v___x_3275_ == 0)
{
lean_object* v___x_3276_; lean_object* v___x_3277_; 
lean_dec(v_val_3274_);
v___x_3276_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5_spec__9___closed__2);
v___x_3277_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__3(v___x_3276_, v_debug_3239_, v___y_3240_, v___y_3241_);
if (lean_ptr_tag(v___x_3277_) == 0)
{
lean_object* v_a_3278_; 
v_a_3278_ = lean_ctor_get(v___x_3277_, 0);
if (lean_obj_tag(v_a_3278_) == 1)
{
lean_object* v_a_3279_; lean_object* v___x_3281_; uint8_t v_isShared_3282_; uint8_t v_isSharedCheck_3287_; 
lean_inc_ref(v_a_3278_);
lean_dec_ref_known(v_piece_3235_, 1);
lean_dec(v___x_3236_);
v_a_3279_ = lean_ctor_get(v___x_3277_, 1);
v_isSharedCheck_3287_ = !lean_is_exclusive(v___x_3277_);
if (v_isSharedCheck_3287_ == 0)
{
lean_object* v_unused_3288_; 
v_unused_3288_ = lean_ctor_get(v___x_3277_, 0);
lean_dec(v_unused_3288_);
v___x_3281_ = v___x_3277_;
v_isShared_3282_ = v_isSharedCheck_3287_;
goto v_resetjp_3280_;
}
else
{
lean_inc(v_a_3279_);
lean_dec(v___x_3277_);
v___x_3281_ = lean_box(0);
v_isShared_3282_ = v_isSharedCheck_3287_;
goto v_resetjp_3280_;
}
v_resetjp_3280_:
{
lean_object* v_val_3283_; lean_object* v___x_3285_; 
v_val_3283_ = lean_ctor_get(v_a_3278_, 0);
lean_inc(v_val_3283_);
lean_dec_ref_known(v_a_3278_, 1);
if (v_isShared_3282_ == 0)
{
lean_ctor_set(v___x_3281_, 0, v_val_3283_);
v___x_3285_ = v___x_3281_;
goto v_reusejp_3284_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v_val_3283_);
lean_ctor_set(v_reuseFailAlloc_3286_, 1, v_a_3279_);
v___x_3285_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3284_;
}
v_reusejp_3284_:
{
return v___x_3285_;
}
}
}
else
{
lean_object* v_a_3289_; 
v_a_3289_ = lean_ctor_get(v___x_3277_, 1);
lean_inc(v_a_3289_);
lean_dec_ref_known(v___x_3277_, 2);
v_a_3243_ = v_a_3289_;
goto v___jp_3242_;
}
}
else
{
lean_object* v_a_3290_; lean_object* v_a_3291_; lean_object* v___x_3293_; uint8_t v_isShared_3294_; uint8_t v_isSharedCheck_3298_; 
lean_dec_ref_known(v_piece_3235_, 1);
lean_dec(v___x_3236_);
v_a_3290_ = lean_ctor_get(v___x_3277_, 0);
v_a_3291_ = lean_ctor_get(v___x_3277_, 1);
v_isSharedCheck_3298_ = !lean_is_exclusive(v___x_3277_);
if (v_isSharedCheck_3298_ == 0)
{
v___x_3293_ = v___x_3277_;
v_isShared_3294_ = v_isSharedCheck_3298_;
goto v_resetjp_3292_;
}
else
{
lean_inc(v_a_3291_);
lean_inc(v_a_3290_);
lean_dec(v___x_3277_);
v___x_3293_ = lean_box(0);
v_isShared_3294_ = v_isSharedCheck_3298_;
goto v_resetjp_3292_;
}
v_resetjp_3292_:
{
lean_object* v___x_3296_; 
if (v_isShared_3294_ == 0)
{
v___x_3296_ = v___x_3293_;
goto v_reusejp_3295_;
}
else
{
lean_object* v_reuseFailAlloc_3297_; 
v_reuseFailAlloc_3297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3297_, 0, v_a_3290_);
lean_ctor_set(v_reuseFailAlloc_3297_, 1, v_a_3291_);
v___x_3296_ = v_reuseFailAlloc_3297_;
goto v_reusejp_3295_;
}
v_reusejp_3295_:
{
return v___x_3296_;
}
}
}
}
else
{
lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; 
lean_dec_ref_known(v_piece_3235_, 1);
lean_dec(v___x_3236_);
v___x_3299_ = lean_nat_sub(v_i_3238_, v_val_3274_);
lean_dec(v_val_3274_);
v___x_3300_ = lean_unsigned_to_nat(1u);
v___x_3301_ = lean_nat_sub(v___x_3299_, v___x_3300_);
lean_dec(v___x_3299_);
v___x_3302_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__4___redArg(v___x_3301_, v___y_3241_);
return v___x_3302_;
}
}
else
{
lean_object* v___x_3303_; 
lean_dec(v___x_3273_);
lean_dec(v___x_3236_);
v___x_3303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3303_, 0, v_piece_3235_);
lean_ctor_set(v___x_3303_, 1, v___y_3241_);
return v___x_3303_;
}
}
case 9:
{
lean_object* v___x_3304_; 
lean_dec(v___x_3236_);
v___x_3304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3304_, 0, v_piece_3235_);
lean_ctor_set(v___x_3304_, 1, v___y_3241_);
return v___x_3304_;
}
case 2:
{
lean_object* v___x_3305_; 
lean_dec(v___x_3236_);
v___x_3305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3305_, 0, v_piece_3235_);
lean_ctor_set(v___x_3305_, 1, v___y_3241_);
return v___x_3305_;
}
case 0:
{
lean_object* v___x_3306_; 
lean_dec(v___x_3236_);
v___x_3306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3306_, 0, v_piece_3235_);
lean_ctor_set(v___x_3306_, 1, v___y_3241_);
return v___x_3306_;
}
case 4:
{
lean_object* v___x_3307_; 
lean_dec(v___x_3236_);
v___x_3307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3307_, 0, v_piece_3235_);
lean_ctor_set(v___x_3307_, 1, v___y_3241_);
return v___x_3307_;
}
case 3:
{
lean_object* v___x_3308_; 
lean_dec(v___x_3236_);
v___x_3308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3308_, 0, v_piece_3235_);
lean_ctor_set(v___x_3308_, 1, v___y_3241_);
return v___x_3308_;
}
default: 
{
uint8_t v___x_3309_; 
v___x_3309_ = l_Lean_Expr_hasFVar(v_piece_3235_);
if (v___x_3309_ == 0)
{
lean_object* v___x_3310_; 
lean_dec(v___x_3236_);
v___x_3310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3310_, 0, v_piece_3235_);
lean_ctor_set(v___x_3310_, 1, v___y_3241_);
return v___x_3310_;
}
else
{
v_a_3243_ = v___y_3241_;
goto v___jp_3242_;
}
}
}
v___jp_3242_:
{
switch(lean_ptr_tag(v_piece_3235_))
{
case 9:
{
lean_object* v___x_3244_; 
lean_dec(v___x_3236_);
v___x_3244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3244_, 0, v_piece_3235_);
lean_ctor_set(v___x_3244_, 1, v_a_3243_);
return v___x_3244_;
}
case 2:
{
lean_object* v___x_3245_; 
lean_dec(v___x_3236_);
v___x_3245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3245_, 0, v_piece_3235_);
lean_ctor_set(v___x_3245_, 1, v_a_3243_);
return v___x_3245_;
}
case 0:
{
lean_object* v___x_3246_; 
lean_dec(v___x_3236_);
v___x_3246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3246_, 0, v_piece_3235_);
lean_ctor_set(v___x_3246_, 1, v_a_3243_);
return v___x_3246_;
}
case 1:
{
lean_object* v___x_3247_; 
lean_dec(v___x_3236_);
v___x_3247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3247_, 0, v_piece_3235_);
lean_ctor_set(v___x_3247_, 1, v_a_3243_);
return v___x_3247_;
}
case 4:
{
lean_object* v___x_3248_; 
lean_dec(v___x_3236_);
v___x_3248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3248_, 0, v_piece_3235_);
lean_ctor_set(v___x_3248_, 1, v_a_3243_);
return v___x_3248_;
}
case 3:
{
lean_object* v___x_3249_; 
lean_dec(v___x_3236_);
v___x_3249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3249_, 0, v_piece_3235_);
lean_ctor_set(v___x_3249_, 1, v_a_3243_);
return v___x_3249_;
}
default: 
{
lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; 
v___x_3250_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___lam__0___closed__0);
lean_inc(v___x_3236_);
v___x_3251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3251_, 0, v___x_3236_);
lean_ctor_set(v___x_3251_, 1, v___x_3250_);
v___x_3252_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__5(v___x_3237_, v_i_3238_, v_piece_3235_, v___x_3236_, v___x_3251_, v_debug_3239_, v___y_3240_, v_a_3243_);
if (lean_ptr_tag(v___x_3252_) == 0)
{
lean_object* v_a_3253_; lean_object* v_a_3254_; lean_object* v___x_3256_; uint8_t v_isShared_3257_; uint8_t v_isSharedCheck_3262_; 
v_a_3253_ = lean_ctor_get(v___x_3252_, 0);
v_a_3254_ = lean_ctor_get(v___x_3252_, 1);
v_isSharedCheck_3262_ = !lean_is_exclusive(v___x_3252_);
if (v_isSharedCheck_3262_ == 0)
{
v___x_3256_ = v___x_3252_;
v_isShared_3257_ = v_isSharedCheck_3262_;
goto v_resetjp_3255_;
}
else
{
lean_inc(v_a_3254_);
lean_inc(v_a_3253_);
lean_dec(v___x_3252_);
v___x_3256_ = lean_box(0);
v_isShared_3257_ = v_isSharedCheck_3262_;
goto v_resetjp_3255_;
}
v_resetjp_3255_:
{
lean_object* v_fst_3258_; lean_object* v___x_3260_; 
v_fst_3258_ = lean_ctor_get(v_a_3253_, 0);
lean_inc(v_fst_3258_);
lean_dec(v_a_3253_);
if (v_isShared_3257_ == 0)
{
lean_ctor_set(v___x_3256_, 0, v_fst_3258_);
v___x_3260_ = v___x_3256_;
goto v_reusejp_3259_;
}
else
{
lean_object* v_reuseFailAlloc_3261_; 
v_reuseFailAlloc_3261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3261_, 0, v_fst_3258_);
lean_ctor_set(v_reuseFailAlloc_3261_, 1, v_a_3254_);
v___x_3260_ = v_reuseFailAlloc_3261_;
goto v_reusejp_3259_;
}
v_reusejp_3259_:
{
return v___x_3260_;
}
}
}
else
{
lean_object* v_a_3263_; lean_object* v_a_3264_; lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3271_; 
v_a_3263_ = lean_ctor_get(v___x_3252_, 0);
v_a_3264_ = lean_ctor_get(v___x_3252_, 1);
v_isSharedCheck_3271_ = !lean_is_exclusive(v___x_3252_);
if (v_isSharedCheck_3271_ == 0)
{
v___x_3266_ = v___x_3252_;
v_isShared_3267_ = v_isSharedCheck_3271_;
goto v_resetjp_3265_;
}
else
{
lean_inc(v_a_3264_);
lean_inc(v_a_3263_);
lean_dec(v___x_3252_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3271_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
lean_object* v___x_3269_; 
if (v_isShared_3267_ == 0)
{
v___x_3269_ = v___x_3266_;
goto v_reusejp_3268_;
}
else
{
lean_object* v_reuseFailAlloc_3270_; 
v_reuseFailAlloc_3270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3270_, 0, v_a_3263_);
lean_ctor_set(v_reuseFailAlloc_3270_, 1, v_a_3264_);
v___x_3269_ = v_reuseFailAlloc_3270_;
goto v_reusejp_3268_;
}
v_reusejp_3268_:
{
return v___x_3269_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0___boxed(lean_object* v_piece_3311_, lean_object* v___x_3312_, lean_object* v___x_3313_, lean_object* v_i_3314_, lean_object* v_debug_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_){
_start:
{
uint8_t v_debug_boxed_3318_; lean_object* v_res_3319_; 
v_debug_boxed_3318_ = lean_unbox(v_debug_3315_);
v_res_3319_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0(v_piece_3311_, v___x_3312_, v___x_3313_, v_i_3314_, v_debug_boxed_3318_, v___y_3316_, v___y_3317_);
lean_dec_ref(v___y_3316_);
lean_dec(v_i_3314_);
lean_dec_ref(v___x_3313_);
return v_res_3319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(lean_object* v___x_3320_, lean_object* v___x_3321_, uint8_t v___x_3322_, lean_object* v_piece_3323_, lean_object* v_i_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_){
_start:
{
lean_object* v___x_3333_; uint8_t v_debug_3334_; lean_object* v___x_3335_; lean_object* v___f_3336_; lean_object* v___x_3337_; lean_object* v_env_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; 
v___x_3333_ = lean_st_ref_get(v___y_3327_);
v_debug_3334_ = lean_ctor_get_uint8(v___x_3333_, sizeof(void*)*13);
lean_dec(v___x_3333_);
v___x_3335_ = lean_box(v_debug_3334_);
v___f_3336_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__0___boxed), 7, 5);
lean_closure_set(v___f_3336_, 0, v_piece_3323_);
lean_closure_set(v___f_3336_, 1, v___x_3320_);
lean_closure_set(v___f_3336_, 2, v___x_3321_);
lean_closure_set(v___f_3336_, 3, v_i_3324_);
lean_closure_set(v___f_3336_, 4, v___x_3335_);
v___x_3337_ = lean_st_ref_get(v___y_3331_);
v_env_3338_ = lean_ctor_get(v___x_3337_, 0);
lean_inc_ref(v_env_3338_);
lean_dec(v___x_3337_);
v___x_3339_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_3339_, 0, v_env_3338_);
lean_ctor_set_uint8(v___x_3339_, sizeof(void*)*1, v___x_3322_);
lean_ctor_set_uint8(v___x_3339_, sizeof(void*)*1 + 1, v___x_3322_);
v___x_3340_ = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_3336_, v___x_3339_, v___y_3327_);
if (lean_ptr_tag(v___x_3340_) == 0)
{
lean_object* v_a_3341_; lean_object* v___x_3343_; uint8_t v_isShared_3344_; uint8_t v_isSharedCheck_3351_; 
v_a_3341_ = lean_ctor_get(v___x_3340_, 0);
v_isSharedCheck_3351_ = !lean_is_exclusive(v___x_3340_);
if (v_isSharedCheck_3351_ == 0)
{
v___x_3343_ = v___x_3340_;
v_isShared_3344_ = v_isSharedCheck_3351_;
goto v_resetjp_3342_;
}
else
{
lean_inc(v_a_3341_);
lean_dec(v___x_3340_);
v___x_3343_ = lean_box(0);
v_isShared_3344_ = v_isSharedCheck_3351_;
goto v_resetjp_3342_;
}
v_resetjp_3342_:
{
if (lean_obj_tag(v_a_3341_) == 0)
{
lean_object* v___x_3345_; lean_object* v___x_3346_; 
lean_dec_ref_known(v_a_3341_, 1);
lean_del_object(v___x_3343_);
v___x_3345_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2);
v___x_3346_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v___x_3345_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_);
return v___x_3346_;
}
else
{
lean_object* v_a_3347_; lean_object* v___x_3349_; 
v_a_3347_ = lean_ctor_get(v_a_3341_, 0);
lean_inc(v_a_3347_);
lean_dec_ref_known(v_a_3341_, 1);
if (v_isShared_3344_ == 0)
{
lean_ctor_set(v___x_3343_, 0, v_a_3347_);
v___x_3349_ = v___x_3343_;
goto v_reusejp_3348_;
}
else
{
lean_object* v_reuseFailAlloc_3350_; 
v_reuseFailAlloc_3350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3350_, 0, v_a_3347_);
v___x_3349_ = v_reuseFailAlloc_3350_;
goto v_reusejp_3348_;
}
v_reusejp_3348_:
{
return v___x_3349_;
}
}
}
}
else
{
lean_object* v_a_3352_; lean_object* v___x_3354_; uint8_t v_isShared_3355_; uint8_t v_isSharedCheck_3359_; 
v_a_3352_ = lean_ctor_get(v___x_3340_, 0);
v_isSharedCheck_3359_ = !lean_is_exclusive(v___x_3340_);
if (v_isSharedCheck_3359_ == 0)
{
v___x_3354_ = v___x_3340_;
v_isShared_3355_ = v_isSharedCheck_3359_;
goto v_resetjp_3353_;
}
else
{
lean_inc(v_a_3352_);
lean_dec(v___x_3340_);
v___x_3354_ = lean_box(0);
v_isShared_3355_ = v_isSharedCheck_3359_;
goto v_resetjp_3353_;
}
v_resetjp_3353_:
{
lean_object* v___x_3357_; 
if (v_isShared_3355_ == 0)
{
v___x_3357_ = v___x_3354_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3358_; 
v_reuseFailAlloc_3358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3358_, 0, v_a_3352_);
v___x_3357_ = v_reuseFailAlloc_3358_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
return v___x_3357_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1___boxed(lean_object* v___x_3360_, lean_object* v___x_3361_, lean_object* v___x_3362_, lean_object* v_piece_3363_, lean_object* v_i_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_){
_start:
{
uint8_t v___x_14103__boxed_3373_; lean_object* v_res_3374_; 
v___x_14103__boxed_3373_ = lean_unbox(v___x_3362_);
v_res_3374_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3360_, v___x_3361_, v___x_14103__boxed_3373_, v_piece_3363_, v_i_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_);
lean_dec(v___y_3371_);
lean_dec_ref(v___y_3370_);
lean_dec(v___y_3369_);
lean_dec_ref(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec_ref(v___y_3366_);
lean_dec(v___y_3365_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(lean_object* v___x_3375_, lean_object* v___x_3376_, lean_object* v_as_3377_, size_t v_sz_3378_, size_t v_i_3379_, lean_object* v_b_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_){
_start:
{
uint8_t v___x_3389_; 
v___x_3389_ = lean_usize_dec_lt(v_i_3379_, v_sz_3378_);
if (v___x_3389_ == 0)
{
lean_object* v___x_3390_; 
lean_dec_ref(v___x_3375_);
v___x_3390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3390_, 0, v_b_3380_);
return v___x_3390_;
}
else
{
lean_object* v_fst_3391_; lean_object* v_snd_3392_; lean_object* v___x_3394_; uint8_t v_isShared_3395_; uint8_t v_isSharedCheck_3441_; 
v_fst_3391_ = lean_ctor_get(v_b_3380_, 0);
v_snd_3392_ = lean_ctor_get(v_b_3380_, 1);
v_isSharedCheck_3441_ = !lean_is_exclusive(v_b_3380_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3394_ = v_b_3380_;
v_isShared_3395_ = v_isSharedCheck_3441_;
goto v_resetjp_3393_;
}
else
{
lean_inc(v_snd_3392_);
lean_inc(v_fst_3391_);
lean_dec(v_b_3380_);
v___x_3394_ = lean_box(0);
v_isShared_3395_ = v_isSharedCheck_3441_;
goto v_resetjp_3393_;
}
v_resetjp_3393_:
{
lean_object* v_a_3396_; lean_object* v_userName_3397_; lean_object* v_type_3398_; lean_object* v_value_3399_; uint8_t v_nondep_3400_; lean_object* v___x_3401_; uint8_t v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
v_a_3396_ = lean_array_uget_borrowed(v_as_3377_, v_i_3379_);
v_userName_3397_ = lean_ctor_get(v_a_3396_, 1);
v_type_3398_ = lean_ctor_get(v_a_3396_, 2);
v_value_3399_ = lean_ctor_get(v_a_3396_, 3);
v_nondep_3400_ = lean_ctor_get_uint8(v_a_3396_, sizeof(void*)*4);
v___x_3401_ = lean_unsigned_to_nat(0u);
v___x_3402_ = lean_nat_dec_eq(v___x_3376_, v___x_3401_);
v___x_3403_ = lean_unsigned_to_nat(1u);
v___x_3404_ = lean_nat_sub(v_snd_3392_, v___x_3403_);
lean_dec(v_snd_3392_);
lean_inc(v___x_3404_);
lean_inc_ref(v_type_3398_);
lean_inc_ref(v___x_3375_);
v___x_3405_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3401_, v___x_3375_, v___x_3402_, v_type_3398_, v___x_3404_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_);
if (lean_ptr_tag(v___x_3405_) == 0)
{
lean_object* v_a_3406_; lean_object* v___x_3407_; 
v_a_3406_ = lean_ctor_get(v___x_3405_, 0);
lean_inc(v_a_3406_);
lean_dec_ref_known(v___x_3405_, 1);
lean_inc(v___x_3404_);
lean_inc_ref(v_value_3399_);
lean_inc_ref(v___x_3375_);
v___x_3407_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3401_, v___x_3375_, v___x_3402_, v_value_3399_, v___x_3404_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_);
if (lean_ptr_tag(v___x_3407_) == 0)
{
lean_object* v_a_3408_; lean_object* v___x_3409_; 
v_a_3408_ = lean_ctor_get(v___x_3407_, 0);
lean_inc(v_a_3408_);
lean_dec_ref_known(v___x_3407_, 1);
lean_inc(v_userName_3397_);
v___x_3409_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_userName_3397_, v_a_3406_, v_a_3408_, v_fst_3391_, v_nondep_3400_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_);
if (lean_ptr_tag(v___x_3409_) == 0)
{
lean_object* v_a_3410_; lean_object* v___x_3412_; 
v_a_3410_ = lean_ctor_get(v___x_3409_, 0);
lean_inc(v_a_3410_);
lean_dec_ref_known(v___x_3409_, 1);
if (v_isShared_3395_ == 0)
{
lean_ctor_set(v___x_3394_, 1, v___x_3404_);
lean_ctor_set(v___x_3394_, 0, v_a_3410_);
v___x_3412_ = v___x_3394_;
goto v_reusejp_3411_;
}
else
{
lean_object* v_reuseFailAlloc_3416_; 
v_reuseFailAlloc_3416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3416_, 0, v_a_3410_);
lean_ctor_set(v_reuseFailAlloc_3416_, 1, v___x_3404_);
v___x_3412_ = v_reuseFailAlloc_3416_;
goto v_reusejp_3411_;
}
v_reusejp_3411_:
{
size_t v___x_3413_; size_t v___x_3414_; 
v___x_3413_ = ((size_t)1ULL);
v___x_3414_ = lean_usize_add(v_i_3379_, v___x_3413_);
v_i_3379_ = v___x_3414_;
v_b_3380_ = v___x_3412_;
goto _start;
}
}
else
{
lean_object* v_a_3417_; lean_object* v___x_3419_; uint8_t v_isShared_3420_; uint8_t v_isSharedCheck_3424_; 
lean_dec(v___x_3404_);
lean_del_object(v___x_3394_);
lean_dec_ref(v___x_3375_);
v_a_3417_ = lean_ctor_get(v___x_3409_, 0);
v_isSharedCheck_3424_ = !lean_is_exclusive(v___x_3409_);
if (v_isSharedCheck_3424_ == 0)
{
v___x_3419_ = v___x_3409_;
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
else
{
lean_inc(v_a_3417_);
lean_dec(v___x_3409_);
v___x_3419_ = lean_box(0);
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
v_resetjp_3418_:
{
lean_object* v___x_3422_; 
if (v_isShared_3420_ == 0)
{
v___x_3422_ = v___x_3419_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v_a_3417_);
v___x_3422_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
return v___x_3422_;
}
}
}
}
else
{
lean_object* v_a_3425_; lean_object* v___x_3427_; uint8_t v_isShared_3428_; uint8_t v_isSharedCheck_3432_; 
lean_dec(v_a_3406_);
lean_dec(v___x_3404_);
lean_del_object(v___x_3394_);
lean_dec(v_fst_3391_);
lean_dec_ref(v___x_3375_);
v_a_3425_ = lean_ctor_get(v___x_3407_, 0);
v_isSharedCheck_3432_ = !lean_is_exclusive(v___x_3407_);
if (v_isSharedCheck_3432_ == 0)
{
v___x_3427_ = v___x_3407_;
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
else
{
lean_inc(v_a_3425_);
lean_dec(v___x_3407_);
v___x_3427_ = lean_box(0);
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
v_resetjp_3426_:
{
lean_object* v___x_3430_; 
if (v_isShared_3428_ == 0)
{
v___x_3430_ = v___x_3427_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3431_; 
v_reuseFailAlloc_3431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3431_, 0, v_a_3425_);
v___x_3430_ = v_reuseFailAlloc_3431_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
return v___x_3430_;
}
}
}
}
else
{
lean_object* v_a_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3440_; 
lean_dec(v___x_3404_);
lean_del_object(v___x_3394_);
lean_dec(v_fst_3391_);
lean_dec_ref(v___x_3375_);
v_a_3433_ = lean_ctor_get(v___x_3405_, 0);
v_isSharedCheck_3440_ = !lean_is_exclusive(v___x_3405_);
if (v_isSharedCheck_3440_ == 0)
{
v___x_3435_ = v___x_3405_;
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_a_3433_);
lean_dec(v___x_3405_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3440_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v___x_3438_; 
if (v_isShared_3436_ == 0)
{
v___x_3438_ = v___x_3435_;
goto v_reusejp_3437_;
}
else
{
lean_object* v_reuseFailAlloc_3439_; 
v_reuseFailAlloc_3439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3439_, 0, v_a_3433_);
v___x_3438_ = v_reuseFailAlloc_3439_;
goto v_reusejp_3437_;
}
v_reusejp_3437_:
{
return v___x_3438_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12___boxed(lean_object* v___x_3442_, lean_object* v___x_3443_, lean_object* v_as_3444_, lean_object* v_sz_3445_, lean_object* v_i_3446_, lean_object* v_b_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_){
_start:
{
size_t v_sz_boxed_3456_; size_t v_i_boxed_3457_; lean_object* v_res_3458_; 
v_sz_boxed_3456_ = lean_unbox_usize(v_sz_3445_);
lean_dec(v_sz_3445_);
v_i_boxed_3457_ = lean_unbox_usize(v_i_3446_);
lean_dec(v_i_3446_);
v_res_3458_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(v___x_3442_, v___x_3443_, v_as_3444_, v_sz_boxed_3456_, v_i_boxed_3457_, v_b_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_);
lean_dec(v___y_3454_);
lean_dec_ref(v___y_3453_);
lean_dec(v___y_3452_);
lean_dec_ref(v___y_3451_);
lean_dec(v___y_3450_);
lean_dec_ref(v___y_3449_);
lean_dec(v___y_3448_);
lean_dec_ref(v_as_3444_);
lean_dec(v___x_3443_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(lean_object* v___x_3459_, lean_object* v___x_3460_, lean_object* v_as_3461_, size_t v_sz_3462_, size_t v_i_3463_, lean_object* v_b_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_){
_start:
{
uint8_t v___x_3473_; 
v___x_3473_ = lean_usize_dec_lt(v_i_3463_, v_sz_3462_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3474_; 
lean_dec_ref(v___x_3459_);
v___x_3474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3474_, 0, v_b_3464_);
return v___x_3474_;
}
else
{
lean_object* v_fst_3475_; lean_object* v_snd_3476_; lean_object* v___x_3478_; uint8_t v_isShared_3479_; uint8_t v_isSharedCheck_3525_; 
v_fst_3475_ = lean_ctor_get(v_b_3464_, 0);
v_snd_3476_ = lean_ctor_get(v_b_3464_, 1);
v_isSharedCheck_3525_ = !lean_is_exclusive(v_b_3464_);
if (v_isSharedCheck_3525_ == 0)
{
v___x_3478_ = v_b_3464_;
v_isShared_3479_ = v_isSharedCheck_3525_;
goto v_resetjp_3477_;
}
else
{
lean_inc(v_snd_3476_);
lean_inc(v_fst_3475_);
lean_dec(v_b_3464_);
v___x_3478_ = lean_box(0);
v_isShared_3479_ = v_isSharedCheck_3525_;
goto v_resetjp_3477_;
}
v_resetjp_3477_:
{
lean_object* v_a_3480_; lean_object* v_userName_3481_; lean_object* v_type_3482_; lean_object* v_value_3483_; uint8_t v_nondep_3484_; lean_object* v___x_3485_; uint8_t v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; 
v_a_3480_ = lean_array_uget_borrowed(v_as_3461_, v_i_3463_);
v_userName_3481_ = lean_ctor_get(v_a_3480_, 1);
v_type_3482_ = lean_ctor_get(v_a_3480_, 2);
v_value_3483_ = lean_ctor_get(v_a_3480_, 3);
v_nondep_3484_ = lean_ctor_get_uint8(v_a_3480_, sizeof(void*)*4);
v___x_3485_ = lean_unsigned_to_nat(0u);
v___x_3486_ = lean_nat_dec_eq(v___x_3460_, v___x_3485_);
v___x_3487_ = lean_unsigned_to_nat(1u);
v___x_3488_ = lean_nat_sub(v_snd_3476_, v___x_3487_);
lean_dec(v_snd_3476_);
lean_inc(v___x_3488_);
lean_inc_ref(v_type_3482_);
lean_inc_ref(v___x_3459_);
v___x_3489_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3485_, v___x_3459_, v___x_3486_, v_type_3482_, v___x_3488_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_);
if (lean_ptr_tag(v___x_3489_) == 0)
{
lean_object* v_a_3490_; lean_object* v___x_3491_; 
v_a_3490_ = lean_ctor_get(v___x_3489_, 0);
lean_inc(v_a_3490_);
lean_dec_ref_known(v___x_3489_, 1);
lean_inc(v___x_3488_);
lean_inc_ref(v_value_3483_);
lean_inc_ref(v___x_3459_);
v___x_3491_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___lam__1(v___x_3485_, v___x_3459_, v___x_3486_, v_value_3483_, v___x_3488_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_);
if (lean_ptr_tag(v___x_3491_) == 0)
{
lean_object* v_a_3492_; lean_object* v___x_3493_; 
v_a_3492_ = lean_ctor_get(v___x_3491_, 0);
lean_inc(v_a_3492_);
lean_dec_ref_known(v___x_3491_, 1);
lean_inc(v_userName_3481_);
v___x_3493_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__6___redArg(v_userName_3481_, v_a_3490_, v_a_3492_, v_fst_3475_, v_nondep_3484_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_);
if (lean_ptr_tag(v___x_3493_) == 0)
{
lean_object* v_a_3494_; lean_object* v___x_3496_; 
v_a_3494_ = lean_ctor_get(v___x_3493_, 0);
lean_inc(v_a_3494_);
lean_dec_ref_known(v___x_3493_, 1);
if (v_isShared_3479_ == 0)
{
lean_ctor_set(v___x_3478_, 1, v___x_3488_);
lean_ctor_set(v___x_3478_, 0, v_a_3494_);
v___x_3496_ = v___x_3478_;
goto v_reusejp_3495_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v_a_3494_);
lean_ctor_set(v_reuseFailAlloc_3500_, 1, v___x_3488_);
v___x_3496_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3495_;
}
v_reusejp_3495_:
{
size_t v___x_3497_; size_t v___x_3498_; lean_object* v___x_3499_; 
v___x_3497_ = ((size_t)1ULL);
v___x_3498_ = lean_usize_add(v_i_3463_, v___x_3497_);
v___x_3499_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7_spec__12(v___x_3459_, v___x_3460_, v_as_3461_, v_sz_3462_, v___x_3498_, v___x_3496_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_, v___y_3471_);
return v___x_3499_;
}
}
else
{
lean_object* v_a_3501_; lean_object* v___x_3503_; uint8_t v_isShared_3504_; uint8_t v_isSharedCheck_3508_; 
lean_dec(v___x_3488_);
lean_del_object(v___x_3478_);
lean_dec_ref(v___x_3459_);
v_a_3501_ = lean_ctor_get(v___x_3493_, 0);
v_isSharedCheck_3508_ = !lean_is_exclusive(v___x_3493_);
if (v_isSharedCheck_3508_ == 0)
{
v___x_3503_ = v___x_3493_;
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
else
{
lean_inc(v_a_3501_);
lean_dec(v___x_3493_);
v___x_3503_ = lean_box(0);
v_isShared_3504_ = v_isSharedCheck_3508_;
goto v_resetjp_3502_;
}
v_resetjp_3502_:
{
lean_object* v___x_3506_; 
if (v_isShared_3504_ == 0)
{
v___x_3506_ = v___x_3503_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3507_; 
v_reuseFailAlloc_3507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3507_, 0, v_a_3501_);
v___x_3506_ = v_reuseFailAlloc_3507_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
return v___x_3506_;
}
}
}
}
else
{
lean_object* v_a_3509_; lean_object* v___x_3511_; uint8_t v_isShared_3512_; uint8_t v_isSharedCheck_3516_; 
lean_dec(v_a_3490_);
lean_dec(v___x_3488_);
lean_del_object(v___x_3478_);
lean_dec(v_fst_3475_);
lean_dec_ref(v___x_3459_);
v_a_3509_ = lean_ctor_get(v___x_3491_, 0);
v_isSharedCheck_3516_ = !lean_is_exclusive(v___x_3491_);
if (v_isSharedCheck_3516_ == 0)
{
v___x_3511_ = v___x_3491_;
v_isShared_3512_ = v_isSharedCheck_3516_;
goto v_resetjp_3510_;
}
else
{
lean_inc(v_a_3509_);
lean_dec(v___x_3491_);
v___x_3511_ = lean_box(0);
v_isShared_3512_ = v_isSharedCheck_3516_;
goto v_resetjp_3510_;
}
v_resetjp_3510_:
{
lean_object* v___x_3514_; 
if (v_isShared_3512_ == 0)
{
v___x_3514_ = v___x_3511_;
goto v_reusejp_3513_;
}
else
{
lean_object* v_reuseFailAlloc_3515_; 
v_reuseFailAlloc_3515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3515_, 0, v_a_3509_);
v___x_3514_ = v_reuseFailAlloc_3515_;
goto v_reusejp_3513_;
}
v_reusejp_3513_:
{
return v___x_3514_;
}
}
}
}
else
{
lean_object* v_a_3517_; lean_object* v___x_3519_; uint8_t v_isShared_3520_; uint8_t v_isSharedCheck_3524_; 
lean_dec(v___x_3488_);
lean_del_object(v___x_3478_);
lean_dec(v_fst_3475_);
lean_dec_ref(v___x_3459_);
v_a_3517_ = lean_ctor_get(v___x_3489_, 0);
v_isSharedCheck_3524_ = !lean_is_exclusive(v___x_3489_);
if (v_isSharedCheck_3524_ == 0)
{
v___x_3519_ = v___x_3489_;
v_isShared_3520_ = v_isSharedCheck_3524_;
goto v_resetjp_3518_;
}
else
{
lean_inc(v_a_3517_);
lean_dec(v___x_3489_);
v___x_3519_ = lean_box(0);
v_isShared_3520_ = v_isSharedCheck_3524_;
goto v_resetjp_3518_;
}
v_resetjp_3518_:
{
lean_object* v___x_3522_; 
if (v_isShared_3520_ == 0)
{
v___x_3522_ = v___x_3519_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v_a_3517_);
v___x_3522_ = v_reuseFailAlloc_3523_;
goto v_reusejp_3521_;
}
v_reusejp_3521_:
{
return v___x_3522_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7___boxed(lean_object* v___x_3526_, lean_object* v___x_3527_, lean_object* v_as_3528_, lean_object* v_sz_3529_, lean_object* v_i_3530_, lean_object* v_b_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_){
_start:
{
size_t v_sz_boxed_3540_; size_t v_i_boxed_3541_; lean_object* v_res_3542_; 
v_sz_boxed_3540_ = lean_unbox_usize(v_sz_3529_);
lean_dec(v_sz_3529_);
v_i_boxed_3541_ = lean_unbox_usize(v_i_3530_);
lean_dec(v_i_3530_);
v_res_3542_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(v___x_3526_, v___x_3527_, v_as_3528_, v_sz_boxed_3540_, v_i_boxed_3541_, v_b_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_, v___y_3537_, v___y_3538_);
lean_dec(v___y_3538_);
lean_dec_ref(v___y_3537_);
lean_dec(v___y_3536_);
lean_dec_ref(v___y_3535_);
lean_dec(v___y_3534_);
lean_dec_ref(v___y_3533_);
lean_dec(v___y_3532_);
lean_dec_ref(v_as_3528_);
lean_dec(v___x_3527_);
return v_res_3542_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(lean_object* v_a_3543_, lean_object* v_x_3544_){
_start:
{
if (!lean_is_scalar(v_x_3544_))
{
lean_object* v_key_3546_; lean_object* v_tail_3547_; uint8_t v___x_3548_; 
v_key_3546_ = lean_ctor_get(v_x_3544_, 0);
v_tail_3547_ = lean_ctor_get(v_x_3544_, 2);
v___x_3548_ = l_Lean_instBEqFVarId_beq(v_key_3546_, v_a_3543_);
if (v___x_3548_ == 0)
{
v_x_3544_ = v_tail_3547_;
goto _start;
}
else
{
return v___x_3548_;
}
}
else
{
uint8_t v___x_3545_; 
v___x_3545_ = 0;
return v___x_3545_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg___boxed(lean_object* v_a_3550_, lean_object* v_x_3551_){
_start:
{
uint8_t v_res_3552_; lean_object* v_r_3553_; 
v_res_3552_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(v_a_3550_, v_x_3551_);
lean_dec(v_x_3551_);
lean_dec(v_a_3550_);
v_r_3553_ = lean_box(v_res_3552_);
return v_r_3553_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(lean_object* v_x_3554_, lean_object* v_x_3555_){
_start:
{
if (!lean_is_scalar(v_x_3555_))
{
lean_object* v_key_3556_; lean_object* v_value_3557_; lean_object* v_tail_3558_; lean_object* v___x_3560_; uint8_t v_isShared_3561_; uint8_t v_isSharedCheck_3581_; 
v_key_3556_ = lean_ctor_get(v_x_3555_, 0);
v_value_3557_ = lean_ctor_get(v_x_3555_, 1);
v_tail_3558_ = lean_ctor_get(v_x_3555_, 2);
v_isSharedCheck_3581_ = !lean_is_exclusive(v_x_3555_);
if (v_isSharedCheck_3581_ == 0)
{
v___x_3560_ = v_x_3555_;
v_isShared_3561_ = v_isSharedCheck_3581_;
goto v_resetjp_3559_;
}
else
{
lean_inc(v_tail_3558_);
lean_inc(v_value_3557_);
lean_inc(v_key_3556_);
lean_dec(v_x_3555_);
v___x_3560_ = lean_box(0);
v_isShared_3561_ = v_isSharedCheck_3581_;
goto v_resetjp_3559_;
}
v_resetjp_3559_:
{
lean_object* v___x_3562_; uint64_t v___x_3563_; uint64_t v___x_3564_; uint64_t v___x_3565_; uint64_t v_fold_3566_; uint64_t v___x_3567_; uint64_t v___x_3568_; uint64_t v___x_3569_; size_t v___x_3570_; size_t v___x_3571_; size_t v___x_3572_; size_t v___x_3573_; size_t v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3577_; 
v___x_3562_ = lean_array_get_size(v_x_3554_);
v___x_3563_ = l_Lean_instHashableFVarId_hash(v_key_3556_);
v___x_3564_ = 32ULL;
v___x_3565_ = lean_uint64_shift_right(v___x_3563_, v___x_3564_);
v_fold_3566_ = lean_uint64_xor(v___x_3563_, v___x_3565_);
v___x_3567_ = 16ULL;
v___x_3568_ = lean_uint64_shift_right(v_fold_3566_, v___x_3567_);
v___x_3569_ = lean_uint64_xor(v_fold_3566_, v___x_3568_);
v___x_3570_ = lean_uint64_to_usize(v___x_3569_);
v___x_3571_ = lean_usize_of_nat(v___x_3562_);
v___x_3572_ = ((size_t)1ULL);
v___x_3573_ = lean_usize_sub(v___x_3571_, v___x_3572_);
v___x_3574_ = lean_usize_land(v___x_3570_, v___x_3573_);
v___x_3575_ = lean_array_uget_borrowed(v_x_3554_, v___x_3574_);
lean_inc(v___x_3575_);
if (v_isShared_3561_ == 0)
{
lean_ctor_set(v___x_3560_, 2, v___x_3575_);
v___x_3577_ = v___x_3560_;
goto v_reusejp_3576_;
}
else
{
lean_object* v_reuseFailAlloc_3580_; 
v_reuseFailAlloc_3580_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3580_, 0, v_key_3556_);
lean_ctor_set(v_reuseFailAlloc_3580_, 1, v_value_3557_);
lean_ctor_set(v_reuseFailAlloc_3580_, 2, v___x_3575_);
v___x_3577_ = v_reuseFailAlloc_3580_;
goto v_reusejp_3576_;
}
v_reusejp_3576_:
{
lean_object* v___x_3578_; 
v___x_3578_ = lean_array_uset(v_x_3554_, v___x_3574_, v___x_3577_);
v_x_3554_ = v___x_3578_;
v_x_3555_ = v_tail_3558_;
goto _start;
}
}
}
else
{
return v_x_3554_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(lean_object* v_i_3582_, lean_object* v_source_3583_, lean_object* v_target_3584_){
_start:
{
lean_object* v___x_3585_; uint8_t v___x_3586_; 
v___x_3585_ = lean_array_get_size(v_source_3583_);
v___x_3586_ = lean_nat_dec_lt(v_i_3582_, v___x_3585_);
if (v___x_3586_ == 0)
{
lean_dec_ref(v_source_3583_);
lean_dec(v_i_3582_);
return v_target_3584_;
}
else
{
lean_object* v_xs_3587_; lean_object* v_es_3588_; lean_object* v___x_3589_; lean_object* v_source_3590_; lean_object* v_target_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; 
v_xs_3587_ = lean_ensure_exclusive_array(v_source_3583_);
v_es_3588_ = lean_array_fget_borrowed(v_xs_3587_, v_i_3582_);
v___x_3589_ = lean_box(0);
v_source_3590_ = lean_array_fset_exclusive_no_dec(v_xs_3587_, v_i_3582_, v___x_3589_);
v_target_3591_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(v_target_3584_, v_es_3588_);
v___x_3592_ = lean_unsigned_to_nat(1u);
v___x_3593_ = lean_nat_add(v_i_3582_, v___x_3592_);
lean_dec(v_i_3582_);
v_i_3582_ = v___x_3593_;
v_source_3583_ = v_source_3590_;
v_target_3584_ = v_target_3591_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(lean_object* v_data_3595_){
_start:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v_nbuckets_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; 
v___x_3596_ = lean_array_get_size(v_data_3595_);
v___x_3597_ = lean_unsigned_to_nat(2u);
v_nbuckets_3598_ = lean_nat_mul(v___x_3596_, v___x_3597_);
v___x_3599_ = lean_unsigned_to_nat(0u);
v___x_3600_ = lean_box(0);
v___x_3601_ = lean_mk_array(v_nbuckets_3598_, v___x_3600_);
v___x_3602_ = lean_array_propagate_mark(v_data_3595_, v___x_3601_);
v___x_3603_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(v___x_3599_, v_data_3595_, v___x_3602_);
return v___x_3603_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(lean_object* v_a_3604_, lean_object* v_b_3605_, lean_object* v_x_3606_){
_start:
{
if (!lean_is_scalar(v_x_3606_))
{
lean_object* v_key_3607_; lean_object* v_value_3608_; lean_object* v_tail_3609_; lean_object* v___x_3611_; uint8_t v_isShared_3612_; uint8_t v_isSharedCheck_3621_; 
v_key_3607_ = lean_ctor_get(v_x_3606_, 0);
v_value_3608_ = lean_ctor_get(v_x_3606_, 1);
v_tail_3609_ = lean_ctor_get(v_x_3606_, 2);
v_isSharedCheck_3621_ = !lean_is_exclusive(v_x_3606_);
if (v_isSharedCheck_3621_ == 0)
{
v___x_3611_ = v_x_3606_;
v_isShared_3612_ = v_isSharedCheck_3621_;
goto v_resetjp_3610_;
}
else
{
lean_inc(v_tail_3609_);
lean_inc(v_value_3608_);
lean_inc(v_key_3607_);
lean_dec(v_x_3606_);
v___x_3611_ = lean_box(0);
v_isShared_3612_ = v_isSharedCheck_3621_;
goto v_resetjp_3610_;
}
v_resetjp_3610_:
{
uint8_t v___x_3613_; 
v___x_3613_ = l_Lean_instBEqFVarId_beq(v_key_3607_, v_a_3604_);
if (v___x_3613_ == 0)
{
lean_object* v___x_3614_; lean_object* v___x_3616_; 
v___x_3614_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(v_a_3604_, v_b_3605_, v_tail_3609_);
if (v_isShared_3612_ == 0)
{
lean_ctor_set(v___x_3611_, 2, v___x_3614_);
v___x_3616_ = v___x_3611_;
goto v_reusejp_3615_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v_key_3607_);
lean_ctor_set(v_reuseFailAlloc_3617_, 1, v_value_3608_);
lean_ctor_set(v_reuseFailAlloc_3617_, 2, v___x_3614_);
v___x_3616_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3615_;
}
v_reusejp_3615_:
{
return v___x_3616_;
}
}
else
{
lean_object* v___x_3619_; 
lean_dec(v_value_3608_);
lean_dec(v_key_3607_);
if (v_isShared_3612_ == 0)
{
lean_ctor_set(v___x_3611_, 1, v_b_3605_);
lean_ctor_set(v___x_3611_, 0, v_a_3604_);
v___x_3619_ = v___x_3611_;
goto v_reusejp_3618_;
}
else
{
lean_object* v_reuseFailAlloc_3620_; 
v_reuseFailAlloc_3620_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3620_, 0, v_a_3604_);
lean_ctor_set(v_reuseFailAlloc_3620_, 1, v_b_3605_);
lean_ctor_set(v_reuseFailAlloc_3620_, 2, v_tail_3609_);
v___x_3619_ = v_reuseFailAlloc_3620_;
goto v_reusejp_3618_;
}
v_reusejp_3618_:
{
return v___x_3619_;
}
}
}
}
else
{
lean_dec(v_b_3605_);
lean_dec(v_a_3604_);
return v_x_3606_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(lean_object* v_m_3622_, lean_object* v_a_3623_, lean_object* v_b_3624_){
_start:
{
lean_object* v_size_3625_; lean_object* v_buckets_3626_; lean_object* v___x_3628_; uint8_t v_isShared_3629_; uint8_t v_isSharedCheck_3669_; 
v_size_3625_ = lean_ctor_get(v_m_3622_, 0);
v_buckets_3626_ = lean_ctor_get(v_m_3622_, 1);
v_isSharedCheck_3669_ = !lean_is_exclusive(v_m_3622_);
if (v_isSharedCheck_3669_ == 0)
{
v___x_3628_ = v_m_3622_;
v_isShared_3629_ = v_isSharedCheck_3669_;
goto v_resetjp_3627_;
}
else
{
lean_inc(v_buckets_3626_);
lean_inc(v_size_3625_);
lean_dec(v_m_3622_);
v___x_3628_ = lean_box(0);
v_isShared_3629_ = v_isSharedCheck_3669_;
goto v_resetjp_3627_;
}
v_resetjp_3627_:
{
lean_object* v___x_3630_; uint64_t v___x_3631_; uint64_t v___x_3632_; uint64_t v___x_3633_; uint64_t v_fold_3634_; uint64_t v___x_3635_; uint64_t v___x_3636_; uint64_t v___x_3637_; size_t v___x_3638_; size_t v___x_3639_; size_t v___x_3640_; size_t v___x_3641_; size_t v___x_3642_; lean_object* v_bkt_3643_; uint8_t v___x_3644_; 
v___x_3630_ = lean_array_get_size(v_buckets_3626_);
v___x_3631_ = l_Lean_instHashableFVarId_hash(v_a_3623_);
v___x_3632_ = 32ULL;
v___x_3633_ = lean_uint64_shift_right(v___x_3631_, v___x_3632_);
v_fold_3634_ = lean_uint64_xor(v___x_3631_, v___x_3633_);
v___x_3635_ = 16ULL;
v___x_3636_ = lean_uint64_shift_right(v_fold_3634_, v___x_3635_);
v___x_3637_ = lean_uint64_xor(v_fold_3634_, v___x_3636_);
v___x_3638_ = lean_uint64_to_usize(v___x_3637_);
v___x_3639_ = lean_usize_of_nat(v___x_3630_);
v___x_3640_ = ((size_t)1ULL);
v___x_3641_ = lean_usize_sub(v___x_3639_, v___x_3640_);
v___x_3642_ = lean_usize_land(v___x_3638_, v___x_3641_);
v_bkt_3643_ = lean_array_uget_borrowed(v_buckets_3626_, v___x_3642_);
v___x_3644_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(v_a_3623_, v_bkt_3643_);
if (v___x_3644_ == 0)
{
lean_object* v___x_3645_; lean_object* v_size_x27_3646_; lean_object* v___x_3647_; lean_object* v_buckets_x27_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; uint8_t v___x_3654_; 
v___x_3645_ = lean_unsigned_to_nat(1u);
v_size_x27_3646_ = lean_nat_add(v_size_3625_, v___x_3645_);
lean_dec(v_size_3625_);
lean_inc(v_bkt_3643_);
v___x_3647_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3647_, 0, v_a_3623_);
lean_ctor_set(v___x_3647_, 1, v_b_3624_);
lean_ctor_set(v___x_3647_, 2, v_bkt_3643_);
v_buckets_x27_3648_ = lean_array_uset(v_buckets_3626_, v___x_3642_, v___x_3647_);
v___x_3649_ = lean_unsigned_to_nat(4u);
v___x_3650_ = lean_nat_mul(v_size_x27_3646_, v___x_3649_);
v___x_3651_ = lean_unsigned_to_nat(3u);
v___x_3652_ = lean_nat_div(v___x_3650_, v___x_3651_);
lean_dec(v___x_3650_);
v___x_3653_ = lean_array_get_size(v_buckets_x27_3648_);
v___x_3654_ = lean_nat_dec_le(v___x_3652_, v___x_3653_);
lean_dec(v___x_3652_);
if (v___x_3654_ == 0)
{
lean_object* v_val_3655_; lean_object* v___x_3657_; 
v_val_3655_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(v_buckets_x27_3648_);
if (v_isShared_3629_ == 0)
{
lean_ctor_set(v___x_3628_, 1, v_val_3655_);
lean_ctor_set(v___x_3628_, 0, v_size_x27_3646_);
v___x_3657_ = v___x_3628_;
goto v_reusejp_3656_;
}
else
{
lean_object* v_reuseFailAlloc_3658_; 
v_reuseFailAlloc_3658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3658_, 0, v_size_x27_3646_);
lean_ctor_set(v_reuseFailAlloc_3658_, 1, v_val_3655_);
v___x_3657_ = v_reuseFailAlloc_3658_;
goto v_reusejp_3656_;
}
v_reusejp_3656_:
{
return v___x_3657_;
}
}
else
{
lean_object* v___x_3660_; 
if (v_isShared_3629_ == 0)
{
lean_ctor_set(v___x_3628_, 1, v_buckets_x27_3648_);
lean_ctor_set(v___x_3628_, 0, v_size_x27_3646_);
v___x_3660_ = v___x_3628_;
goto v_reusejp_3659_;
}
else
{
lean_object* v_reuseFailAlloc_3661_; 
v_reuseFailAlloc_3661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3661_, 0, v_size_x27_3646_);
lean_ctor_set(v_reuseFailAlloc_3661_, 1, v_buckets_x27_3648_);
v___x_3660_ = v_reuseFailAlloc_3661_;
goto v_reusejp_3659_;
}
v_reusejp_3659_:
{
return v___x_3660_;
}
}
}
else
{
lean_object* v___x_3662_; lean_object* v_buckets_x27_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3667_; 
lean_inc(v_bkt_3643_);
v___x_3662_ = lean_box(0);
v_buckets_x27_3663_ = lean_array_uset(v_buckets_3626_, v___x_3642_, v___x_3662_);
v___x_3664_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(v_a_3623_, v_b_3624_, v_bkt_3643_);
v___x_3665_ = lean_array_uset(v_buckets_x27_3663_, v___x_3642_, v___x_3664_);
if (v_isShared_3629_ == 0)
{
lean_ctor_set(v___x_3628_, 1, v___x_3665_);
v___x_3667_ = v___x_3628_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v_size_3625_);
lean_ctor_set(v_reuseFailAlloc_3668_, 1, v___x_3665_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(lean_object* v_as_3670_, size_t v_sz_3671_, size_t v_i_3672_, lean_object* v_b_3673_){
_start:
{
uint8_t v___x_3675_; 
v___x_3675_ = lean_usize_dec_lt(v_i_3672_, v_sz_3671_);
if (v___x_3675_ == 0)
{
lean_object* v___x_3676_; 
v___x_3676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3676_, 0, v_b_3673_);
return v___x_3676_;
}
else
{
lean_object* v_fst_3677_; lean_object* v_snd_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3694_; 
v_fst_3677_ = lean_ctor_get(v_b_3673_, 0);
v_snd_3678_ = lean_ctor_get(v_b_3673_, 1);
v_isSharedCheck_3694_ = !lean_is_exclusive(v_b_3673_);
if (v_isSharedCheck_3694_ == 0)
{
v___x_3680_ = v_b_3673_;
v_isShared_3681_ = v_isSharedCheck_3694_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_snd_3678_);
lean_inc(v_fst_3677_);
lean_dec(v_b_3673_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3694_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v_a_3682_; lean_object* v_fvar_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3689_; 
v_a_3682_ = lean_array_uget_borrowed(v_as_3670_, v_i_3672_);
v_fvar_3683_ = lean_ctor_get(v_a_3682_, 0);
v___x_3684_ = l_Lean_Expr_fvarId_x21(v_fvar_3683_);
lean_inc(v_snd_3678_);
v___x_3685_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(v_fst_3677_, v___x_3684_, v_snd_3678_);
v___x_3686_ = lean_unsigned_to_nat(1u);
v___x_3687_ = lean_nat_add(v_snd_3678_, v___x_3686_);
lean_dec(v_snd_3678_);
if (v_isShared_3681_ == 0)
{
lean_ctor_set(v___x_3680_, 1, v___x_3687_);
lean_ctor_set(v___x_3680_, 0, v___x_3685_);
v___x_3689_ = v___x_3680_;
goto v_reusejp_3688_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v___x_3685_);
lean_ctor_set(v_reuseFailAlloc_3693_, 1, v___x_3687_);
v___x_3689_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3688_;
}
v_reusejp_3688_:
{
size_t v___x_3690_; size_t v___x_3691_; 
v___x_3690_ = ((size_t)1ULL);
v___x_3691_ = lean_usize_add(v_i_3672_, v___x_3690_);
v_i_3672_ = v___x_3691_;
v_b_3673_ = v___x_3689_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg___boxed(lean_object* v_as_3695_, lean_object* v_sz_3696_, lean_object* v_i_3697_, lean_object* v_b_3698_, lean_object* v___y_3699_){
_start:
{
size_t v_sz_boxed_3700_; size_t v_i_boxed_3701_; lean_object* v_res_3702_; 
v_sz_boxed_3700_ = lean_unbox_usize(v_sz_3696_);
lean_dec(v_sz_3696_);
v_i_boxed_3701_ = lean_unbox_usize(v_i_3697_);
lean_dec(v_i_3697_);
v_res_3702_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(v_as_3695_, v_sz_boxed_3700_, v_i_boxed_3701_, v_b_3698_);
lean_dec_ref(v_as_3695_);
return v_res_3702_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0(void){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v___x_3703_ = lean_box(0);
v___x_3704_ = lean_unsigned_to_nat(16u);
v___x_3705_ = lean_mk_array(v___x_3704_, v___x_3703_);
return v___x_3705_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1(void){
_start:
{
lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3706_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__0);
v___x_3707_ = lean_unsigned_to_nat(0u);
v___x_3708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3708_, 0, v___x_3707_);
lean_ctor_set(v___x_3708_, 1, v___x_3706_);
return v___x_3708_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2(void){
_start:
{
lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3709_ = lean_unsigned_to_nat(0u);
v___x_3710_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__1);
v___x_3711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3711_, 0, v___x_3710_);
lean_ctor_set(v___x_3711_, 1, v___x_3709_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(lean_object* v_e_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_){
_start:
{
lean_object* v___x_3721_; lean_object* v_decls_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; uint8_t v___x_3725_; 
v___x_3721_ = lean_st_ref_get(v_a_3713_);
v_decls_3722_ = lean_ctor_get(v___x_3721_, 3);
lean_inc_ref(v_decls_3722_);
lean_dec(v___x_3721_);
v___x_3723_ = lean_array_get_size(v_decls_3722_);
v___x_3724_ = lean_unsigned_to_nat(0u);
v___x_3725_ = lean_nat_dec_eq(v___x_3723_, v___x_3724_);
if (v___x_3725_ == 0)
{
lean_object* v___x_3726_; lean_object* v___x_3727_; size_t v_sz_3728_; size_t v___x_3729_; lean_object* v___x_3730_; 
v___x_3726_ = lean_unsigned_to_nat(16u);
v___x_3727_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___closed__2);
v_sz_3728_ = lean_array_size(v_decls_3722_);
v___x_3729_ = ((size_t)0ULL);
v___x_3730_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(v_decls_3722_, v_sz_3728_, v___x_3729_, v___x_3727_);
if (lean_ptr_tag(v___x_3730_) == 0)
{
lean_object* v_a_3731_; lean_object* v_fst_3732_; lean_object* v___x_3734_; uint8_t v_isShared_3735_; uint8_t v_isSharedCheck_3782_; 
v_a_3731_ = lean_ctor_get(v___x_3730_, 0);
lean_inc(v_a_3731_);
lean_dec_ref_known(v___x_3730_, 1);
v_fst_3732_ = lean_ctor_get(v_a_3731_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v_a_3731_);
if (v_isSharedCheck_3782_ == 0)
{
lean_object* v_unused_3783_; 
v_unused_3783_ = lean_ctor_get(v_a_3731_, 1);
lean_dec(v_unused_3783_);
v___x_3734_ = v_a_3731_;
v_isShared_3735_ = v_isSharedCheck_3782_;
goto v_resetjp_3733_;
}
else
{
lean_inc(v_fst_3732_);
lean_dec(v_a_3731_);
v___x_3734_ = lean_box(0);
v_isShared_3735_ = v_isSharedCheck_3782_;
goto v_resetjp_3733_;
}
v_resetjp_3733_:
{
lean_object* v_a_3737_; lean_object* v___x_3761_; uint8_t v_debug_3762_; lean_object* v___x_3763_; lean_object* v___f_3764_; lean_object* v___x_3765_; lean_object* v_env_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; 
v___x_3761_ = lean_st_ref_get(v_a_3715_);
v_debug_3762_ = lean_ctor_get_uint8(v___x_3761_, sizeof(void*)*13);
lean_dec(v___x_3761_);
v___x_3763_ = lean_box(v_debug_3762_);
lean_inc(v_fst_3732_);
v___f_3764_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___lam__0___boxed), 8, 6);
lean_closure_set(v___f_3764_, 0, v_e_3712_);
lean_closure_set(v___f_3764_, 1, v___x_3726_);
lean_closure_set(v___f_3764_, 2, v___x_3724_);
lean_closure_set(v___f_3764_, 3, v_fst_3732_);
lean_closure_set(v___f_3764_, 4, v___x_3723_);
lean_closure_set(v___f_3764_, 5, v___x_3763_);
v___x_3765_ = lean_st_ref_get(v_a_3719_);
v_env_3766_ = lean_ctor_get(v___x_3765_, 0);
lean_inc_ref(v_env_3766_);
lean_dec(v___x_3765_);
v___x_3767_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_3767_, 0, v_env_3766_);
lean_ctor_set_uint8(v___x_3767_, sizeof(void*)*1, v___x_3725_);
lean_ctor_set_uint8(v___x_3767_, sizeof(void*)*1 + 1, v___x_3725_);
v___x_3768_ = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_3764_, v___x_3767_, v_a_3715_);
if (lean_ptr_tag(v___x_3768_) == 0)
{
lean_object* v_a_3769_; 
v_a_3769_ = lean_ctor_get(v___x_3768_, 0);
lean_inc(v_a_3769_);
lean_dec_ref_known(v___x_3768_, 1);
if (lean_obj_tag(v_a_3769_) == 0)
{
lean_object* v___x_3770_; lean_object* v___x_3771_; 
lean_dec_ref_known(v_a_3769_, 1);
v___x_3770_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv___redArg___closed__2);
v___x_3771_ = l_panic___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_substEnv_spec__1(v___x_3770_, v_a_3714_, v_a_3715_, v_a_3716_, v_a_3717_, v_a_3718_, v_a_3719_);
if (lean_ptr_tag(v___x_3771_) == 0)
{
lean_object* v_a_3772_; 
v_a_3772_ = lean_ctor_get(v___x_3771_, 0);
lean_inc(v_a_3772_);
lean_dec_ref_known(v___x_3771_, 1);
v_a_3737_ = v_a_3772_;
goto v___jp_3736_;
}
else
{
lean_del_object(v___x_3734_);
lean_dec(v_fst_3732_);
lean_dec_ref(v_decls_3722_);
return v___x_3771_;
}
}
else
{
lean_object* v_a_3773_; 
v_a_3773_ = lean_ctor_get(v_a_3769_, 0);
lean_inc(v_a_3773_);
lean_dec_ref_known(v_a_3769_, 1);
v_a_3737_ = v_a_3773_;
goto v___jp_3736_;
}
}
else
{
lean_object* v_a_3774_; lean_object* v___x_3776_; uint8_t v_isShared_3777_; uint8_t v_isSharedCheck_3781_; 
lean_del_object(v___x_3734_);
lean_dec(v_fst_3732_);
lean_dec_ref(v_decls_3722_);
v_a_3774_ = lean_ctor_get(v___x_3768_, 0);
v_isSharedCheck_3781_ = !lean_is_exclusive(v___x_3768_);
if (v_isSharedCheck_3781_ == 0)
{
v___x_3776_ = v___x_3768_;
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
else
{
lean_inc(v_a_3774_);
lean_dec(v___x_3768_);
v___x_3776_ = lean_box(0);
v_isShared_3777_ = v_isSharedCheck_3781_;
goto v_resetjp_3775_;
}
v_resetjp_3775_:
{
lean_object* v___x_3779_; 
if (v_isShared_3777_ == 0)
{
v___x_3779_ = v___x_3776_;
goto v_reusejp_3778_;
}
else
{
lean_object* v_reuseFailAlloc_3780_; 
v_reuseFailAlloc_3780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3780_, 0, v_a_3774_);
v___x_3779_ = v_reuseFailAlloc_3780_;
goto v_reusejp_3778_;
}
v_reusejp_3778_:
{
return v___x_3779_;
}
}
}
v___jp_3736_:
{
lean_object* v___x_3738_; lean_object* v___x_3740_; 
v___x_3738_ = l_Array_reverse___redArg(v_decls_3722_);
if (v_isShared_3735_ == 0)
{
lean_ctor_set(v___x_3734_, 1, v___x_3723_);
lean_ctor_set(v___x_3734_, 0, v_a_3737_);
v___x_3740_ = v___x_3734_;
goto v_reusejp_3739_;
}
else
{
lean_object* v_reuseFailAlloc_3760_; 
v_reuseFailAlloc_3760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3760_, 0, v_a_3737_);
lean_ctor_set(v_reuseFailAlloc_3760_, 1, v___x_3723_);
v___x_3740_ = v_reuseFailAlloc_3760_;
goto v_reusejp_3739_;
}
v_reusejp_3739_:
{
size_t v_sz_3741_; lean_object* v___x_3742_; 
v_sz_3741_ = lean_array_size(v___x_3738_);
v___x_3742_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__7(v_fst_3732_, v___x_3723_, v___x_3738_, v_sz_3741_, v___x_3729_, v___x_3740_, v_a_3713_, v_a_3714_, v_a_3715_, v_a_3716_, v_a_3717_, v_a_3718_, v_a_3719_);
lean_dec_ref(v___x_3738_);
if (lean_ptr_tag(v___x_3742_) == 0)
{
lean_object* v_a_3743_; lean_object* v___x_3745_; uint8_t v_isShared_3746_; uint8_t v_isSharedCheck_3751_; 
v_a_3743_ = lean_ctor_get(v___x_3742_, 0);
v_isSharedCheck_3751_ = !lean_is_exclusive(v___x_3742_);
if (v_isSharedCheck_3751_ == 0)
{
v___x_3745_ = v___x_3742_;
v_isShared_3746_ = v_isSharedCheck_3751_;
goto v_resetjp_3744_;
}
else
{
lean_inc(v_a_3743_);
lean_dec(v___x_3742_);
v___x_3745_ = lean_box(0);
v_isShared_3746_ = v_isSharedCheck_3751_;
goto v_resetjp_3744_;
}
v_resetjp_3744_:
{
lean_object* v_fst_3747_; lean_object* v___x_3749_; 
v_fst_3747_ = lean_ctor_get(v_a_3743_, 0);
lean_inc(v_fst_3747_);
lean_dec(v_a_3743_);
if (v_isShared_3746_ == 0)
{
lean_ctor_set(v___x_3745_, 0, v_fst_3747_);
v___x_3749_ = v___x_3745_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3750_; 
v_reuseFailAlloc_3750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3750_, 0, v_fst_3747_);
v___x_3749_ = v_reuseFailAlloc_3750_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
return v___x_3749_;
}
}
}
else
{
lean_object* v_a_3752_; lean_object* v___x_3754_; uint8_t v_isShared_3755_; uint8_t v_isSharedCheck_3759_; 
v_a_3752_ = lean_ctor_get(v___x_3742_, 0);
v_isSharedCheck_3759_ = !lean_is_exclusive(v___x_3742_);
if (v_isSharedCheck_3759_ == 0)
{
v___x_3754_ = v___x_3742_;
v_isShared_3755_ = v_isSharedCheck_3759_;
goto v_resetjp_3753_;
}
else
{
lean_inc(v_a_3752_);
lean_dec(v___x_3742_);
v___x_3754_ = lean_box(0);
v_isShared_3755_ = v_isSharedCheck_3759_;
goto v_resetjp_3753_;
}
v_resetjp_3753_:
{
lean_object* v___x_3757_; 
if (v_isShared_3755_ == 0)
{
v___x_3757_ = v___x_3754_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3758_; 
v_reuseFailAlloc_3758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3758_, 0, v_a_3752_);
v___x_3757_ = v_reuseFailAlloc_3758_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
return v___x_3757_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3784_; lean_object* v___x_3786_; uint8_t v_isShared_3787_; uint8_t v_isSharedCheck_3791_; 
lean_dec_ref(v_decls_3722_);
lean_dec_ref(v_e_3712_);
v_a_3784_ = lean_ctor_get(v___x_3730_, 0);
v_isSharedCheck_3791_ = !lean_is_exclusive(v___x_3730_);
if (v_isSharedCheck_3791_ == 0)
{
v___x_3786_ = v___x_3730_;
v_isShared_3787_ = v_isSharedCheck_3791_;
goto v_resetjp_3785_;
}
else
{
lean_inc(v_a_3784_);
lean_dec(v___x_3730_);
v___x_3786_ = lean_box(0);
v_isShared_3787_ = v_isSharedCheck_3791_;
goto v_resetjp_3785_;
}
v_resetjp_3785_:
{
lean_object* v___x_3789_; 
if (v_isShared_3787_ == 0)
{
v___x_3789_ = v___x_3786_;
goto v_reusejp_3788_;
}
else
{
lean_object* v_reuseFailAlloc_3790_; 
v_reuseFailAlloc_3790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3790_, 0, v_a_3784_);
v___x_3789_ = v_reuseFailAlloc_3790_;
goto v_reusejp_3788_;
}
v_reusejp_3788_:
{
return v___x_3789_;
}
}
}
}
else
{
lean_object* v___x_3792_; 
lean_dec_ref(v_decls_3722_);
v___x_3792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3792_, 0, v_e_3712_);
return v___x_3792_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets___boxed(lean_object* v_e_3793_, lean_object* v_a_3794_, lean_object* v_a_3795_, lean_object* v_a_3796_, lean_object* v_a_3797_, lean_object* v_a_3798_, lean_object* v_a_3799_, lean_object* v_a_3800_, lean_object* v_a_3801_){
_start:
{
lean_object* v_res_3802_; 
v_res_3802_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(v_e_3793_, v_a_3794_, v_a_3795_, v_a_3796_, v_a_3797_, v_a_3798_, v_a_3799_, v_a_3800_);
lean_dec(v_a_3800_);
lean_dec_ref(v_a_3799_);
lean_dec(v_a_3798_);
lean_dec_ref(v_a_3797_);
lean_dec(v_a_3796_);
lean_dec_ref(v_a_3795_);
lean_dec(v_a_3794_);
return v_res_3802_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0(lean_object* v_00_u03b2_3803_, lean_object* v_m_3804_, lean_object* v_a_3805_, lean_object* v_b_3806_){
_start:
{
lean_object* v___x_3807_; 
v___x_3807_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0___redArg(v_m_3804_, v_a_3805_, v_b_3806_);
return v___x_3807_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1(lean_object* v_as_3808_, size_t v_sz_3809_, size_t v_i_3810_, lean_object* v_b_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_){
_start:
{
lean_object* v___x_3820_; 
v___x_3820_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___redArg(v_as_3808_, v_sz_3809_, v_i_3810_, v_b_3811_);
return v___x_3820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1___boxed(lean_object* v_as_3821_, lean_object* v_sz_3822_, lean_object* v_i_3823_, lean_object* v_b_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_){
_start:
{
size_t v_sz_boxed_3833_; size_t v_i_boxed_3834_; lean_object* v_res_3835_; 
v_sz_boxed_3833_ = lean_unbox_usize(v_sz_3822_);
lean_dec(v_sz_3822_);
v_i_boxed_3834_ = lean_unbox_usize(v_i_3823_);
lean_dec(v_i_3823_);
v_res_3835_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__1(v_as_3821_, v_sz_boxed_3833_, v_i_boxed_3834_, v_b_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_);
lean_dec(v___y_3831_);
lean_dec_ref(v___y_3830_);
lean_dec(v___y_3829_);
lean_dec_ref(v___y_3828_);
lean_dec(v___y_3827_);
lean_dec_ref(v___y_3826_);
lean_dec(v___y_3825_);
lean_dec_ref(v_as_3821_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2(lean_object* v_00_u03b2_3836_, lean_object* v_m_3837_, lean_object* v_a_3838_){
_start:
{
lean_object* v___x_3839_; 
v___x_3839_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___redArg(v_m_3837_, v_a_3838_);
return v___x_3839_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2___boxed(lean_object* v_00_u03b2_3840_, lean_object* v_m_3841_, lean_object* v_a_3842_){
_start:
{
lean_object* v_res_3843_; 
v_res_3843_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2(v_00_u03b2_3840_, v_m_3841_, v_a_3842_);
lean_dec(v_a_3842_);
lean_dec_ref(v_m_3841_);
return v_res_3843_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0(lean_object* v_00_u03b2_3844_, lean_object* v_a_3845_, lean_object* v_x_3846_){
_start:
{
uint8_t v___x_3847_; 
v___x_3847_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___redArg(v_a_3845_, v_x_3846_);
return v___x_3847_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3848_, lean_object* v_a_3849_, lean_object* v_x_3850_){
_start:
{
uint8_t v_res_3851_; lean_object* v_r_3852_; 
v_res_3851_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__0(v_00_u03b2_3848_, v_a_3849_, v_x_3850_);
lean_dec(v_x_3850_);
lean_dec(v_a_3849_);
v_r_3852_ = lean_box(v_res_3851_);
return v_r_3852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1(lean_object* v_00_u03b2_3853_, lean_object* v_data_3854_){
_start:
{
lean_object* v___x_3855_; 
v___x_3855_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1___redArg(v_data_3854_);
return v___x_3855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2(lean_object* v_00_u03b2_3856_, lean_object* v_a_3857_, lean_object* v_b_3858_, lean_object* v_x_3859_){
_start:
{
lean_object* v___x_3860_; 
v___x_3860_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__2___redArg(v_a_3857_, v_b_3858_, v_x_3859_);
return v___x_3860_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5(lean_object* v_00_u03b2_3861_, lean_object* v_a_3862_, lean_object* v_x_3863_){
_start:
{
lean_object* v___x_3864_; 
v___x_3864_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___redArg(v_a_3862_, v_x_3863_);
return v___x_3864_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5___boxed(lean_object* v_00_u03b2_3865_, lean_object* v_a_3866_, lean_object* v_x_3867_){
_start:
{
lean_object* v_res_3868_; 
v_res_3868_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__2_spec__5(v_00_u03b2_3865_, v_a_3866_, v_x_3867_);
lean_dec(v_x_3867_);
lean_dec(v_a_3866_);
return v_res_3868_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_3869_, lean_object* v_i_3870_, lean_object* v_source_3871_, lean_object* v_target_3872_){
_start:
{
lean_object* v___x_3873_; 
v___x_3873_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5___redArg(v_i_3870_, v_source_3871_, v_target_3872_);
return v___x_3873_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10(lean_object* v_00_u03b2_3874_, lean_object* v_x_3875_, lean_object* v_x_3876_){
_start:
{
lean_object* v___x_3877_; 
v___x_3877_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets_spec__0_spec__1_spec__5_spec__10___redArg(v_x_3875_, v_x_3876_);
return v___x_3877_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(lean_object* v_msg_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_){
_start:
{
lean_object* v_ref_3884_; lean_object* v___x_3885_; lean_object* v_a_3886_; lean_object* v___x_3888_; uint8_t v_isShared_3889_; uint8_t v_isSharedCheck_3894_; 
v_ref_3884_ = lean_ctor_get(v___y_3881_, 2);
v___x_3885_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go_spec__5_spec__5(v_msg_3878_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_);
v_a_3886_ = lean_ctor_get(v___x_3885_, 0);
v_isSharedCheck_3894_ = !lean_is_exclusive(v___x_3885_);
if (v_isSharedCheck_3894_ == 0)
{
v___x_3888_ = v___x_3885_;
v_isShared_3889_ = v_isSharedCheck_3894_;
goto v_resetjp_3887_;
}
else
{
lean_inc(v_a_3886_);
lean_dec(v___x_3885_);
v___x_3888_ = lean_box(0);
v_isShared_3889_ = v_isSharedCheck_3894_;
goto v_resetjp_3887_;
}
v_resetjp_3887_:
{
lean_object* v___x_3890_; lean_object* v___x_3892_; 
lean_inc(v_ref_3884_);
v___x_3890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3890_, 0, v_ref_3884_);
lean_ctor_set(v___x_3890_, 1, v_a_3886_);
if (v_isShared_3889_ == 0)
{
lean_ctor_set_tag(v___x_3888_, 1);
lean_ctor_set(v___x_3888_, 0, v___x_3890_);
v___x_3892_ = v___x_3888_;
goto v_reusejp_3891_;
}
else
{
lean_object* v_reuseFailAlloc_3893_; 
v_reuseFailAlloc_3893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3893_, 0, v___x_3890_);
v___x_3892_ = v_reuseFailAlloc_3893_;
goto v_reusejp_3891_;
}
v_reusejp_3891_:
{
return v___x_3892_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg___boxed(lean_object* v_msg_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_){
_start:
{
lean_object* v_res_3901_; 
v_res_3901_ = l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(v_msg_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_);
lean_dec(v___y_3899_);
lean_dec_ref(v___y_3898_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
return v_res_3901_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__0(void){
_start:
{
lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___x_3902_ = lean_box(0);
v___x_3903_ = lean_unsigned_to_nat(16u);
v___x_3904_ = lean_mk_array(v___x_3903_, v___x_3902_);
return v___x_3904_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__1(void){
_start:
{
lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; 
v___x_3905_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__0, &l_Lean_Meta_Sym_liftLets___closed__0_once, _init_l_Lean_Meta_Sym_liftLets___closed__0);
v___x_3906_ = lean_unsigned_to_nat(0u);
v___x_3907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3907_, 0, v___x_3906_);
lean_ctor_set(v___x_3907_, 1, v___x_3905_);
return v___x_3907_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__3(void){
_start:
{
lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; 
v___x_3910_ = ((lean_object*)(l_Lean_Meta_Sym_liftLets___closed__2));
v___x_3911_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__1, &l_Lean_Meta_Sym_liftLets___closed__1_once, _init_l_Lean_Meta_Sym_liftLets___closed__1);
v___x_3912_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3912_, 0, v___x_3911_);
lean_ctor_set(v___x_3912_, 1, v___x_3911_);
lean_ctor_set(v___x_3912_, 2, v___x_3911_);
lean_ctor_set(v___x_3912_, 3, v___x_3910_);
lean_ctor_set(v___x_3912_, 4, v___x_3911_);
return v___x_3912_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_liftLets___closed__5(void){
_start:
{
lean_object* v___x_3914_; lean_object* v___x_3915_; 
v___x_3914_ = ((lean_object*)(l_Lean_Meta_Sym_liftLets___closed__4));
v___x_3915_ = l_Lean_stringToMessageData(v___x_3914_);
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_liftLets(lean_object* v_e_3916_, lean_object* v_a_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_){
_start:
{
lean_object* v___y_3925_; lean_object* v___y_3926_; lean_object* v___y_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3930_; uint8_t v___x_3946_; 
v___x_3946_ = l_Lean_Expr_hasLooseBVars(v_e_3916_);
if (v___x_3946_ == 0)
{
v___y_3925_ = v_a_3917_;
v___y_3926_ = v_a_3918_;
v___y_3927_ = v_a_3919_;
v___y_3928_ = v_a_3920_;
v___y_3929_ = v_a_3921_;
v___y_3930_ = v_a_3922_;
goto v___jp_3924_;
}
else
{
lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v_a_3949_; lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3956_; 
lean_dec_ref(v_e_3916_);
v___x_3947_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__5, &l_Lean_Meta_Sym_liftLets___closed__5_once, _init_l_Lean_Meta_Sym_liftLets___closed__5);
v___x_3948_ = l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(v___x_3947_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_);
v_a_3949_ = lean_ctor_get(v___x_3948_, 0);
v_isSharedCheck_3956_ = !lean_is_exclusive(v___x_3948_);
if (v_isSharedCheck_3956_ == 0)
{
v___x_3951_ = v___x_3948_;
v_isShared_3952_ = v_isSharedCheck_3956_;
goto v_resetjp_3950_;
}
else
{
lean_inc(v_a_3949_);
lean_dec(v___x_3948_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3956_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___x_3954_; 
if (v_isShared_3952_ == 0)
{
v___x_3954_ = v___x_3951_;
goto v_reusejp_3953_;
}
else
{
lean_object* v_reuseFailAlloc_3955_; 
v_reuseFailAlloc_3955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3955_, 0, v_a_3949_);
v___x_3954_ = v_reuseFailAlloc_3955_;
goto v_reusejp_3953_;
}
v_reusejp_3953_:
{
return v___x_3954_;
}
}
}
v___jp_3924_:
{
lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; 
v___x_3931_ = lean_obj_once(&l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3, &l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3_once, _init_l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go___closed__3);
v___x_3932_ = lean_obj_once(&l_Lean_Meta_Sym_liftLets___closed__3, &l_Lean_Meta_Sym_liftLets___closed__3_once, _init_l_Lean_Meta_Sym_liftLets___closed__3);
v___x_3933_ = lean_st_mk_ref(v___x_3932_);
v___x_3934_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_go(v___x_3931_, v_e_3916_, v___x_3933_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_);
if (lean_ptr_tag(v___x_3934_) == 0)
{
lean_object* v_a_3935_; lean_object* v___x_3936_; 
v_a_3935_ = lean_ctor_get(v___x_3934_, 0);
lean_inc(v_a_3935_);
lean_dec_ref_known(v___x_3934_, 1);
v___x_3936_ = l___private_Lean_Meta_Sym_LiftLet_0__Lean_Meta_Sym_LiftLet_mkLets(v_a_3935_, v___x_3933_, v___y_3925_, v___y_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_);
if (lean_ptr_tag(v___x_3936_) == 0)
{
lean_object* v_a_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3945_; 
v_a_3937_ = lean_ctor_get(v___x_3936_, 0);
v_isSharedCheck_3945_ = !lean_is_exclusive(v___x_3936_);
if (v_isSharedCheck_3945_ == 0)
{
v___x_3939_ = v___x_3936_;
v_isShared_3940_ = v_isSharedCheck_3945_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_a_3937_);
lean_dec(v___x_3936_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3945_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___x_3941_; lean_object* v___x_3943_; 
v___x_3941_ = lean_st_ref_get(v___x_3933_);
lean_dec(v___x_3933_);
lean_dec(v___x_3941_);
if (v_isShared_3940_ == 0)
{
v___x_3943_ = v___x_3939_;
goto v_reusejp_3942_;
}
else
{
lean_object* v_reuseFailAlloc_3944_; 
v_reuseFailAlloc_3944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3944_, 0, v_a_3937_);
v___x_3943_ = v_reuseFailAlloc_3944_;
goto v_reusejp_3942_;
}
v_reusejp_3942_:
{
return v___x_3943_;
}
}
}
else
{
lean_dec(v___x_3933_);
return v___x_3936_;
}
}
else
{
lean_dec(v___x_3933_);
return v___x_3934_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_liftLets___boxed(lean_object* v_e_3957_, lean_object* v_a_3958_, lean_object* v_a_3959_, lean_object* v_a_3960_, lean_object* v_a_3961_, lean_object* v_a_3962_, lean_object* v_a_3963_, lean_object* v_a_3964_){
_start:
{
lean_object* v_res_3965_; 
v_res_3965_ = l_Lean_Meta_Sym_liftLets(v_e_3957_, v_a_3958_, v_a_3959_, v_a_3960_, v_a_3961_, v_a_3962_, v_a_3963_);
lean_dec(v_a_3963_);
lean_dec_ref(v_a_3962_);
lean_dec(v_a_3961_);
lean_dec_ref(v_a_3960_);
lean_dec(v_a_3959_);
lean_dec_ref(v_a_3958_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0(lean_object* v_00_u03b1_3966_, lean_object* v_msg_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_){
_start:
{
lean_object* v___x_3975_; 
v___x_3975_ = l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___redArg(v_msg_3967_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_);
return v___x_3975_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0___boxed(lean_object* v_00_u03b1_3976_, lean_object* v_msg_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_){
_start:
{
lean_object* v_res_3985_; 
v_res_3985_ = l_Lean_throwError___at___00Lean_Meta_Sym_liftLets_spec__0(v_00_u03b1_3976_, v_msg_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_);
lean_dec(v___y_3983_);
lean_dec_ref(v___y_3982_);
lean_dec(v___y_3981_);
lean_dec_ref(v___y_3980_);
lean_dec(v___y_3979_);
lean_dec_ref(v___y_3978_);
return v_res_3985_;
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
