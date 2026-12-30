// Lean compiler output
// Module: Lean.Elab.Tactic.Do.LetElim
// Imports: public import Lean.Meta.Tactic.Simp import Init.Omega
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
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_KVMap_setNat(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_KVMap_mergeBy(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_setType(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_setValue(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_instInhabitedLocalDecl_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_KVMap_getNat(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Simp_isOfNatNatLit(lean_object*);
uint8_t l_Lean_Meta_Simp_isOfScientificLit(lean_object*);
uint8_t l_Lean_Meta_Simp_isCharLit(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_ofFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_instBEqUses_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instBEqUses_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_instBEqUses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_instBEqUses_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_instBEqUses___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_instBEqUses___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Do_instBEqUses = (const lean_object*)&l_Lean_Elab_Tactic_Do_instBEqUses___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_instOrdUses_ord(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instOrdUses_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_instOrdUses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_instOrdUses_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_instOrdUses___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_instOrdUses___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Do_instOrdUses = (const lean_object*)&l_Lean_Elab_Tactic_Do_instOrdUses___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_instInhabitedUses_default;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_instInhabitedUses;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_Uses_add(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_add___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_toNat(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_toNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_Uses_fromNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_fromNat___boxed(lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_instAddUses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_Uses_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_instAddUses___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_instAddUses___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Do_instAddUses = (const lean_object*)&l_Lean_Elab_Tactic_Do_instAddUses___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_FVarUses_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_FVarUses_add___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_instAddFVarUses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_FVarUses_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_instAddFVarUses___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_instAddFVarUses___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Do_instAddFVarUses = (const lean_object*)&l_Lean_Elab_Tactic_Do_instAddFVarUses___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_none_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_none_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_none_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_some_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_some_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_some_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4_value;
static const lean_array_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__9_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticGet_elem_tactic"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(141, 31, 109, 153, 11, 229, 201, 51)}};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__11_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "get_elem_tactic"};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__13;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__14;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__15;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__16;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__17;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__18;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__19;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__20;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__21;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_BVarUses_single___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_Do_BVarUses_pop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_pop___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_pop___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_pop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_pop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Tactic_Do_BVarUses_add_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Tactic_Do_BVarUses_add_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_Do_BVarUses_add___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Do_BVarUses_add___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_BVarUses_add___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_add___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_add(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_add___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instAddBVarUses(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_over1Of2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_over1Of2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_addMData___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_addMData___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_addMData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_addMData___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_addMData___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_addMData___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_addMData(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_Do_LetElim_0__Lean_Elab_Tactic_Do_okToDup(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_LetElim_0__Lean_Elab_Tactic_Do_okToDup___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___lam__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUses___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUses___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_countUsesDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_countUsesDecl___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Do_countUsesDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "uses"};
static const lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 67, 224, 192, 49, 118, 23, 147)}};
static const lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_countUsesDecl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___closed__3;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4;
static const lean_string_object l_Lean_Elab_Tactic_Do_countUses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "BVar index out of bounds: "};
static const lean_object* l_Lean_Elab_Tactic_Do_countUses___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_countUses___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_countUses___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_countUses___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Do_countUses___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " >= "};
static const lean_object* l_Lean_Elab_Tactic_Do_countUses___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Do_countUses___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_countUses___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_countUses___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Do_countUses___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_Elab_Tactic_Do_countUses___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Do_countUses___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Do_countUses___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Do_countUses___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_countUses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_countUsesDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUses___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2_spec__5(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_countUsesLCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUsesLCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_doNotDup(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_doNotDup___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLetsCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__0;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__1;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Do_elimLetsCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Do_elimLetsCore___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_elimLetsCore___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLetsCore(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_elimLets_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_elimLets_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_Do_elimLets___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___closed__0_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___closed__0_value)}};
static const lean_object* l_Lean_Elab_Tactic_Do_elimLets___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Do_elimLets___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLets___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLets(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_Elab_Tactic_Do_Uses_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Elab_Tactic_Do_Uses_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_Elab_Tactic_Do_Uses_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim___redArg(lean_object* v_zero_22_){
_start:
{
lean_inc(v_zero_22_);
return v_zero_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim___redArg___boxed(lean_object* v_zero_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Elab_Tactic_Do_Uses_zero_elim___redArg(v_zero_23_);
lean_dec(v_zero_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_zero_28_){
_start:
{
lean_inc(v_zero_28_);
return v_zero_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_zero_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_zero_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_Elab_Tactic_Do_Uses_zero_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_zero_32_);
lean_dec(v_zero_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim___redArg(lean_object* v_one_35_){
_start:
{
lean_inc(v_one_35_);
return v_one_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim___redArg___boxed(lean_object* v_one_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Elab_Tactic_Do_Uses_one_elim___redArg(v_one_36_);
lean_dec(v_one_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_one_41_){
_start:
{
lean_inc(v_one_41_);
return v_one_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_one_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_one_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_Elab_Tactic_Do_Uses_one_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_one_45_);
lean_dec(v_one_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim___redArg(lean_object* v_many_48_){
_start:
{
lean_inc(v_many_48_);
return v_many_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim___redArg___boxed(lean_object* v_many_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_Elab_Tactic_Do_Uses_many_elim___redArg(v_many_49_);
lean_dec(v_many_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_many_54_){
_start:
{
lean_inc(v_many_54_);
return v_many_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_many_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_many_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_Elab_Tactic_Do_Uses_many_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_many_58_);
lean_dec(v_many_58_);
return v_res_60_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_instBEqUses_beq(uint8_t v_x_61_, uint8_t v_y_62_){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_63_ = lean_box(v_x_61_);
v___x_64_ = lean_obj_tag_nat(v___x_63_);
lean_dec(v___x_63_);
v___x_65_ = lean_box(v_y_62_);
v___x_66_ = lean_obj_tag_nat(v___x_65_);
lean_dec(v___x_65_);
v___x_67_ = lean_nat_dec_eq(v___x_64_, v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instBEqUses_beq___boxed(lean_object* v_x_68_, lean_object* v_y_69_){
_start:
{
uint8_t v_x_24__boxed_70_; uint8_t v_y_25__boxed_71_; uint8_t v_res_72_; lean_object* v_r_73_; 
v_x_24__boxed_70_ = lean_unbox(v_x_68_);
v_y_25__boxed_71_ = lean_unbox(v_y_69_);
v_res_72_ = l_Lean_Elab_Tactic_Do_instBEqUses_beq(v_x_24__boxed_70_, v_y_25__boxed_71_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_instOrdUses_ord(uint8_t v_x_76_, uint8_t v_y_77_){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_78_ = lean_box(v_x_76_);
v___x_79_ = lean_obj_tag_nat(v___x_78_);
lean_dec(v___x_78_);
v___x_80_ = lean_box(v_y_77_);
v___x_81_ = lean_obj_tag_nat(v___x_80_);
lean_dec(v___x_80_);
v___x_82_ = lean_nat_dec_lt(v___x_79_, v___x_81_);
if (v___x_82_ == 0)
{
uint8_t v___x_83_; 
v___x_83_ = lean_nat_dec_eq(v___x_79_, v___x_81_);
if (v___x_83_ == 0)
{
uint8_t v___x_84_; 
v___x_84_ = 2;
return v___x_84_;
}
else
{
uint8_t v___x_85_; 
v___x_85_ = 1;
return v___x_85_;
}
}
else
{
uint8_t v___x_86_; 
v___x_86_ = 0;
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instOrdUses_ord___boxed(lean_object* v_x_87_, lean_object* v_y_88_){
_start:
{
uint8_t v_x_33__boxed_89_; uint8_t v_y_34__boxed_90_; uint8_t v_res_91_; lean_object* v_r_92_; 
v_x_33__boxed_89_ = lean_unbox(v_x_87_);
v_y_34__boxed_90_ = lean_unbox(v_y_88_);
v_res_91_ = l_Lean_Elab_Tactic_Do_instOrdUses_ord(v_x_33__boxed_89_, v_y_34__boxed_90_);
v_r_92_ = lean_box(v_res_91_);
return v_r_92_;
}
}
static uint8_t _init_l_Lean_Elab_Tactic_Do_instInhabitedUses_default(void){
_start:
{
uint8_t v___x_95_; 
v___x_95_ = 0;
return v___x_95_;
}
}
static uint8_t _init_l_Lean_Elab_Tactic_Do_instInhabitedUses(void){
_start:
{
uint8_t v___x_96_; 
v___x_96_ = 0;
return v___x_96_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_Uses_add(uint8_t v_x_97_, uint8_t v_x_98_){
_start:
{
if (v_x_97_ == 0)
{
return v_x_98_;
}
else
{
if (v_x_98_ == 0)
{
return v_x_97_;
}
else
{
uint8_t v___x_99_; 
v___x_99_ = 2;
return v___x_99_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_add___boxed(lean_object* v_x_100_, lean_object* v_x_101_){
_start:
{
uint8_t v_x_18__boxed_102_; uint8_t v_x_19__boxed_103_; uint8_t v_res_104_; lean_object* v_r_105_; 
v_x_18__boxed_102_ = lean_unbox(v_x_100_);
v_x_19__boxed_103_ = lean_unbox(v_x_101_);
v_res_104_ = l_Lean_Elab_Tactic_Do_Uses_add(v_x_18__boxed_102_, v_x_19__boxed_103_);
v_r_105_ = lean_box(v_res_104_);
return v_r_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_toNat(uint8_t v_x_106_){
_start:
{
switch(v_x_106_)
{
case 0:
{
lean_object* v___x_107_; 
v___x_107_ = lean_unsigned_to_nat(0u);
return v___x_107_;
}
case 1:
{
lean_object* v___x_108_; 
v___x_108_ = lean_unsigned_to_nat(1u);
return v___x_108_;
}
case 2:
{
lean_object* v___x_109_; 
v___x_109_ = lean_unsigned_to_nat(2u);
return v___x_109_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_toNat___boxed(lean_object* v_x_110_){
_start:
{
uint8_t v_x_34__boxed_111_; lean_object* v_res_112_; 
v_x_34__boxed_111_ = lean_unbox(v_x_110_);
v_res_112_ = l_Lean_Elab_Tactic_Do_Uses_toNat(v_x_34__boxed_111_);
return v_res_112_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_Uses_fromNat(lean_object* v_x_113_){
_start:
{
lean_object* v___x_114_; uint8_t v___x_115_; 
v___x_114_ = lean_unsigned_to_nat(0u);
v___x_115_ = lean_nat_dec_eq(v_x_113_, v___x_114_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = lean_unsigned_to_nat(1u);
v___x_117_ = lean_nat_dec_eq(v_x_113_, v___x_116_);
if (v___x_117_ == 0)
{
uint8_t v___x_118_; 
v___x_118_ = 2;
return v___x_118_;
}
else
{
uint8_t v___x_119_; 
v___x_119_ = 1;
return v___x_119_;
}
}
else
{
uint8_t v___x_120_; 
v___x_120_ = 0;
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_Uses_fromNat___boxed(lean_object* v_x_121_){
_start:
{
uint8_t v_res_122_; lean_object* v_r_123_; 
v_res_122_ = l_Lean_Elab_Tactic_Do_Uses_fromNat(v_x_121_);
lean_dec(v_x_121_);
v_r_123_ = lean_box(v_res_122_);
return v_r_123_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_x_126_, lean_object* v_x_127_){
_start:
{
if (!lean_is_scalar(v_x_127_))
{
lean_object* v_key_128_; lean_object* v_value_129_; lean_object* v_tail_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_153_; 
v_key_128_ = lean_ctor_get(v_x_127_, 0);
v_value_129_ = lean_ctor_get(v_x_127_, 1);
v_tail_130_ = lean_ctor_get(v_x_127_, 2);
v_isSharedCheck_153_ = !lean_is_exclusive(v_x_127_);
if (v_isSharedCheck_153_ == 0)
{
v___x_132_ = v_x_127_;
v_isShared_133_ = v_isSharedCheck_153_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_tail_130_);
lean_inc(v_value_129_);
lean_inc(v_key_128_);
lean_dec(v_x_127_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_153_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; uint64_t v_fold_138_; uint64_t v___x_139_; uint64_t v___x_140_; uint64_t v___x_141_; size_t v___x_142_; size_t v___x_143_; size_t v___x_144_; size_t v___x_145_; size_t v___x_146_; lean_object* v___x_147_; lean_object* v___x_149_; 
v___x_134_ = lean_array_get_size(v_x_126_);
v___x_135_ = l_Lean_instHashableFVarId_hash(v_key_128_);
v___x_136_ = 32ULL;
v___x_137_ = lean_uint64_shift_right(v___x_135_, v___x_136_);
v_fold_138_ = lean_uint64_xor(v___x_135_, v___x_137_);
v___x_139_ = 16ULL;
v___x_140_ = lean_uint64_shift_right(v_fold_138_, v___x_139_);
v___x_141_ = lean_uint64_xor(v_fold_138_, v___x_140_);
v___x_142_ = lean_uint64_to_usize(v___x_141_);
v___x_143_ = lean_usize_of_nat(v___x_134_);
v___x_144_ = ((size_t)1ULL);
v___x_145_ = lean_usize_sub(v___x_143_, v___x_144_);
v___x_146_ = lean_usize_land(v___x_142_, v___x_145_);
v___x_147_ = lean_array_uget_borrowed(v_x_126_, v___x_146_);
lean_inc(v___x_147_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 2, v___x_147_);
v___x_149_ = v___x_132_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_key_128_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_value_129_);
lean_ctor_set(v_reuseFailAlloc_152_, 2, v___x_147_);
v___x_149_ = v_reuseFailAlloc_152_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
lean_object* v___x_150_; 
v___x_150_ = lean_array_uset(v_x_126_, v___x_146_, v___x_149_);
v_x_126_ = v___x_150_;
v_x_127_ = v_tail_130_;
goto _start;
}
}
}
else
{
return v_x_126_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2___redArg(lean_object* v_i_154_, lean_object* v_source_155_, lean_object* v_target_156_){
_start:
{
lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_157_ = lean_array_get_size(v_source_155_);
v___x_158_ = lean_nat_dec_lt(v_i_154_, v___x_157_);
if (v___x_158_ == 0)
{
lean_dec_ref(v_source_155_);
lean_dec(v_i_154_);
return v_target_156_;
}
else
{
lean_object* v_xs_159_; lean_object* v_es_160_; lean_object* v___x_161_; lean_object* v_source_162_; lean_object* v_target_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_xs_159_ = lean_ensure_exclusive_array(v_source_155_);
v_es_160_ = lean_array_fget_borrowed(v_xs_159_, v_i_154_);
v___x_161_ = lean_box(0);
v_source_162_ = lean_array_fset_exclusive_no_dec(v_xs_159_, v_i_154_, v___x_161_);
v_target_163_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2_spec__5___redArg(v_target_156_, v_es_160_);
v___x_164_ = lean_unsigned_to_nat(1u);
v___x_165_ = lean_nat_add(v_i_154_, v___x_164_);
lean_dec(v_i_154_);
v_i_154_ = v___x_165_;
v_source_155_ = v_source_162_;
v_target_156_ = v_target_163_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1___redArg(lean_object* v_data_167_){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v_nbuckets_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_168_ = lean_array_get_size(v_data_167_);
v___x_169_ = lean_unsigned_to_nat(2u);
v_nbuckets_170_ = lean_nat_mul(v___x_168_, v___x_169_);
v___x_171_ = lean_unsigned_to_nat(0u);
v___x_172_ = lean_box(0);
v___x_173_ = lean_mk_array(v_nbuckets_170_, v___x_172_);
v___x_174_ = lean_array_propagate_mark(v_data_167_, v___x_173_);
v___x_175_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2___redArg(v___x_171_, v_data_167_, v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(lean_object* v_a_176_, lean_object* v_x_177_){
_start:
{
if (!lean_is_scalar(v_x_177_))
{
lean_object* v_key_179_; lean_object* v_tail_180_; uint8_t v___x_181_; 
v_key_179_ = lean_ctor_get(v_x_177_, 0);
v_tail_180_ = lean_ctor_get(v_x_177_, 2);
v___x_181_ = l_Lean_instBEqFVarId_beq(v_key_179_, v_a_176_);
if (v___x_181_ == 0)
{
v_x_177_ = v_tail_180_;
goto _start;
}
else
{
return v___x_181_;
}
}
else
{
uint8_t v___x_178_; 
v___x_178_ = 0;
return v___x_178_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg___boxed(lean_object* v_a_183_, lean_object* v_x_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(v_a_183_, v_x_184_);
lean_dec(v_x_184_);
lean_dec(v_a_183_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___lam__0(uint8_t v_x3_187_, lean_object* v_x_188_){
_start:
{
if (!lean_is_scalar(v_x_188_))
{
lean_object* v_val_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_201_; 
v_val_191_ = lean_ctor_get(v_x_188_, 0);
v_isSharedCheck_201_ = !lean_is_exclusive(v_x_188_);
if (v_isSharedCheck_201_ == 0)
{
v___x_193_ = v_x_188_;
v_isShared_194_ = v_isSharedCheck_201_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_val_191_);
lean_dec(v_x_188_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_201_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
uint8_t v___x_195_; uint8_t v___x_196_; lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_195_ = lean_unbox(v_val_191_);
lean_dec(v_val_191_);
v___x_196_ = l_Lean_Elab_Tactic_Do_Uses_add(v_x3_187_, v___x_195_);
v___x_197_ = lean_box(v___x_196_);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 0, v___x_197_);
v___x_199_ = v___x_193_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___x_197_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
}
else
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_box(v_x3_187_);
v___x_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
return v___x_190_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___lam__0___boxed(lean_object* v_x3_202_, lean_object* v_x_203_){
_start:
{
uint8_t v_x3_668__boxed_204_; lean_object* v_res_205_; 
v_x3_668__boxed_204_ = lean_unbox(v_x3_202_);
v_res_205_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___lam__0(v_x3_668__boxed_204_, v_x_203_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2(uint8_t v_x3_206_, lean_object* v_a_207_, lean_object* v_x_208_){
_start:
{
if (!lean_is_scalar(v_x_208_))
{
lean_object* v_key_213_; lean_object* v_value_214_; lean_object* v_tail_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_230_; 
v_key_213_ = lean_ctor_get(v_x_208_, 0);
v_value_214_ = lean_ctor_get(v_x_208_, 1);
v_tail_215_ = lean_ctor_get(v_x_208_, 2);
v_isSharedCheck_230_ = !lean_is_exclusive(v_x_208_);
if (v_isSharedCheck_230_ == 0)
{
v___x_217_ = v_x_208_;
v_isShared_218_ = v_isSharedCheck_230_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_tail_215_);
lean_inc(v_value_214_);
lean_inc(v_key_213_);
lean_dec(v_x_208_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_230_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
uint8_t v___x_219_; 
v___x_219_ = l_Lean_instBEqFVarId_beq(v_key_213_, v_a_207_);
if (v___x_219_ == 0)
{
lean_object* v_tail_220_; lean_object* v___x_222_; 
v_tail_220_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2(v_x3_206_, v_a_207_, v_tail_215_);
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 2, v_tail_220_);
v___x_222_ = v___x_217_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v_key_213_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_value_214_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v_tail_220_);
v___x_222_ = v_reuseFailAlloc_223_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
return v___x_222_;
}
}
else
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v_val_226_; lean_object* v___x_228_; 
lean_dec(v_key_213_);
v___x_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_224_, 0, v_value_214_);
v___x_225_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___lam__0(v_x3_206_, v___x_224_);
v_val_226_ = lean_ctor_get(v___x_225_, 0);
lean_inc(v_val_226_);
lean_dec(v___x_225_);
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 1, v_val_226_);
lean_ctor_set(v___x_217_, 0, v_a_207_);
v___x_228_ = v___x_217_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_a_207_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_val_226_);
lean_ctor_set(v_reuseFailAlloc_229_, 2, v_tail_215_);
v___x_228_ = v_reuseFailAlloc_229_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
return v___x_228_;
}
}
}
}
else
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v_val_211_; lean_object* v___x_212_; 
v___x_209_ = lean_box(0);
v___x_210_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___lam__0(v_x3_206_, v___x_209_);
v_val_211_ = lean_ctor_get(v___x_210_, 0);
lean_inc(v_val_211_);
lean_dec(v___x_210_);
v___x_212_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_212_, 0, v_a_207_);
lean_ctor_set(v___x_212_, 1, v_val_211_);
lean_ctor_set(v___x_212_, 2, v_x_208_);
return v___x_212_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2___boxed(lean_object* v_x3_231_, lean_object* v_a_232_, lean_object* v_x_233_){
_start:
{
uint8_t v_x3_700__boxed_234_; lean_object* v_res_235_; 
v_x3_700__boxed_234_ = lean_unbox(v_x3_231_);
v_res_235_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2(v_x3_700__boxed_234_, v_a_232_, v_x_233_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0(uint8_t v_x3_236_, lean_object* v_m_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_size_239_; lean_object* v_buckets_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_289_; 
v_size_239_ = lean_ctor_get(v_m_237_, 0);
v_buckets_240_ = lean_ctor_get(v_m_237_, 1);
v_isSharedCheck_289_ = !lean_is_exclusive(v_m_237_);
if (v_isSharedCheck_289_ == 0)
{
v___x_242_ = v_m_237_;
v_isShared_243_ = v_isSharedCheck_289_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_buckets_240_);
lean_inc(v_size_239_);
lean_dec(v_m_237_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_289_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_244_; uint64_t v___x_245_; uint64_t v___x_246_; uint64_t v___x_247_; uint64_t v_fold_248_; uint64_t v___x_249_; uint64_t v___x_250_; uint64_t v___x_251_; size_t v___x_252_; size_t v___x_253_; size_t v___x_254_; size_t v___x_255_; size_t v___x_256_; lean_object* v_bkt_257_; uint8_t v___x_258_; 
v___x_244_ = lean_array_get_size(v_buckets_240_);
v___x_245_ = l_Lean_instHashableFVarId_hash(v_a_238_);
v___x_246_ = 32ULL;
v___x_247_ = lean_uint64_shift_right(v___x_245_, v___x_246_);
v_fold_248_ = lean_uint64_xor(v___x_245_, v___x_247_);
v___x_249_ = 16ULL;
v___x_250_ = lean_uint64_shift_right(v_fold_248_, v___x_249_);
v___x_251_ = lean_uint64_xor(v_fold_248_, v___x_250_);
v___x_252_ = lean_uint64_to_usize(v___x_251_);
v___x_253_ = lean_usize_of_nat(v___x_244_);
v___x_254_ = ((size_t)1ULL);
v___x_255_ = lean_usize_sub(v___x_253_, v___x_254_);
v___x_256_ = lean_usize_land(v___x_252_, v___x_255_);
v_bkt_257_ = lean_array_uget_borrowed(v_buckets_240_, v___x_256_);
v___x_258_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(v_a_238_, v_bkt_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v_size_x27_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v_buckets_x27_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_259_ = lean_unsigned_to_nat(1u);
v_size_x27_260_ = lean_nat_add(v_size_239_, v___x_259_);
lean_dec(v_size_239_);
v___x_261_ = lean_box(v_x3_236_);
lean_inc(v_bkt_257_);
v___x_262_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_262_, 0, v_a_238_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
lean_ctor_set(v___x_262_, 2, v_bkt_257_);
v_buckets_x27_263_ = lean_array_uset(v_buckets_240_, v___x_256_, v___x_262_);
v___x_264_ = lean_unsigned_to_nat(4u);
v___x_265_ = lean_nat_mul(v_size_x27_260_, v___x_264_);
v___x_266_ = lean_unsigned_to_nat(3u);
v___x_267_ = lean_nat_div(v___x_265_, v___x_266_);
lean_dec(v___x_265_);
v___x_268_ = lean_array_get_size(v_buckets_x27_263_);
v___x_269_ = lean_nat_dec_le(v___x_267_, v___x_268_);
lean_dec(v___x_267_);
if (v___x_269_ == 0)
{
lean_object* v_val_270_; lean_object* v___x_272_; 
v_val_270_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1___redArg(v_buckets_x27_263_);
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 1, v_val_270_);
lean_ctor_set(v___x_242_, 0, v_size_x27_260_);
v___x_272_ = v___x_242_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_size_x27_260_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_val_270_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
else
{
lean_object* v___x_275_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 1, v_buckets_x27_263_);
lean_ctor_set(v___x_242_, 0, v_size_x27_260_);
v___x_275_ = v___x_242_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_size_x27_260_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_buckets_x27_263_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
else
{
lean_object* v___x_277_; lean_object* v_buckets_x27_278_; lean_object* v_bkt_x27_279_; lean_object* v___y_281_; uint8_t v___x_286_; 
lean_inc(v_bkt_257_);
v___x_277_ = lean_box(0);
v_buckets_x27_278_ = lean_array_uset(v_buckets_240_, v___x_256_, v___x_277_);
lean_inc(v_a_238_);
v_bkt_x27_279_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__2(v_x3_236_, v_a_238_, v_bkt_257_);
v___x_286_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(v_a_238_, v_bkt_x27_279_);
lean_dec(v_a_238_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_unsigned_to_nat(1u);
v___x_288_ = lean_nat_sub(v_size_239_, v___x_287_);
lean_dec(v_size_239_);
v___y_281_ = v___x_288_;
goto v___jp_280_;
}
else
{
v___y_281_ = v_size_239_;
goto v___jp_280_;
}
v___jp_280_:
{
lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_282_ = lean_array_uset(v_buckets_x27_278_, v___x_256_, v_bkt_x27_279_);
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 1, v___x_282_);
lean_ctor_set(v___x_242_, 0, v___y_281_);
v___x_284_ = v___x_242_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___y_281_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0___boxed(lean_object* v_x3_290_, lean_object* v_m_291_, lean_object* v_a_292_){
_start:
{
uint8_t v_x3_748__boxed_293_; lean_object* v_res_294_; 
v_x3_748__boxed_293_ = lean_unbox(v_x3_290_);
v_res_294_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0(v_x3_748__boxed_293_, v_m_291_, v_a_292_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__1(lean_object* v_x_295_, lean_object* v_x_296_){
_start:
{
if (!lean_is_scalar(v_x_296_))
{
lean_object* v_key_297_; lean_object* v_value_298_; lean_object* v_tail_299_; uint8_t v___x_300_; lean_object* v___x_301_; 
v_key_297_ = lean_ctor_get(v_x_296_, 0);
lean_inc(v_key_297_);
v_value_298_ = lean_ctor_get(v_x_296_, 1);
lean_inc(v_value_298_);
v_tail_299_ = lean_ctor_get(v_x_296_, 2);
lean_inc(v_tail_299_);
lean_dec_ref_known(v_x_296_, 3);
v___x_300_ = lean_unbox(v_value_298_);
lean_dec(v_value_298_);
v___x_301_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0(v___x_300_, v_x_295_, v_key_297_);
v_x_295_ = v___x_301_;
v_x_296_ = v_tail_299_;
goto _start;
}
else
{
return v_x_295_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__2(lean_object* v_as_303_, size_t v_i_304_, size_t v_stop_305_, lean_object* v_b_306_){
_start:
{
uint8_t v___x_307_; 
v___x_307_ = lean_usize_dec_eq(v_i_304_, v_stop_305_);
if (v___x_307_ == 0)
{
lean_object* v___x_308_; lean_object* v___x_309_; size_t v___x_310_; size_t v___x_311_; 
v___x_308_ = lean_array_uget_borrowed(v_as_303_, v_i_304_);
lean_inc(v___x_308_);
v___x_309_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__1(v_b_306_, v___x_308_);
v___x_310_ = ((size_t)1ULL);
v___x_311_ = lean_usize_add(v_i_304_, v___x_310_);
v_i_304_ = v___x_311_;
v_b_306_ = v___x_309_;
goto _start;
}
else
{
return v_b_306_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__2___boxed(lean_object* v_as_313_, lean_object* v_i_314_, lean_object* v_stop_315_, lean_object* v_b_316_){
_start:
{
size_t v_i_boxed_317_; size_t v_stop_boxed_318_; lean_object* v_res_319_; 
v_i_boxed_317_ = lean_unbox_usize(v_i_314_);
lean_dec(v_i_314_);
v_stop_boxed_318_ = lean_unbox_usize(v_stop_315_);
lean_dec(v_stop_315_);
v_res_319_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__2(v_as_313_, v_i_boxed_317_, v_stop_boxed_318_, v_b_316_);
lean_dec_ref(v_as_313_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_FVarUses_add(lean_object* v_a_320_, lean_object* v_b_321_){
_start:
{
lean_object* v_buckets_322_; lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v_buckets_322_ = lean_ctor_get(v_a_320_, 1);
v___x_323_ = lean_unsigned_to_nat(0u);
v___x_324_ = lean_array_get_size(v_buckets_322_);
v___x_325_ = lean_nat_dec_lt(v___x_323_, v___x_324_);
if (v___x_325_ == 0)
{
return v_b_321_;
}
else
{
size_t v___x_326_; size_t v___x_327_; lean_object* v___x_328_; 
v___x_326_ = ((size_t)0ULL);
v___x_327_ = lean_usize_of_nat(v___x_324_);
v___x_328_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__2(v_buckets_322_, v___x_326_, v___x_327_, v_b_321_);
return v___x_328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_FVarUses_add___boxed(lean_object* v_a_329_, lean_object* v_b_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l_Lean_Elab_Tactic_Do_FVarUses_add(v_a_329_, v_b_330_);
lean_dec_ref(v_a_329_);
return v_res_331_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0(lean_object* v_00_u03b2_332_, lean_object* v_a_333_, lean_object* v_x_334_){
_start:
{
uint8_t v___x_335_; 
v___x_335_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(v_a_333_, v_x_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___boxed(lean_object* v_00_u03b2_336_, lean_object* v_a_337_, lean_object* v_x_338_){
_start:
{
uint8_t v_res_339_; lean_object* v_r_340_; 
v_res_339_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0(v_00_u03b2_336_, v_a_337_, v_x_338_);
lean_dec(v_x_338_);
lean_dec(v_a_337_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1(lean_object* v_00_u03b2_341_, lean_object* v_data_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1___redArg(v_data_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_344_, lean_object* v_i_345_, lean_object* v_source_346_, lean_object* v_target_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2___redArg(v_i_345_, v_source_346_, v_target_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_349_, lean_object* v_x_350_, lean_object* v_x_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1_spec__2_spec__5___redArg(v_x_350_, v_x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl___redArg(lean_object* v_x_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = lean_obj_tag_nat(v_x_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl___redArg___boxed(lean_object* v_x_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl___redArg(v_x_357_);
lean_dec(v_x_357_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl(lean_object* v_n_359_, lean_object* v_x_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = lean_obj_tag_nat(v_x_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl___boxed(lean_object* v_n_362_, lean_object* v_x_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorIdx___impl(v_n_362_, v_x_363_);
lean_dec(v_x_363_);
lean_dec(v_n_362_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___redArg(lean_object* v_t_365_, lean_object* v_k_366_){
_start:
{
if (!lean_is_scalar(v_t_365_))
{
lean_object* v_uses_367_; lean_object* v___x_368_; 
v_uses_367_ = lean_ctor_get(v_t_365_, 0);
lean_inc_ref(v_uses_367_);
lean_dec_ref_known(v_t_365_, 1);
v___x_368_ = lean_apply_1(v_k_366_, v_uses_367_);
return v___x_368_;
}
else
{
return v_k_366_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorElim(lean_object* v_n_369_, lean_object* v_motive_370_, lean_object* v_ctorIdx_371_, lean_object* v_t_372_, lean_object* v_h_373_, lean_object* v_k_374_){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___redArg(v_t_372_, v_k_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___boxed(lean_object* v_n_376_, lean_object* v_motive_377_, lean_object* v_ctorIdx_378_, lean_object* v_t_379_, lean_object* v_h_380_, lean_object* v_k_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorElim(v_n_376_, v_motive_377_, v_ctorIdx_378_, v_t_379_, v_h_380_, v_k_381_);
lean_dec(v_ctorIdx_378_);
lean_dec(v_n_376_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_none_elim___redArg(lean_object* v_t_383_, lean_object* v_none_384_){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___redArg(v_t_383_, v_none_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_none_elim(lean_object* v_n_386_, lean_object* v_motive_387_, lean_object* v_t_388_, lean_object* v_h_389_, lean_object* v_none_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___redArg(v_t_388_, v_none_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_none_elim___boxed(lean_object* v_n_392_, lean_object* v_motive_393_, lean_object* v_t_394_, lean_object* v_h_395_, lean_object* v_none_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Lean_Elab_Tactic_Do_BVarUses_none_elim(v_n_392_, v_motive_393_, v_t_394_, v_h_395_, v_none_396_);
lean_dec(v_n_392_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_some_elim___redArg(lean_object* v_t_398_, lean_object* v_some_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___redArg(v_t_398_, v_some_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_some_elim(lean_object* v_n_401_, lean_object* v_motive_402_, lean_object* v_t_403_, lean_object* v_h_404_, lean_object* v_some_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = l_Lean_Elab_Tactic_Do_BVarUses_ctorElim___redArg(v_t_403_, v_some_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_some_elim___boxed(lean_object* v_n_407_, lean_object* v_motive_408_, lean_object* v_t_409_, lean_object* v_h_410_, lean_object* v_some_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l_Lean_Elab_Tactic_Do_BVarUses_some_elim(v_n_407_, v_motive_408_, v_t_409_, v_h_410_, v_some_411_);
lean_dec(v_n_407_);
return v_res_412_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__13(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__12));
v___x_438_ = l_Lean_mkAtom(v___x_437_);
return v___x_438_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__14(void){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_439_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__13, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__13_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__13);
v___x_440_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__5));
v___x_441_ = lean_array_push(v___x_440_, v___x_439_);
return v___x_441_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__15(void){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_442_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__14, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__14_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__14);
v___x_443_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__11));
v___x_444_ = lean_box(2);
v___x_445_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v___x_443_);
lean_ctor_set(v___x_445_, 2, v___x_442_);
return v___x_445_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__16(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_446_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__15, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__15_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__15);
v___x_447_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__5));
v___x_448_ = lean_array_push(v___x_447_, v___x_446_);
return v___x_448_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__17(void){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_449_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__16, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__16_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__16);
v___x_450_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__9));
v___x_451_ = lean_box(2);
v___x_452_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_452_, 0, v___x_451_);
lean_ctor_set(v___x_452_, 1, v___x_450_);
lean_ctor_set(v___x_452_, 2, v___x_449_);
return v___x_452_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__18(void){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_453_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__17, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__17_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__17);
v___x_454_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__5));
v___x_455_ = lean_array_push(v___x_454_, v___x_453_);
return v___x_455_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__19(void){
_start:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_456_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__18, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__18_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__18);
v___x_457_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__7));
v___x_458_ = lean_box(2);
v___x_459_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_459_, 0, v___x_458_);
lean_ctor_set(v___x_459_, 1, v___x_457_);
lean_ctor_set(v___x_459_, 2, v___x_456_);
return v___x_459_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__20(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_460_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__19, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__19_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__19);
v___x_461_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__5));
v___x_462_ = lean_array_push(v___x_461_, v___x_460_);
return v___x_462_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__21(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_463_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__20, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__20_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__20);
v___x_464_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__4));
v___x_465_ = lean_box(2);
v___x_466_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
lean_ctor_set(v___x_466_, 1, v___x_464_);
lean_ctor_set(v___x_466_, 2, v___x_463_);
return v___x_466_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1(void){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__21, &l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__21_once, _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1___closed__21);
return v___x_467_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_BVarUses_single___redArg___lam__0(lean_object* v_numBVars_468_, lean_object* v_n_469_, lean_object* v_i_470_){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_471_ = lean_unsigned_to_nat(1u);
v___x_472_ = lean_nat_sub(v_numBVars_468_, v___x_471_);
v___x_473_ = lean_nat_sub(v___x_472_, v_n_469_);
lean_dec(v___x_472_);
v___x_474_ = lean_nat_dec_eq(v_i_470_, v___x_473_);
lean_dec(v___x_473_);
if (v___x_474_ == 0)
{
uint8_t v___x_475_; 
v___x_475_ = 0;
return v___x_475_;
}
else
{
uint8_t v___x_476_; 
v___x_476_ = 1;
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___redArg___lam__0___boxed(lean_object* v_numBVars_477_, lean_object* v_n_478_, lean_object* v_i_479_){
_start:
{
uint8_t v_res_480_; lean_object* v_r_481_; 
v_res_480_ = l_Lean_Elab_Tactic_Do_BVarUses_single___redArg___lam__0(v_numBVars_477_, v_n_478_, v_i_479_);
lean_dec(v_i_479_);
lean_dec(v_n_478_);
lean_dec(v_numBVars_477_);
v_r_481_ = lean_box(v_res_480_);
return v_r_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single___redArg(lean_object* v_numBVars_482_, lean_object* v_n_483_){
_start:
{
lean_object* v___f_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
lean_inc(v_numBVars_482_);
v___f_484_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_BVarUses_single___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_484_, 0, v_numBVars_482_);
lean_closure_set(v___f_484_, 1, v_n_483_);
v___x_485_ = l_Array_ofFn___redArg(v_numBVars_482_, v___f_484_);
v___x_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_single(lean_object* v_numBVars_487_, lean_object* v_n_488_, lean_object* v_x_489_){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = l_Lean_Elab_Tactic_Do_BVarUses_single___redArg(v_numBVars_487_, v_n_488_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_pop(lean_object* v_numBVars_495_, lean_object* v_x_496_){
_start:
{
if (!lean_is_scalar(v_x_496_))
{
lean_object* v_uses_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_511_; 
v_uses_498_ = lean_ctor_get(v_x_496_, 0);
v_isSharedCheck_511_ = !lean_is_exclusive(v_x_496_);
if (v_isSharedCheck_511_ == 0)
{
v___x_500_ = v_x_496_;
v_isShared_501_ = v_isSharedCheck_511_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_uses_498_);
lean_dec(v_x_496_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_511_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_508_; 
v___x_502_ = lean_unsigned_to_nat(1u);
v___x_503_ = lean_nat_add(v_numBVars_495_, v___x_502_);
v___x_504_ = lean_nat_sub(v___x_503_, v___x_502_);
lean_dec(v___x_503_);
v___x_505_ = lean_array_fget(v_uses_498_, v___x_504_);
lean_dec(v___x_504_);
v___x_506_ = lean_array_pop(v_uses_498_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 0, v___x_506_);
v___x_508_ = v___x_500_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v___x_506_);
v___x_508_ = v_reuseFailAlloc_510_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; 
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v___x_505_);
lean_ctor_set(v___x_509_, 1, v___x_508_);
return v___x_509_;
}
}
}
else
{
lean_object* v___x_497_; 
v___x_497_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_pop___closed__0));
return v___x_497_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_pop___boxed(lean_object* v_numBVars_512_, lean_object* v_x_513_){
_start:
{
lean_object* v_res_514_; 
v_res_514_ = l_Lean_Elab_Tactic_Do_BVarUses_pop(v_numBVars_512_, v_x_513_);
lean_dec(v_numBVars_512_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Tactic_Do_BVarUses_add_spec__0(lean_object* v_as_515_, lean_object* v_bs_516_, lean_object* v_i_517_, lean_object* v_cs_518_){
_start:
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = lean_array_get_size(v_as_515_);
v___x_520_ = lean_nat_dec_lt(v_i_517_, v___x_519_);
if (v___x_520_ == 0)
{
lean_dec(v_i_517_);
return v_cs_518_;
}
else
{
lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_521_ = lean_array_get_size(v_bs_516_);
v___x_522_ = lean_nat_dec_lt(v_i_517_, v___x_521_);
if (v___x_522_ == 0)
{
lean_dec(v_i_517_);
return v_cs_518_;
}
else
{
lean_object* v_a_523_; lean_object* v_b_524_; uint8_t v___x_525_; uint8_t v___x_526_; uint8_t v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v_a_523_ = lean_array_fget_borrowed(v_as_515_, v_i_517_);
v_b_524_ = lean_array_fget_borrowed(v_bs_516_, v_i_517_);
v___x_525_ = lean_unbox(v_a_523_);
v___x_526_ = lean_unbox(v_b_524_);
v___x_527_ = l_Lean_Elab_Tactic_Do_Uses_add(v___x_525_, v___x_526_);
v___x_528_ = lean_unsigned_to_nat(1u);
v___x_529_ = lean_nat_add(v_i_517_, v___x_528_);
lean_dec(v_i_517_);
v___x_530_ = lean_box(v___x_527_);
v___x_531_ = lean_array_push(v_cs_518_, v___x_530_);
v_i_517_ = v___x_529_;
v_cs_518_ = v___x_531_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Tactic_Do_BVarUses_add_spec__0___boxed(lean_object* v_as_533_, lean_object* v_bs_534_, lean_object* v_i_535_, lean_object* v_cs_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Array_zipWithMAux___at___00Lean_Elab_Tactic_Do_BVarUses_add_spec__0(v_as_533_, v_bs_534_, v_i_535_, v_cs_536_);
lean_dec_ref(v_bs_534_);
lean_dec_ref(v_as_533_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_add___redArg(lean_object* v_a_540_, lean_object* v_b_541_){
_start:
{
if (!lean_is_scalar(v_a_540_))
{
if (!lean_is_scalar(v_b_541_))
{
lean_object* v_uses_550_; lean_object* v_uses_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_561_; 
v_uses_550_ = lean_ctor_get(v_a_540_, 0);
lean_inc_ref(v_uses_550_);
lean_dec_ref_known(v_a_540_, 1);
v_uses_551_ = lean_ctor_get(v_b_541_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v_b_541_);
if (v_isSharedCheck_561_ == 0)
{
v___x_553_ = v_b_541_;
v_isShared_554_ = v_isSharedCheck_561_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_uses_551_);
lean_dec(v_b_541_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_561_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_555_ = lean_unsigned_to_nat(0u);
v___x_556_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_BVarUses_add___redArg___closed__0));
v___x_557_ = l_Array_zipWithMAux___at___00Lean_Elab_Tactic_Do_BVarUses_add_spec__0(v_uses_550_, v_uses_551_, v___x_555_, v___x_556_);
lean_dec_ref(v_uses_551_);
lean_dec_ref(v_uses_550_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 0, v___x_557_);
v___x_559_ = v___x_553_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
else
{
lean_object* v_uses_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_549_; 
v_uses_542_ = lean_ctor_get(v_a_540_, 0);
v_isSharedCheck_549_ = !lean_is_exclusive(v_a_540_);
if (v_isSharedCheck_549_ == 0)
{
v___x_544_ = v_a_540_;
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_uses_542_);
lean_dec(v_a_540_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_549_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_547_; 
if (v_isShared_545_ == 0)
{
v___x_547_ = v___x_544_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_uses_542_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
else
{
return v_b_541_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_add(lean_object* v_numBVars_562_, lean_object* v_a_563_, lean_object* v_b_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Lean_Elab_Tactic_Do_BVarUses_add___redArg(v_a_563_, v_b_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_BVarUses_add___boxed(lean_object* v_numBVars_566_, lean_object* v_a_567_, lean_object* v_b_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lean_Elab_Tactic_Do_BVarUses_add(v_numBVars_566_, v_a_567_, v_b_568_);
lean_dec(v_numBVars_566_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_instAddBVarUses(lean_object* v_numBVars_570_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_BVarUses_add___boxed), 3, 1);
lean_closure_set(v___x_571_, 0, v_numBVars_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_over1Of2___redArg(lean_object* v_f_572_, lean_object* v_x_573_){
_start:
{
lean_object* v_fst_574_; lean_object* v_snd_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_583_; 
v_fst_574_ = lean_ctor_get(v_x_573_, 0);
v_snd_575_ = lean_ctor_get(v_x_573_, 1);
v_isSharedCheck_583_ = !lean_is_exclusive(v_x_573_);
if (v_isSharedCheck_583_ == 0)
{
v___x_577_ = v_x_573_;
v_isShared_578_ = v_isSharedCheck_583_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_snd_575_);
lean_inc(v_fst_574_);
lean_dec(v_x_573_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_583_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v___x_579_; lean_object* v___x_581_; 
v___x_579_ = lean_apply_1(v_f_572_, v_fst_574_);
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 0, v___x_579_);
v___x_581_ = v___x_577_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_579_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_snd_575_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_over1Of2(lean_object* v_00_u03b1_u2081_584_, lean_object* v_00_u03b1_u2082_585_, lean_object* v_00_u03b2_586_, lean_object* v_f_587_, lean_object* v_x_588_){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l_Lean_Elab_Tactic_Do_over1Of2___redArg(v_f_587_, v_x_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_addMData___lam__0(lean_object* v_x_590_, lean_object* v_new_591_, lean_object* v_x_592_){
_start:
{
lean_inc_ref(v_new_591_);
return v_new_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_addMData___lam__0___boxed(lean_object* v_x_593_, lean_object* v_new_594_, lean_object* v_x_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Lean_Elab_Tactic_Do_addMData___lam__0(v_x_593_, v_new_594_, v_x_595_);
lean_dec_ref(v_x_595_);
lean_dec_ref(v_new_594_);
lean_dec(v_x_593_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_addMData(lean_object* v_d_598_, lean_object* v_e_599_){
_start:
{
if (lean_ptr_tag(v_e_599_) == 10)
{
lean_object* v_data_600_; lean_object* v_expr_601_; lean_object* v___f_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v_data_600_ = lean_ctor_get(v_e_599_, 0);
lean_inc(v_data_600_);
v_expr_601_ = lean_ctor_get(v_e_599_, 1);
lean_inc_ref(v_expr_601_);
lean_dec_ref_known(v_e_599_, 2);
v___f_602_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_addMData___closed__0));
v___x_603_ = l_Lean_KVMap_mergeBy(v___f_602_, v_d_598_, v_data_600_);
lean_dec(v_data_600_);
v___x_604_ = l_Lean_Expr_mdata___override(v___x_603_, v_expr_601_);
return v___x_604_;
}
else
{
lean_object* v___x_605_; 
v___x_605_ = l_Lean_Expr_mdata___override(v_d_598_, v_e_599_);
return v___x_605_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_Do_LetElim_0__Lean_Elab_Tactic_Do_okToDup(lean_object* v_e_606_){
_start:
{
switch(lean_ptr_tag(v_e_606_))
{
case 1:
{
uint8_t v___x_607_; 
v___x_607_ = 0;
return v___x_607_;
}
case 5:
{
uint8_t v___x_608_; 
v___x_608_ = l_Lean_Meta_Simp_isOfNatNatLit(v_e_606_);
if (v___x_608_ == 0)
{
uint8_t v___x_609_; 
v___x_609_ = l_Lean_Meta_Simp_isOfScientificLit(v_e_606_);
if (v___x_609_ == 0)
{
uint8_t v___x_610_; 
v___x_610_ = l_Lean_Meta_Simp_isCharLit(v_e_606_);
return v___x_610_;
}
else
{
return v___x_609_;
}
}
else
{
return v___x_608_;
}
}
case 6:
{
uint8_t v___x_611_; 
v___x_611_ = 0;
return v___x_611_;
}
case 7:
{
uint8_t v___x_612_; 
v___x_612_ = 0;
return v___x_612_;
}
case 8:
{
uint8_t v___x_613_; 
v___x_613_ = 0;
return v___x_613_;
}
case 10:
{
lean_object* v_expr_614_; 
v_expr_614_ = lean_ctor_get(v_e_606_, 1);
v_e_606_ = v_expr_614_;
goto _start;
}
case 11:
{
lean_object* v_struct_616_; 
v_struct_616_ = lean_ctor_get(v_e_606_, 2);
v_e_606_ = v_struct_616_;
goto _start;
}
default: 
{
uint8_t v___x_618_; 
v___x_618_ = 1;
return v___x_618_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Do_LetElim_0__Lean_Elab_Tactic_Do_okToDup___boxed(lean_object* v_e_619_){
_start:
{
uint8_t v_res_620_; lean_object* v_r_621_; 
v_res_620_ = l___private_Lean_Elab_Tactic_Do_LetElim_0__Lean_Elab_Tactic_Do_okToDup(v_e_619_);
lean_dec_ref(v_e_619_);
v_r_621_ = lean_box(v_res_620_);
return v_r_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___lam__0(lean_object* v_val_622_){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_623_, 0, v_val_622_);
return v___x_623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3_spec__5(lean_object* v_msgData_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v___x_630_; lean_object* v_env_631_; uint8_t v___x_632_; lean_object* v_env_633_; lean_object* v___x_634_; lean_object* v_toCold_635_; lean_object* v_mctx_636_; lean_object* v_lctx_637_; lean_object* v_options_638_; lean_object* v___x_639_; lean_object* v___x_640_; uint8_t v_tag_641_; 
v___x_630_ = lean_st_ref_get(v___y_628_);
v_env_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc_ref(v_env_631_);
lean_dec(v___x_630_);
v___x_632_ = 0;
v_env_633_ = l_Lean_Environment_setRecordingDeps(v_env_631_, v___x_632_);
v___x_634_ = lean_st_ref_get(v___y_626_);
v_toCold_635_ = lean_ctor_get(v___y_627_, 0);
v_mctx_636_ = lean_ctor_get(v___x_634_, 0);
lean_inc_ref(v_mctx_636_);
lean_dec(v___x_634_);
v_lctx_637_ = lean_ctor_get(v___y_625_, 2);
v_options_638_ = lean_ctor_get(v_toCold_635_, 2);
lean_inc_ref(v_options_638_);
lean_inc_ref(v_lctx_637_);
v___x_639_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_639_, 0, v_env_633_);
lean_ctor_set(v___x_639_, 1, v_mctx_636_);
lean_ctor_set(v___x_639_, 2, v_lctx_637_);
lean_ctor_set(v___x_639_, 3, v_options_638_);
v___x_640_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
lean_ctor_set(v___x_640_, 1, v_msgData_624_);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_640_, v_tag_641_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3_spec__5___boxed(lean_object* v_msgData_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3_spec__5(v_msgData_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
return v_res_648_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg(lean_object* v_msg_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v_ref_655_; lean_object* v___y_656_; uint8_t v___y_657_; lean_object* v___x_658_; uint8_t v_tag_659_; 
v_ref_655_ = lean_ctor_get(v___y_652_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3_spec__5(v_msg_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
lean_inc(v_ref_655_);
v___x_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_658_, 0, v_ref_655_);
lean_ctor_set(v___x_658_, 1, v___y_656_);
v_tag_659_ = 1;
struct lean_results_1 _res = {v___x_658_, v_tag_659_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg___boxed(lean_object* v_msg_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_res_666_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg(v_msg_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_);
v_res_666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_666_, 0, _res.v0);
}
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUses___lam__0(lean_object* v_data_667_, lean_object* v_expr_668_){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_Lean_Expr_mdata___override(v_data_667_, v_expr_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUses___lam__1(lean_object* v_typeName_670_, lean_object* v_idx_671_, lean_object* v_struct_672_){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = l_Lean_Expr_proj___override(v_typeName_670_, v_idx_671_, v_struct_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4_spec__7___redArg(lean_object* v_a_674_, lean_object* v_b_675_, lean_object* v_x_676_){
_start:
{
if (!lean_is_scalar(v_x_676_))
{
lean_object* v_key_677_; lean_object* v_value_678_; lean_object* v_tail_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_691_; 
v_key_677_ = lean_ctor_get(v_x_676_, 0);
v_value_678_ = lean_ctor_get(v_x_676_, 1);
v_tail_679_ = lean_ctor_get(v_x_676_, 2);
v_isSharedCheck_691_ = !lean_is_exclusive(v_x_676_);
if (v_isSharedCheck_691_ == 0)
{
v___x_681_ = v_x_676_;
v_isShared_682_ = v_isSharedCheck_691_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_tail_679_);
lean_inc(v_value_678_);
lean_inc(v_key_677_);
lean_dec(v_x_676_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_691_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
uint8_t v___x_683_; 
v___x_683_ = l_Lean_instBEqFVarId_beq(v_key_677_, v_a_674_);
if (v___x_683_ == 0)
{
lean_object* v___x_684_; lean_object* v___x_686_; 
v___x_684_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4_spec__7___redArg(v_a_674_, v_b_675_, v_tail_679_);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 2, v___x_684_);
v___x_686_ = v___x_681_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_687_; 
v_reuseFailAlloc_687_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_687_, 0, v_key_677_);
lean_ctor_set(v_reuseFailAlloc_687_, 1, v_value_678_);
lean_ctor_set(v_reuseFailAlloc_687_, 2, v___x_684_);
v___x_686_ = v_reuseFailAlloc_687_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
return v___x_686_;
}
}
else
{
lean_object* v___x_689_; 
lean_dec(v_value_678_);
lean_dec(v_key_677_);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 1, v_b_675_);
lean_ctor_set(v___x_681_, 0, v_a_674_);
v___x_689_ = v___x_681_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_a_674_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_b_675_);
lean_ctor_set(v_reuseFailAlloc_690_, 2, v_tail_679_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
else
{
lean_dec(v_b_675_);
lean_dec(v_a_674_);
return v_x_676_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4___redArg(lean_object* v_m_692_, lean_object* v_a_693_, lean_object* v_b_694_){
_start:
{
lean_object* v_size_695_; lean_object* v_buckets_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_739_; 
v_size_695_ = lean_ctor_get(v_m_692_, 0);
v_buckets_696_ = lean_ctor_get(v_m_692_, 1);
v_isSharedCheck_739_ = !lean_is_exclusive(v_m_692_);
if (v_isSharedCheck_739_ == 0)
{
v___x_698_ = v_m_692_;
v_isShared_699_ = v_isSharedCheck_739_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_buckets_696_);
lean_inc(v_size_695_);
lean_dec(v_m_692_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_739_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; uint64_t v___x_701_; uint64_t v___x_702_; uint64_t v___x_703_; uint64_t v_fold_704_; uint64_t v___x_705_; uint64_t v___x_706_; uint64_t v___x_707_; size_t v___x_708_; size_t v___x_709_; size_t v___x_710_; size_t v___x_711_; size_t v___x_712_; lean_object* v_bkt_713_; uint8_t v___x_714_; 
v___x_700_ = lean_array_get_size(v_buckets_696_);
v___x_701_ = l_Lean_instHashableFVarId_hash(v_a_693_);
v___x_702_ = 32ULL;
v___x_703_ = lean_uint64_shift_right(v___x_701_, v___x_702_);
v_fold_704_ = lean_uint64_xor(v___x_701_, v___x_703_);
v___x_705_ = 16ULL;
v___x_706_ = lean_uint64_shift_right(v_fold_704_, v___x_705_);
v___x_707_ = lean_uint64_xor(v_fold_704_, v___x_706_);
v___x_708_ = lean_uint64_to_usize(v___x_707_);
v___x_709_ = lean_usize_of_nat(v___x_700_);
v___x_710_ = ((size_t)1ULL);
v___x_711_ = lean_usize_sub(v___x_709_, v___x_710_);
v___x_712_ = lean_usize_land(v___x_708_, v___x_711_);
v_bkt_713_ = lean_array_uget_borrowed(v_buckets_696_, v___x_712_);
v___x_714_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(v_a_693_, v_bkt_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; lean_object* v_size_x27_716_; lean_object* v___x_717_; lean_object* v_buckets_x27_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_715_ = lean_unsigned_to_nat(1u);
v_size_x27_716_ = lean_nat_add(v_size_695_, v___x_715_);
lean_dec(v_size_695_);
lean_inc(v_bkt_713_);
v___x_717_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_717_, 0, v_a_693_);
lean_ctor_set(v___x_717_, 1, v_b_694_);
lean_ctor_set(v___x_717_, 2, v_bkt_713_);
v_buckets_x27_718_ = lean_array_uset(v_buckets_696_, v___x_712_, v___x_717_);
v___x_719_ = lean_unsigned_to_nat(4u);
v___x_720_ = lean_nat_mul(v_size_x27_716_, v___x_719_);
v___x_721_ = lean_unsigned_to_nat(3u);
v___x_722_ = lean_nat_div(v___x_720_, v___x_721_);
lean_dec(v___x_720_);
v___x_723_ = lean_array_get_size(v_buckets_x27_718_);
v___x_724_ = lean_nat_dec_le(v___x_722_, v___x_723_);
lean_dec(v___x_722_);
if (v___x_724_ == 0)
{
lean_object* v_val_725_; lean_object* v___x_727_; 
v_val_725_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__1___redArg(v_buckets_x27_718_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v_val_725_);
lean_ctor_set(v___x_698_, 0, v_size_x27_716_);
v___x_727_ = v___x_698_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v_size_x27_716_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_val_725_);
v___x_727_ = v_reuseFailAlloc_728_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
return v___x_727_;
}
}
else
{
lean_object* v___x_730_; 
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v_buckets_x27_718_);
lean_ctor_set(v___x_698_, 0, v_size_x27_716_);
v___x_730_ = v___x_698_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_size_x27_716_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_buckets_x27_718_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
}
}
}
else
{
lean_object* v___x_732_; lean_object* v_buckets_x27_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_737_; 
lean_inc(v_bkt_713_);
v___x_732_ = lean_box(0);
v_buckets_x27_733_ = lean_array_uset(v_buckets_696_, v___x_712_, v___x_732_);
v___x_734_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4_spec__7___redArg(v_a_693_, v_b_694_, v_bkt_713_);
v___x_735_ = lean_array_uset(v_buckets_x27_733_, v___x_712_, v___x_734_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v___x_735_);
v___x_737_ = v___x_698_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_size_695_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v___x_735_);
v___x_737_ = v_reuseFailAlloc_738_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
return v___x_737_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___redArg(lean_object* v___y_740_){
_start:
{
lean_object* v___x_742_; lean_object* v_ngen_743_; lean_object* v_namePrefix_744_; lean_object* v_idx_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_775_; 
v___x_742_ = lean_st_ref_get(v___y_740_);
v_ngen_743_ = lean_ctor_get(v___x_742_, 2);
lean_inc_ref(v_ngen_743_);
lean_dec(v___x_742_);
v_namePrefix_744_ = lean_ctor_get(v_ngen_743_, 0);
v_idx_745_ = lean_ctor_get(v_ngen_743_, 1);
v_isSharedCheck_775_ = !lean_is_exclusive(v_ngen_743_);
if (v_isSharedCheck_775_ == 0)
{
v___x_747_ = v_ngen_743_;
v_isShared_748_ = v_isSharedCheck_775_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_idx_745_);
lean_inc(v_namePrefix_744_);
lean_dec(v_ngen_743_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_775_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v_r_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_753_; 
lean_inc(v_idx_745_);
lean_inc(v_namePrefix_744_);
v_r_749_ = l_Lean_Name_num___override(v_namePrefix_744_, v_idx_745_);
v___x_750_ = lean_unsigned_to_nat(1u);
v___x_751_ = lean_nat_add(v_idx_745_, v___x_750_);
lean_dec(v_idx_745_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 1, v___x_751_);
v___x_753_ = v___x_747_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_namePrefix_744_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v___x_751_);
v___x_753_ = v_reuseFailAlloc_774_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
lean_object* v___x_754_; lean_object* v_env_755_; lean_object* v_nextMacroScope_756_; lean_object* v_auxDeclNGen_757_; lean_object* v_traceState_758_; lean_object* v_cache_759_; lean_object* v_recordedDeps_760_; lean_object* v_messages_761_; lean_object* v_infoState_762_; lean_object* v_snapshotTasks_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_772_; 
v___x_754_ = lean_st_ref_take(v___y_740_);
v_env_755_ = lean_ctor_get(v___x_754_, 0);
v_nextMacroScope_756_ = lean_ctor_get(v___x_754_, 1);
v_auxDeclNGen_757_ = lean_ctor_get(v___x_754_, 3);
v_traceState_758_ = lean_ctor_get(v___x_754_, 4);
v_cache_759_ = lean_ctor_get(v___x_754_, 5);
v_recordedDeps_760_ = lean_ctor_get(v___x_754_, 6);
v_messages_761_ = lean_ctor_get(v___x_754_, 7);
v_infoState_762_ = lean_ctor_get(v___x_754_, 8);
v_snapshotTasks_763_ = lean_ctor_get(v___x_754_, 9);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_754_);
if (v_isSharedCheck_772_ == 0)
{
lean_object* v_unused_773_; 
v_unused_773_ = lean_ctor_get(v___x_754_, 2);
lean_dec(v_unused_773_);
v___x_765_ = v___x_754_;
v_isShared_766_ = v_isSharedCheck_772_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_snapshotTasks_763_);
lean_inc(v_infoState_762_);
lean_inc(v_messages_761_);
lean_inc(v_recordedDeps_760_);
lean_inc(v_cache_759_);
lean_inc(v_traceState_758_);
lean_inc(v_auxDeclNGen_757_);
lean_inc(v_nextMacroScope_756_);
lean_inc(v_env_755_);
lean_dec(v___x_754_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_772_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_768_; 
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 2, v___x_753_);
v___x_768_ = v___x_765_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_env_755_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_nextMacroScope_756_);
lean_ctor_set(v_reuseFailAlloc_771_, 2, v___x_753_);
lean_ctor_set(v_reuseFailAlloc_771_, 3, v_auxDeclNGen_757_);
lean_ctor_set(v_reuseFailAlloc_771_, 4, v_traceState_758_);
lean_ctor_set(v_reuseFailAlloc_771_, 5, v_cache_759_);
lean_ctor_set(v_reuseFailAlloc_771_, 6, v_recordedDeps_760_);
lean_ctor_set(v_reuseFailAlloc_771_, 7, v_messages_761_);
lean_ctor_set(v_reuseFailAlloc_771_, 8, v_infoState_762_);
lean_ctor_set(v_reuseFailAlloc_771_, 9, v_snapshotTasks_763_);
v___x_768_ = v_reuseFailAlloc_771_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
lean_object* v___x_769_; uint8_t v_tag_770_; 
v___x_769_ = lean_st_ref_put(v___y_740_, v___x_768_);
v_tag_770_ = 0;
struct lean_results_1 _res = {v_r_749_, v_tag_770_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___redArg___boxed(lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
lean_object* v_res_778_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___redArg(v___y_776_);
v_res_778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_778_, 0, _res.v0);
}
lean_dec(v___y_776_);
return v_res_778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5(lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_){
_start:
{
lean_object* v___y_784_; uint8_t v___y_785_; uint8_t v_tag_786_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___redArg(v___y_782_);
v___y_784_ = _res.v0;
v___y_785_ = _res.v1;
}
v_tag_786_ = 0;
struct lean_results_1 _res = {v___y_784_, v_tag_786_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5___boxed(lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5(v___y_787_, v___y_788_, v___y_789_, v___y_790_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg(lean_object* v_a_793_, lean_object* v_x_794_){
_start:
{
if (!lean_is_scalar(v_x_794_))
{
lean_object* v_key_795_; lean_object* v_value_796_; lean_object* v_tail_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_806_; 
v_key_795_ = lean_ctor_get(v_x_794_, 0);
v_value_796_ = lean_ctor_get(v_x_794_, 1);
v_tail_797_ = lean_ctor_get(v_x_794_, 2);
v_isSharedCheck_806_ = !lean_is_exclusive(v_x_794_);
if (v_isSharedCheck_806_ == 0)
{
v___x_799_ = v_x_794_;
v_isShared_800_ = v_isSharedCheck_806_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_tail_797_);
lean_inc(v_value_796_);
lean_inc(v_key_795_);
lean_dec(v_x_794_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_806_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
uint8_t v___x_801_; 
v___x_801_ = l_Lean_instBEqFVarId_beq(v_key_795_, v_a_793_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_804_; 
v___x_802_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg(v_a_793_, v_tail_797_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 2, v___x_802_);
v___x_804_ = v___x_799_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_key_795_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_value_796_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v___x_802_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
else
{
lean_del_object(v___x_799_);
lean_dec(v_value_796_);
lean_dec(v_key_795_);
return v_tail_797_;
}
}
}
else
{
return v_x_794_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg___boxed(lean_object* v_a_807_, lean_object* v_x_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg(v_a_807_, v_x_808_);
lean_dec(v_a_807_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg(lean_object* v_m_810_, lean_object* v_a_811_){
_start:
{
lean_object* v_size_812_; lean_object* v_buckets_813_; lean_object* v___x_814_; uint64_t v___x_815_; uint64_t v___x_816_; uint64_t v___x_817_; uint64_t v_fold_818_; uint64_t v___x_819_; uint64_t v___x_820_; uint64_t v___x_821_; size_t v___x_822_; size_t v___x_823_; size_t v___x_824_; size_t v___x_825_; size_t v___x_826_; lean_object* v_bkt_827_; uint8_t v___x_828_; 
v_size_812_ = lean_ctor_get(v_m_810_, 0);
v_buckets_813_ = lean_ctor_get(v_m_810_, 1);
v___x_814_ = lean_array_get_size(v_buckets_813_);
v___x_815_ = l_Lean_instHashableFVarId_hash(v_a_811_);
v___x_816_ = 32ULL;
v___x_817_ = lean_uint64_shift_right(v___x_815_, v___x_816_);
v_fold_818_ = lean_uint64_xor(v___x_815_, v___x_817_);
v___x_819_ = 16ULL;
v___x_820_ = lean_uint64_shift_right(v_fold_818_, v___x_819_);
v___x_821_ = lean_uint64_xor(v_fold_818_, v___x_820_);
v___x_822_ = lean_uint64_to_usize(v___x_821_);
v___x_823_ = lean_usize_of_nat(v___x_814_);
v___x_824_ = ((size_t)1ULL);
v___x_825_ = lean_usize_sub(v___x_823_, v___x_824_);
v___x_826_ = lean_usize_land(v___x_822_, v___x_825_);
v_bkt_827_ = lean_array_uget_borrowed(v_buckets_813_, v___x_826_);
v___x_828_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lean_Elab_Tactic_Do_FVarUses_add_spec__0_spec__0___redArg(v_a_811_, v_bkt_827_);
if (v___x_828_ == 0)
{
return v_m_810_;
}
else
{
lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_841_; 
lean_inc(v_bkt_827_);
lean_inc_ref(v_buckets_813_);
lean_inc(v_size_812_);
v_isSharedCheck_841_ = !lean_is_exclusive(v_m_810_);
if (v_isSharedCheck_841_ == 0)
{
lean_object* v_unused_842_; lean_object* v_unused_843_; 
v_unused_842_ = lean_ctor_get(v_m_810_, 1);
lean_dec(v_unused_842_);
v_unused_843_ = lean_ctor_get(v_m_810_, 0);
lean_dec(v_unused_843_);
v___x_830_ = v_m_810_;
v_isShared_831_ = v_isSharedCheck_841_;
goto v_resetjp_829_;
}
else
{
lean_dec(v_m_810_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_841_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_832_; lean_object* v_buckets_x27_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_839_; 
v___x_832_ = lean_box(0);
v_buckets_x27_833_ = lean_array_uset(v_buckets_813_, v___x_826_, v___x_832_);
v___x_834_ = lean_unsigned_to_nat(1u);
v___x_835_ = lean_nat_sub(v_size_812_, v___x_834_);
lean_dec(v_size_812_);
v___x_836_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg(v_a_811_, v_bkt_827_);
v___x_837_ = lean_array_uset(v_buckets_x27_833_, v___x_826_, v___x_836_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 1, v___x_837_);
lean_ctor_set(v___x_830_, 0, v___x_835_);
v___x_839_ = v___x_830_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v___x_835_);
lean_ctor_set(v_reuseFailAlloc_840_, 1, v___x_837_);
v___x_839_ = v_reuseFailAlloc_840_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
return v___x_839_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg___boxed(lean_object* v_m_844_, lean_object* v_a_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg(v_m_844_, v_a_845_);
lean_dec(v_a_845_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___redArg(lean_object* v_a_847_, lean_object* v_fallback_848_, lean_object* v_x_849_){
_start:
{
if (!lean_is_scalar(v_x_849_))
{
lean_object* v_key_850_; lean_object* v_value_851_; lean_object* v_tail_852_; uint8_t v___x_853_; 
v_key_850_ = lean_ctor_get(v_x_849_, 0);
v_value_851_ = lean_ctor_get(v_x_849_, 1);
v_tail_852_ = lean_ctor_get(v_x_849_, 2);
v___x_853_ = l_Lean_instBEqFVarId_beq(v_key_850_, v_a_847_);
if (v___x_853_ == 0)
{
v_x_849_ = v_tail_852_;
goto _start;
}
else
{
lean_inc(v_value_851_);
return v_value_851_;
}
}
else
{
lean_inc(v_fallback_848_);
return v_fallback_848_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___redArg___boxed(lean_object* v_a_855_, lean_object* v_fallback_856_, lean_object* v_x_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___redArg(v_a_855_, v_fallback_856_, v_x_857_);
lean_dec(v_x_857_);
lean_dec(v_fallback_856_);
lean_dec(v_a_855_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___redArg(lean_object* v_m_859_, lean_object* v_a_860_, lean_object* v_fallback_861_){
_start:
{
lean_object* v_buckets_862_; lean_object* v___x_863_; uint64_t v___x_864_; uint64_t v___x_865_; uint64_t v___x_866_; uint64_t v_fold_867_; uint64_t v___x_868_; uint64_t v___x_869_; uint64_t v___x_870_; size_t v___x_871_; size_t v___x_872_; size_t v___x_873_; size_t v___x_874_; size_t v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v_buckets_862_ = lean_ctor_get(v_m_859_, 1);
v___x_863_ = lean_array_get_size(v_buckets_862_);
v___x_864_ = l_Lean_instHashableFVarId_hash(v_a_860_);
v___x_865_ = 32ULL;
v___x_866_ = lean_uint64_shift_right(v___x_864_, v___x_865_);
v_fold_867_ = lean_uint64_xor(v___x_864_, v___x_866_);
v___x_868_ = 16ULL;
v___x_869_ = lean_uint64_shift_right(v_fold_867_, v___x_868_);
v___x_870_ = lean_uint64_xor(v_fold_867_, v___x_869_);
v___x_871_ = lean_uint64_to_usize(v___x_870_);
v___x_872_ = lean_usize_of_nat(v___x_863_);
v___x_873_ = ((size_t)1ULL);
v___x_874_ = lean_usize_sub(v___x_872_, v___x_873_);
v___x_875_ = lean_usize_land(v___x_871_, v___x_874_);
v___x_876_ = lean_array_uget_borrowed(v_buckets_862_, v___x_875_);
v___x_877_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___redArg(v_a_860_, v_fallback_861_, v___x_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___redArg___boxed(lean_object* v_m_878_, lean_object* v_a_879_, lean_object* v_fallback_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___redArg(v_m_878_, v_a_879_, v_fallback_880_);
lean_dec(v_fallback_880_);
lean_dec(v_a_879_);
lean_dec_ref(v_m_878_);
return v_res_881_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__3(void){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_886_ = lean_box(0);
v___x_887_ = lean_unsigned_to_nat(16u);
v___x_888_ = lean_mk_array(v___x_887_, v___x_886_);
return v___x_888_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_889_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__3, &l_Lean_Elab_Tactic_Do_countUsesDecl___closed__3_once, _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__3);
v___x_890_ = lean_unsigned_to_nat(0u);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
lean_ctor_set(v___x_891_, 1, v___x_889_);
return v___x_891_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_countUses___closed__1(void){
_start:
{
lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_893_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUses___closed__0));
v___x_894_ = l_Lean_stringToMessageData(v___x_893_);
return v___x_894_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_countUses___closed__3(void){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_896_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUses___closed__2));
v___x_897_ = l_Lean_stringToMessageData(v___x_896_);
return v___x_897_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Do_countUses___closed__5(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_899_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUses___closed__4));
v___x_900_ = l_Lean_stringToMessageData(v___x_899_);
return v___x_900_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_countUses(lean_object* v_e_901_, lean_object* v_subst_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_){
_start:
{
switch(lean_ptr_tag(v_e_901_))
{
case 0:
{
lean_object* v_deBruijnIndex_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
v_deBruijnIndex_908_ = lean_ctor_get(v_e_901_, 0);
v___x_909_ = lean_array_get_size(v_subst_902_);
v___x_910_ = lean_nat_dec_lt(v_deBruijnIndex_908_, v___x_909_);
if (v___x_910_ == 0)
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
lean_inc(v_deBruijnIndex_908_);
lean_dec_ref_known(v_e_901_, 1);
lean_dec_ref(v_subst_902_);
v___x_911_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUses___closed__1, &l_Lean_Elab_Tactic_Do_countUses___closed__1_once, _init_l_Lean_Elab_Tactic_Do_countUses___closed__1);
v___x_912_ = l_Nat_reprFast(v_deBruijnIndex_908_);
lean_dec(v_deBruijnIndex_908_);
v___x_913_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
v___x_914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_914_, 0, v___x_913_);
v___x_915_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_911_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUses___closed__3, &l_Lean_Elab_Tactic_Do_countUses___closed__3_once, _init_l_Lean_Elab_Tactic_Do_countUses___closed__3);
v___x_917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_915_);
lean_ctor_set(v___x_917_, 1, v___x_916_);
v___x_918_ = l_Nat_reprFast(v___x_909_);
v___x_919_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
v___x_920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
v___x_921_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_917_);
lean_ctor_set(v___x_921_, 1, v___x_920_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg(v___x_921_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
}
else
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; uint8_t v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; uint8_t v_tag_933_; 
v___x_924_ = lean_unsigned_to_nat(1u);
v___x_925_ = lean_nat_sub(v___x_909_, v___x_924_);
v___x_926_ = lean_nat_sub(v___x_925_, v_deBruijnIndex_908_);
lean_dec(v___x_925_);
v___x_927_ = lean_array_fget(v_subst_902_, v___x_926_);
lean_dec(v___x_926_);
lean_dec_ref(v_subst_902_);
v___x_928_ = 1;
v___x_929_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4, &l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4_once, _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4);
v___x_930_ = lean_box(v___x_928_);
v___x_931_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4___redArg(v___x_929_, v___x_927_, v___x_930_);
v___x_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_932_, 0, v_e_901_);
lean_ctor_set(v___x_932_, 1, v___x_931_);
v_tag_933_ = 0;
struct lean_results_1 _res = {v___x_932_, v_tag_933_};
return _res;
}
}
case 1:
{
lean_object* v_fvarId_934_; uint8_t v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v_tag_940_; 
lean_dec_ref(v_subst_902_);
v_fvarId_934_ = lean_ctor_get(v_e_901_, 0);
v___x_935_ = 1;
v___x_936_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4, &l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4_once, _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4);
v___x_937_ = lean_box(v___x_935_);
lean_inc(v_fvarId_934_);
v___x_938_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4___redArg(v___x_936_, v_fvarId_934_, v___x_937_);
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v_e_901_);
lean_ctor_set(v___x_939_, 1, v___x_938_);
v_tag_940_ = 0;
struct lean_results_1 _res = {v___x_939_, v_tag_940_};
return _res;
}
case 5:
{
lean_object* v_fn_941_; lean_object* v_arg_942_; lean_object* v___y_943_; uint8_t v___y_944_; 
v_fn_941_ = lean_ctor_get(v_e_901_, 0);
lean_inc_ref(v_fn_941_);
v_arg_942_ = lean_ctor_get(v_e_901_, 1);
lean_inc_ref(v_arg_942_);
lean_dec_ref_known(v_e_901_, 2);
lean_inc_ref(v_subst_902_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_fn_941_, v_subst_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
if (v___y_944_ == 0)
{
lean_object* v_fst_945_; lean_object* v_snd_946_; lean_object* v___y_947_; uint8_t v___y_948_; 
v_fst_945_ = lean_ctor_get(v___y_943_, 0);
lean_inc(v_fst_945_);
v_snd_946_ = lean_ctor_get(v___y_943_, 1);
lean_inc(v_snd_946_);
lean_dec(v___y_943_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_arg_942_, v_subst_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_object* v_fst_949_; lean_object* v_snd_950_; lean_object* v___x_952_; uint8_t v_isShared_953_; uint8_t v_isSharedCheck_960_; 
v_fst_949_ = lean_ctor_get(v___y_947_, 0);
v_snd_950_ = lean_ctor_get(v___y_947_, 1);
v_isSharedCheck_960_ = !lean_is_exclusive(v___y_947_);
if (v_isSharedCheck_960_ == 0)
{
v___x_952_ = v___y_947_;
v_isShared_953_ = v_isSharedCheck_960_;
goto v_resetjp_951_;
}
else
{
lean_inc(v_snd_950_);
lean_inc(v_fst_949_);
lean_dec(v___y_947_);
v___x_952_ = lean_box(0);
v_isShared_953_ = v_isSharedCheck_960_;
goto v_resetjp_951_;
}
v_resetjp_951_:
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_957_; 
v___x_954_ = l_Lean_Expr_app___override(v_fst_945_, v_fst_949_);
v___x_955_ = l_Lean_Elab_Tactic_Do_FVarUses_add(v_snd_946_, v_snd_950_);
lean_dec(v_snd_946_);
if (v_isShared_953_ == 0)
{
lean_ctor_set(v___x_952_, 1, v___x_955_);
lean_ctor_set(v___x_952_, 0, v___x_954_);
v___x_957_ = v___x_952_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_954_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v___x_955_);
v___x_957_ = v_reuseFailAlloc_959_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
uint8_t v_tag_958_; 
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
}
}
else
{
lean_dec(v_snd_946_);
lean_dec(v_fst_945_);
struct lean_results_1 _res = {v___y_947_, v___y_948_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_subst_902_);
struct lean_results_1 _res = {v___y_943_, v___y_944_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_961_; lean_object* v_binderType_962_; lean_object* v_body_963_; uint8_t v_binderInfo_964_; lean_object* v___y_965_; uint8_t v___y_966_; 
v_binderName_961_ = lean_ctor_get(v_e_901_, 0);
lean_inc(v_binderName_961_);
v_binderType_962_ = lean_ctor_get(v_e_901_, 1);
lean_inc_ref(v_binderType_962_);
v_body_963_ = lean_ctor_get(v_e_901_, 2);
lean_inc_ref(v_body_963_);
v_binderInfo_964_ = lean_ctor_get_uint8(v_e_901_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_901_, 3);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5(v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_965_ = _res.v0;
v___y_966_ = _res.v1;
}
if (v___y_966_ == 0)
{
lean_object* v___y_967_; uint8_t v___y_968_; 
lean_inc_ref(v_subst_902_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_binderType_962_, v_subst_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_967_ = _res.v0;
v___y_968_ = _res.v1;
}
if (v___y_968_ == 0)
{
lean_object* v_fst_969_; lean_object* v_snd_970_; lean_object* v___x_971_; lean_object* v___y_972_; uint8_t v___y_973_; 
v_fst_969_ = lean_ctor_get(v___y_967_, 0);
lean_inc(v_fst_969_);
v_snd_970_ = lean_ctor_get(v___y_967_, 1);
lean_inc(v_snd_970_);
lean_dec(v___y_967_);
lean_inc(v___y_965_);
v___x_971_ = lean_array_push(v_subst_902_, v___y_965_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_body_963_, v___x_971_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_972_ = _res.v0;
v___y_973_ = _res.v1;
}
if (v___y_973_ == 0)
{
lean_object* v_fst_974_; lean_object* v_snd_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_986_; 
v_fst_974_ = lean_ctor_get(v___y_972_, 0);
v_snd_975_ = lean_ctor_get(v___y_972_, 1);
v_isSharedCheck_986_ = !lean_is_exclusive(v___y_972_);
if (v_isSharedCheck_986_ == 0)
{
v___x_977_ = v___y_972_;
v_isShared_978_ = v_isSharedCheck_986_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_snd_975_);
lean_inc(v_fst_974_);
lean_dec(v___y_972_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_986_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_983_; 
v___x_979_ = l_Lean_Elab_Tactic_Do_FVarUses_add(v_snd_970_, v_snd_975_);
lean_dec(v_snd_970_);
v___x_980_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg(v___x_979_, v___y_965_);
lean_dec(v___y_965_);
v___x_981_ = l_Lean_Expr_lam___override(v_binderName_961_, v_fst_969_, v_fst_974_, v_binderInfo_964_);
if (v_isShared_978_ == 0)
{
lean_ctor_set(v___x_977_, 1, v___x_980_);
lean_ctor_set(v___x_977_, 0, v___x_981_);
v___x_983_ = v___x_977_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v___x_980_);
v___x_983_ = v_reuseFailAlloc_985_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
uint8_t v_tag_984_; 
v_tag_984_ = 0;
struct lean_results_1 _res = {v___x_983_, v_tag_984_};
return _res;
}
}
}
else
{
lean_dec(v_snd_970_);
lean_dec(v_fst_969_);
lean_dec(v___y_965_);
lean_dec(v_binderName_961_);
struct lean_results_1 _res = {v___y_972_, v___y_973_};
return _res;
}
}
else
{
lean_dec(v___y_965_);
lean_dec_ref(v_body_963_);
lean_dec(v_binderName_961_);
lean_dec_ref(v_subst_902_);
struct lean_results_1 _res = {v___y_967_, v___y_968_};
return _res;
}
}
else
{
uint8_t v_tag_987_; 
lean_dec_ref(v_body_963_);
lean_dec_ref(v_binderType_962_);
lean_dec(v_binderName_961_);
lean_dec_ref(v_subst_902_);
v_tag_987_ = 1;
struct lean_results_1 _res = {v___y_965_, v_tag_987_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_988_; lean_object* v_binderType_989_; lean_object* v_body_990_; uint8_t v_binderInfo_991_; lean_object* v___y_992_; uint8_t v___y_993_; 
v_binderName_988_ = lean_ctor_get(v_e_901_, 0);
lean_inc(v_binderName_988_);
v_binderType_989_ = lean_ctor_get(v_e_901_, 1);
lean_inc_ref(v_binderType_989_);
v_body_990_ = lean_ctor_get(v_e_901_, 2);
lean_inc_ref(v_body_990_);
v_binderInfo_991_ = lean_ctor_get_uint8(v_e_901_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_901_, 3);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5(v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
if (v___y_993_ == 0)
{
lean_object* v___y_994_; uint8_t v___y_995_; 
lean_inc_ref(v_subst_902_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_binderType_989_, v_subst_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_994_ = _res.v0;
v___y_995_ = _res.v1;
}
if (v___y_995_ == 0)
{
lean_object* v_fst_996_; lean_object* v_snd_997_; lean_object* v___x_998_; lean_object* v___y_999_; uint8_t v___y_1000_; 
v_fst_996_ = lean_ctor_get(v___y_994_, 0);
lean_inc(v_fst_996_);
v_snd_997_ = lean_ctor_get(v___y_994_, 1);
lean_inc(v_snd_997_);
lean_dec(v___y_994_);
lean_inc(v___y_992_);
v___x_998_ = lean_array_push(v_subst_902_, v___y_992_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_body_990_, v___x_998_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
if (v___y_1000_ == 0)
{
lean_object* v_fst_1001_; lean_object* v_snd_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1013_; 
v_fst_1001_ = lean_ctor_get(v___y_999_, 0);
v_snd_1002_ = lean_ctor_get(v___y_999_, 1);
v_isSharedCheck_1013_ = !lean_is_exclusive(v___y_999_);
if (v_isSharedCheck_1013_ == 0)
{
v___x_1004_ = v___y_999_;
v_isShared_1005_ = v_isSharedCheck_1013_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_snd_1002_);
lean_inc(v_fst_1001_);
lean_dec(v___y_999_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1013_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1010_; 
v___x_1006_ = l_Lean_Elab_Tactic_Do_FVarUses_add(v_snd_997_, v_snd_1002_);
lean_dec(v_snd_997_);
v___x_1007_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg(v___x_1006_, v___y_992_);
lean_dec(v___y_992_);
v___x_1008_ = l_Lean_Expr_forallE___override(v_binderName_988_, v_fst_996_, v_fst_1001_, v_binderInfo_991_);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 1, v___x_1007_);
lean_ctor_set(v___x_1004_, 0, v___x_1008_);
v___x_1010_ = v___x_1004_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v___x_1008_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v___x_1007_);
v___x_1010_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
uint8_t v_tag_1011_; 
v_tag_1011_ = 0;
struct lean_results_1 _res = {v___x_1010_, v_tag_1011_};
return _res;
}
}
}
else
{
lean_dec(v_snd_997_);
lean_dec(v_fst_996_);
lean_dec(v___y_992_);
lean_dec(v_binderName_988_);
struct lean_results_1 _res = {v___y_999_, v___y_1000_};
return _res;
}
}
else
{
lean_dec(v___y_992_);
lean_dec_ref(v_body_990_);
lean_dec(v_binderName_988_);
lean_dec_ref(v_subst_902_);
struct lean_results_1 _res = {v___y_994_, v___y_995_};
return _res;
}
}
else
{
uint8_t v_tag_1014_; 
lean_dec_ref(v_body_990_);
lean_dec_ref(v_binderType_989_);
lean_dec(v_binderName_988_);
lean_dec_ref(v_subst_902_);
v_tag_1014_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_1014_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1015_; lean_object* v_type_1016_; lean_object* v_value_1017_; lean_object* v_body_1018_; uint8_t v_nondep_1019_; lean_object* v___y_1020_; uint8_t v___y_1021_; 
v_declName_1015_ = lean_ctor_get(v_e_901_, 0);
lean_inc(v_declName_1015_);
v_type_1016_ = lean_ctor_get(v_e_901_, 1);
lean_inc_ref(v_type_1016_);
v_value_1017_ = lean_ctor_get(v_e_901_, 2);
lean_inc_ref(v_value_1017_);
v_body_1018_ = lean_ctor_get(v_e_901_, 3);
lean_inc_ref(v_body_1018_);
v_nondep_1019_ = lean_ctor_get_uint8(v_e_901_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_901_, 4);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5(v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1020_ = _res.v0;
v___y_1021_ = _res.v1;
}
if (v___y_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v___y_1023_; uint8_t v___y_1024_; 
lean_inc(v___y_1020_);
lean_inc_ref(v_subst_902_);
v___x_1022_ = lean_array_push(v_subst_902_, v___y_1020_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_body_1018_, v___x_1022_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1023_ = _res.v0;
v___y_1024_ = _res.v1;
}
if (v___y_1024_ == 0)
{
lean_object* v_fst_1025_; lean_object* v_snd_1026_; lean_object* v___x_1027_; lean_object* v___y_1028_; uint8_t v___y_1029_; 
v_fst_1025_ = lean_ctor_get(v___y_1023_, 0);
lean_inc(v_fst_1025_);
v_snd_1026_ = lean_ctor_get(v___y_1023_, 1);
lean_inc(v_snd_1026_);
lean_dec(v___y_1023_);
v___x_1027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1027_, 0, v_value_1017_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUsesDecl(v___y_1020_, v_type_1016_, v___x_1027_, v_snd_1026_, v_subst_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
lean_dec(v___y_1020_);
if (v___y_1029_ == 0)
{
lean_object* v_snd_1030_; lean_object* v_fst_1031_; 
v_snd_1030_ = lean_ctor_get(v___y_1028_, 1);
lean_inc(v_snd_1030_);
v_fst_1031_ = lean_ctor_get(v_snd_1030_, 0);
lean_inc(v_fst_1031_);
if (lean_obj_tag(v_fst_1031_) == 1)
{
lean_object* v_fst_1032_; lean_object* v_snd_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1043_; 
v_fst_1032_ = lean_ctor_get(v___y_1028_, 0);
lean_inc(v_fst_1032_);
lean_dec(v___y_1028_);
v_snd_1033_ = lean_ctor_get(v_snd_1030_, 1);
v_isSharedCheck_1043_ = !lean_is_exclusive(v_snd_1030_);
if (v_isSharedCheck_1043_ == 0)
{
lean_object* v_unused_1044_; 
v_unused_1044_ = lean_ctor_get(v_snd_1030_, 0);
lean_dec(v_unused_1044_);
v___x_1035_ = v_snd_1030_;
v_isShared_1036_ = v_isSharedCheck_1043_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_snd_1033_);
lean_dec(v_snd_1030_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1043_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v_val_1037_; lean_object* v___x_1038_; lean_object* v___x_1040_; 
v_val_1037_ = lean_ctor_get(v_fst_1031_, 0);
lean_inc(v_val_1037_);
lean_dec_ref_known(v_fst_1031_, 1);
v___x_1038_ = l_Lean_Expr_letE___override(v_declName_1015_, v_fst_1032_, v_val_1037_, v_fst_1025_, v_nondep_1019_);
if (v_isShared_1036_ == 0)
{
lean_ctor_set(v___x_1035_, 0, v___x_1038_);
v___x_1040_ = v___x_1035_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v___x_1038_);
lean_ctor_set(v_reuseFailAlloc_1042_, 1, v_snd_1033_);
v___x_1040_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
uint8_t v_tag_1041_; 
v_tag_1041_ = 0;
struct lean_results_1 _res = {v___x_1040_, v_tag_1041_};
return _res;
}
}
}
else
{
lean_object* v___x_1045_; 
lean_dec(v_fst_1031_);
lean_dec(v_snd_1030_);
lean_dec(v___y_1028_);
lean_dec(v_fst_1025_);
lean_dec(v_declName_1015_);
v___x_1045_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUses___closed__5, &l_Lean_Elab_Tactic_Do_countUses___closed__5_once, _init_l_Lean_Elab_Tactic_Do_countUses___closed__5);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg(v___x_1045_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
}
}
else
{
uint8_t v_tag_1048_; 
lean_dec(v_fst_1025_);
lean_dec(v_declName_1015_);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___y_1028_, v_tag_1048_};
return _res;
}
}
else
{
lean_dec(v___y_1020_);
lean_dec_ref(v_value_1017_);
lean_dec_ref(v_type_1016_);
lean_dec(v_declName_1015_);
lean_dec_ref(v_subst_902_);
struct lean_results_1 _res = {v___y_1023_, v___y_1024_};
return _res;
}
}
else
{
uint8_t v_tag_1049_; 
lean_dec_ref(v_body_1018_);
lean_dec_ref(v_value_1017_);
lean_dec_ref(v_type_1016_);
lean_dec(v_declName_1015_);
lean_dec_ref(v_subst_902_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1020_, v_tag_1049_};
return _res;
}
}
case 10:
{
lean_object* v_data_1050_; lean_object* v_expr_1051_; lean_object* v___f_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; 
v_data_1050_ = lean_ctor_get(v_e_901_, 0);
lean_inc(v_data_1050_);
v_expr_1051_ = lean_ctor_get(v_e_901_, 1);
lean_inc_ref(v_expr_1051_);
lean_dec_ref_known(v_e_901_, 2);
v___f_1052_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_countUses___lam__0), 2, 1);
lean_closure_set(v___f_1052_, 0, v_data_1050_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_expr_1051_, v_subst_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
lean_object* v___x_1055_; uint8_t v_tag_1056_; 
v___x_1055_ = l_Lean_Elab_Tactic_Do_over1Of2___redArg(v___f_1052_, v___y_1053_);
v_tag_1056_ = 0;
struct lean_results_1 _res = {v___x_1055_, v_tag_1056_};
return _res;
}
else
{
lean_dec_ref(v___f_1052_);
struct lean_results_1 _res = {v___y_1053_, v___y_1054_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1057_; lean_object* v_idx_1058_; lean_object* v_struct_1059_; lean_object* v___f_1060_; lean_object* v___y_1061_; uint8_t v___y_1062_; 
v_typeName_1057_ = lean_ctor_get(v_e_901_, 0);
lean_inc(v_typeName_1057_);
v_idx_1058_ = lean_ctor_get(v_e_901_, 1);
lean_inc(v_idx_1058_);
v_struct_1059_ = lean_ctor_get(v_e_901_, 2);
lean_inc_ref(v_struct_1059_);
lean_dec_ref_known(v_e_901_, 3);
v___f_1060_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_countUses___lam__1), 3, 2);
lean_closure_set(v___f_1060_, 0, v_typeName_1057_);
lean_closure_set(v___f_1060_, 1, v_idx_1058_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_struct_1059_, v_subst_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
lean_object* v___x_1063_; uint8_t v_tag_1064_; 
v___x_1063_ = l_Lean_Elab_Tactic_Do_over1Of2___redArg(v___f_1060_, v___y_1061_);
v_tag_1064_ = 0;
struct lean_results_1 _res = {v___x_1063_, v_tag_1064_};
return _res;
}
else
{
lean_dec_ref(v___f_1060_);
struct lean_results_1 _res = {v___y_1061_, v___y_1062_};
return _res;
}
}
default: 
{
lean_object* v___x_1065_; lean_object* v___x_1066_; uint8_t v_tag_1067_; 
lean_dec_ref(v_subst_902_);
v___x_1065_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4, &l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4_once, _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4);
v___x_1066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1066_, 0, v_e_901_);
lean_ctor_set(v___x_1066_, 1, v___x_1065_);
v_tag_1067_ = 0;
struct lean_results_1 _res = {v___x_1066_, v_tag_1067_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_countUsesDecl(lean_object* v_fvarId_1068_, lean_object* v_ty_1069_, lean_object* v_val_x3f_1070_, lean_object* v_bodyUses_1071_, lean_object* v_subst_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v___f_1078_; lean_object* v___y_1079_; uint8_t v___y_1080_; 
v___f_1078_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUsesDecl___closed__0));
lean_inc_ref(v_subst_1072_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_ty_1069_, v_subst_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_);
v___y_1079_ = _res.v0;
v___y_1080_ = _res.v1;
}
if (v___y_1080_ == 0)
{
lean_object* v_fst_1081_; lean_object* v_snd_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1121_; 
v_fst_1081_ = lean_ctor_get(v___y_1079_, 0);
v_snd_1082_ = lean_ctor_get(v___y_1079_, 1);
v_isSharedCheck_1121_ = !lean_is_exclusive(v___y_1079_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1084_ = v___y_1079_;
v_isShared_1085_ = v_isSharedCheck_1121_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_snd_1082_);
lean_inc(v_fst_1081_);
lean_dec(v___y_1079_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1121_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___y_1087_; uint8_t v___y_1088_; lean_object* v___y_1089_; lean_object* v_fst_1102_; lean_object* v_snd_1103_; 
if (!lean_is_scalar(v_val_x3f_1070_))
{
lean_object* v_val_1114_; lean_object* v___y_1115_; uint8_t v___y_1116_; 
v_val_1114_ = lean_ctor_get(v_val_x3f_1070_, 0);
lean_inc(v_val_1114_);
lean_dec_ref_known(v_val_x3f_1070_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_val_1114_, v_subst_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_);
v___y_1115_ = _res.v0;
v___y_1116_ = _res.v1;
}
if (v___y_1116_ == 0)
{
lean_object* v___x_1117_; lean_object* v_fst_1118_; lean_object* v_snd_1119_; 
v___x_1117_ = l_Lean_Elab_Tactic_Do_over1Of2___redArg(v___f_1078_, v___y_1115_);
v_fst_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_fst_1118_);
v_snd_1119_ = lean_ctor_get(v___x_1117_, 1);
lean_inc(v_snd_1119_);
lean_dec_ref(v___x_1117_);
v_fst_1102_ = v_fst_1118_;
v_snd_1103_ = v_snd_1119_;
goto v___jp_1101_;
}
else
{
uint8_t v_tag_1120_; 
lean_del_object(v___x_1084_);
lean_dec(v_snd_1082_);
lean_dec(v_fst_1081_);
lean_dec_ref(v_bodyUses_1071_);
v_tag_1120_ = 1;
struct lean_results_1 _res = {v___y_1115_, v_tag_1120_};
return _res;
}
}
else
{
lean_object* v___x_1113_; 
lean_dec_ref(v_subst_1072_);
v___x_1113_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4, &l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4_once, _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4);
v_fst_1102_ = v_val_x3f_1070_;
v_snd_1103_ = v___x_1113_;
goto v___jp_1101_;
}
v___jp_1086_:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1097_; 
v___x_1090_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg(v___y_1089_, v_fvarId_1068_);
v___x_1091_ = lean_box(0);
v___x_1092_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2));
v___x_1093_ = l_Lean_Elab_Tactic_Do_Uses_toNat(v___y_1088_);
v___x_1094_ = l_Lean_KVMap_setNat(v___x_1091_, v___x_1092_, v___x_1093_);
v___x_1095_ = l_Lean_Elab_Tactic_Do_addMData(v___x_1094_, v_fst_1081_);
if (v_isShared_1085_ == 0)
{
lean_ctor_set(v___x_1084_, 1, v___x_1090_);
lean_ctor_set(v___x_1084_, 0, v___y_1087_);
v___x_1097_ = v___x_1084_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___y_1087_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v___x_1090_);
v___x_1097_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v___x_1098_; uint8_t v_tag_1099_; 
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1095_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
v_tag_1099_ = 0;
struct lean_results_1 _res = {v___x_1098_, v_tag_1099_};
return _res;
}
}
v___jp_1101_:
{
uint8_t v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v___x_1107_; uint8_t v___x_1108_; 
v___x_1104_ = 0;
v___x_1105_ = lean_box(v___x_1104_);
v___x_1106_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___redArg(v_bodyUses_1071_, v_fvarId_1068_, v___x_1105_);
lean_dec(v___x_1105_);
v___x_1107_ = lean_unbox(v___x_1106_);
v___x_1108_ = l_Lean_Elab_Tactic_Do_instBEqUses_beq(v___x_1107_, v___x_1104_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v___x_1109_ = l_Lean_Elab_Tactic_Do_FVarUses_add(v_bodyUses_1071_, v_snd_1082_);
lean_dec_ref(v_bodyUses_1071_);
v___x_1110_ = l_Lean_Elab_Tactic_Do_FVarUses_add(v___x_1109_, v_snd_1103_);
lean_dec_ref(v___x_1109_);
v___x_1111_ = lean_unbox(v___x_1106_);
lean_dec(v___x_1106_);
v___y_1087_ = v_fst_1102_;
v___y_1088_ = v___x_1111_;
v___y_1089_ = v___x_1110_;
goto v___jp_1086_;
}
else
{
uint8_t v___x_1112_; 
lean_dec_ref(v_snd_1103_);
lean_dec(v_snd_1082_);
v___x_1112_ = lean_unbox(v___x_1106_);
lean_dec(v___x_1106_);
v___y_1087_ = v_fst_1102_;
v___y_1088_ = v___x_1112_;
v___y_1089_ = v_bodyUses_1071_;
goto v___jp_1086_;
}
}
}
}
else
{
uint8_t v_tag_1122_; 
lean_dec_ref(v_subst_1072_);
lean_dec_ref(v_bodyUses_1071_);
lean_dec(v_val_x3f_1070_);
v_tag_1122_ = 1;
struct lean_results_1 _res = {v___y_1079_, v_tag_1122_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUsesDecl___boxed(lean_object* v_fvarId_1123_, lean_object* v_ty_1124_, lean_object* v_val_x3f_1125_, lean_object* v_bodyUses_1126_, lean_object* v_subst_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
lean_object* v_res_1133_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUsesDecl(v_fvarId_1123_, v_ty_1124_, v_val_x3f_1125_, v_bodyUses_1126_, v_subst_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v_res_1133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1133_, 0, _res.v0);
}
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
lean_dec_ref(v_a_1128_);
lean_dec(v_fvarId_1123_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUses___boxed(lean_object* v_e_1134_, lean_object* v_subst_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_){
_start:
{
lean_object* v_res_1141_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v_e_1134_, v_subst_1135_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_);
v_res_1141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1141_, 0, _res.v0);
}
lean_dec(v_a_1139_);
lean_dec_ref(v_a_1138_);
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0(lean_object* v_00_u03b2_1142_, lean_object* v_m_1143_, lean_object* v_a_1144_, lean_object* v_fallback_1145_){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___redArg(v_m_1143_, v_a_1144_, v_fallback_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0___boxed(lean_object* v_00_u03b2_1147_, lean_object* v_m_1148_, lean_object* v_a_1149_, lean_object* v_fallback_1150_){
_start:
{
lean_object* v_res_1151_; 
v_res_1151_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0(v_00_u03b2_1147_, v_m_1148_, v_a_1149_, v_fallback_1150_);
lean_dec(v_fallback_1150_);
lean_dec(v_a_1149_);
lean_dec_ref(v_m_1148_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1(lean_object* v_00_u03b2_1152_, lean_object* v_m_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___redArg(v_m_1153_, v_a_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1___boxed(lean_object* v_00_u03b2_1156_, lean_object* v_m_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1(v_00_u03b2_1156_, v_m_1157_, v_a_1158_);
lean_dec(v_a_1158_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3(lean_object* v_00_u03b1_1160_, lean_object* v_msg_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___redArg(v_msg_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3___boxed(lean_object* v_00_u03b1_1169_, lean_object* v_msg_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v_res_1176_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Do_countUses_spec__3(v_00_u03b1_1169_, v_msg_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v_res_1176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1176_, 0, _res.v0);
}
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4(lean_object* v_00_u03b2_1177_, lean_object* v_m_1178_, lean_object* v_a_1179_, lean_object* v_b_1180_){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4___redArg(v_m_1178_, v_a_1179_, v_b_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9(lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___redArg(v___y_1185_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9___boxed(lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Elab_Tactic_Do_countUses_spec__5_spec__9(v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0(lean_object* v_00_u03b2_1195_, lean_object* v_a_1196_, lean_object* v_fallback_1197_, lean_object* v_x_1198_){
_start:
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___redArg(v_a_1196_, v_fallback_1197_, v_x_1198_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1200_, lean_object* v_a_1201_, lean_object* v_fallback_1202_, lean_object* v_x_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__0_spec__0(v_00_u03b2_1200_, v_a_1201_, v_fallback_1202_, v_x_1203_);
lean_dec(v_x_1203_);
lean_dec(v_fallback_1202_);
lean_dec(v_a_1201_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2(lean_object* v_00_u03b2_1205_, lean_object* v_a_1206_, lean_object* v_x_1207_){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___redArg(v_a_1206_, v_x_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1209_, lean_object* v_a_1210_, lean_object* v_x_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Elab_Tactic_Do_countUsesDecl_spec__1_spec__2(v_00_u03b2_1209_, v_a_1210_, v_x_1211_);
lean_dec(v_a_1210_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4_spec__7(lean_object* v_00_u03b2_1213_, lean_object* v_a_1214_, lean_object* v_b_1215_, lean_object* v_x_1216_){
_start:
{
lean_object* v___x_1217_; 
v___x_1217_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Do_countUses_spec__4_spec__7___redArg(v_a_1214_, v_b_1215_, v_x_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2(lean_object* v_as_1220_, size_t v_i_1221_, size_t v_stop_1222_, lean_object* v_b_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_){
_start:
{
uint8_t v___x_1229_; 
v___x_1229_ = lean_usize_dec_eq(v_i_1221_, v_stop_1222_);
if (v___x_1229_ == 0)
{
size_t v___x_1230_; size_t v___x_1231_; lean_object* v___x_1232_; 
v___x_1230_ = ((size_t)1ULL);
v___x_1231_ = lean_usize_sub(v_i_1221_, v___x_1230_);
v___x_1232_ = lean_array_uget_borrowed(v_as_1220_, v___x_1231_);
if (!lean_is_scalar(v___x_1232_))
{
lean_object* v_val_1235_; lean_object* v_fst_1236_; lean_object* v_snd_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___y_1242_; uint8_t v___y_1243_; 
v_val_1235_ = lean_ctor_get(v___x_1232_, 0);
v_fst_1236_ = lean_ctor_get(v_b_1223_, 0);
lean_inc(v_fst_1236_);
v_snd_1237_ = lean_ctor_get(v_b_1223_, 1);
lean_inc(v_snd_1237_);
lean_dec_ref(v_b_1223_);
v___x_1238_ = l_Lean_LocalDecl_fvarId(v_val_1235_);
v___x_1239_ = l_Lean_LocalDecl_type(v_val_1235_);
v___x_1240_ = l_Lean_LocalDecl_value_x3f(v_val_1235_, v___x_1229_);
v___x_1241_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUsesDecl(v___x_1238_, v___x_1239_, v___x_1240_, v_snd_1237_, v___x_1241_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_);
v___y_1242_ = _res.v0;
v___y_1243_ = _res.v1;
}
lean_dec(v___x_1238_);
if (v___y_1243_ == 0)
{
lean_object* v_snd_1244_; lean_object* v_fst_1245_; lean_object* v_fst_1246_; lean_object* v_snd_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1263_; 
v_snd_1244_ = lean_ctor_get(v___y_1242_, 1);
lean_inc(v_snd_1244_);
v_fst_1245_ = lean_ctor_get(v___y_1242_, 0);
lean_inc(v_fst_1245_);
lean_dec(v___y_1242_);
v_fst_1246_ = lean_ctor_get(v_snd_1244_, 0);
v_snd_1247_ = lean_ctor_get(v_snd_1244_, 1);
v_isSharedCheck_1263_ = !lean_is_exclusive(v_snd_1244_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1249_ = v_snd_1244_;
v_isShared_1250_ = v_isSharedCheck_1263_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_snd_1247_);
lean_inc(v_fst_1246_);
lean_dec(v_snd_1244_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1263_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
lean_object* v___y_1252_; 
if (!lean_is_scalar(v_fst_1246_))
{
lean_object* v_val_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v_val_1260_ = lean_ctor_get(v_fst_1246_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v_fst_1246_, 1);
lean_inc(v_val_1235_);
v___x_1261_ = l_Lean_LocalDecl_setType(v_val_1235_, v_fst_1245_);
v___x_1262_ = l_Lean_LocalDecl_setValue(v___x_1261_, v_val_1260_);
v___y_1252_ = v___x_1262_;
goto v___jp_1251_;
}
else
{
lean_object* v___x_1259_; 
lean_inc(v_val_1235_);
v___x_1259_ = l_Lean_LocalDecl_setType(v_val_1235_, v_fst_1245_);
v___y_1252_ = v___x_1259_;
goto v___jp_1251_;
}
v___jp_1251_:
{
lean_object* v___x_1253_; lean_object* v___x_1255_; 
v___x_1253_ = lean_array_push(v_fst_1236_, v___y_1252_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 0, v___x_1253_);
v___x_1255_ = v___x_1249_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1253_);
lean_ctor_set(v_reuseFailAlloc_1258_, 1, v_snd_1247_);
v___x_1255_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
v_i_1221_ = v___x_1231_;
v_b_1223_ = v___x_1255_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1264_; 
lean_dec(v_fst_1236_);
v_tag_1264_ = 1;
struct lean_results_1 _res = {v___y_1242_, v_tag_1264_};
return _res;
}
}
else
{
v_i_1221_ = v___x_1231_;
goto _start;
}
}
else
{
uint8_t v_tag_1265_; 
v_tag_1265_ = 0;
struct lean_results_1 _res = {v_b_1223_, v_tag_1265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___boxed(lean_object* v_as_1266_, lean_object* v_i_1267_, lean_object* v_stop_1268_, lean_object* v_b_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
size_t v_i_boxed_1275_; size_t v_stop_boxed_1276_; lean_object* v_res_1277_; 
v_i_boxed_1275_ = lean_unbox_usize(v_i_1267_);
lean_dec(v_i_1267_);
v_stop_boxed_1276_ = lean_unbox_usize(v_stop_1268_);
lean_dec(v_stop_1268_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2(v_as_1266_, v_i_boxed_1275_, v_stop_boxed_1276_, v_b_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
v_res_1277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1277_, 0, _res.v0);
}
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec_ref(v_as_1266_);
return v_res_1277_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1(lean_object* v_x_1278_, lean_object* v_x_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
if (lean_ptr_tag(v_x_1278_) == 0)
{
lean_object* v_cs_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; uint8_t v___x_1288_; 
v_cs_1285_ = lean_ctor_get(v_x_1278_, 0);
v___x_1286_ = lean_array_get_size(v_cs_1285_);
v___x_1287_ = lean_unsigned_to_nat(0u);
v___x_1288_ = lean_nat_dec_lt(v___x_1287_, v___x_1286_);
if (v___x_1288_ == 0)
{
uint8_t v_tag_1289_; 
v_tag_1289_ = 0;
struct lean_results_1 _res = {v_x_1279_, v_tag_1289_};
return _res;
}
else
{
size_t v___x_1290_; size_t v___x_1291_; 
v___x_1290_ = lean_usize_of_nat(v___x_1286_);
v___x_1291_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1_spec__3(v_cs_1285_, v___x_1290_, v___x_1291_, v_x_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
}
}
else
{
lean_object* v_vs_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; uint8_t v___x_1297_; 
v_vs_1294_ = lean_ctor_get(v_x_1278_, 0);
v___x_1295_ = lean_array_get_size(v_vs_1294_);
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = lean_nat_dec_lt(v___x_1296_, v___x_1295_);
if (v___x_1297_ == 0)
{
uint8_t v_tag_1298_; 
v_tag_1298_ = 0;
struct lean_results_1 _res = {v_x_1279_, v_tag_1298_};
return _res;
}
else
{
size_t v___x_1299_; size_t v___x_1300_; 
v___x_1299_ = lean_usize_of_nat(v___x_1295_);
v___x_1300_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2(v_vs_1294_, v___x_1299_, v___x_1300_, v_x_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1_spec__3(lean_object* v_as_1303_, size_t v_i_1304_, size_t v_stop_1305_, lean_object* v_b_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_){
_start:
{
uint8_t v___x_1312_; 
v___x_1312_ = lean_usize_dec_eq(v_i_1304_, v_stop_1305_);
if (v___x_1312_ == 0)
{
size_t v___x_1313_; size_t v___x_1314_; lean_object* v___x_1315_; lean_object* v___y_1316_; uint8_t v___y_1317_; 
v___x_1313_ = ((size_t)1ULL);
v___x_1314_ = lean_usize_sub(v_i_1304_, v___x_1313_);
v___x_1315_ = lean_array_uget_borrowed(v_as_1303_, v___x_1314_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1(v___x_1315_, v_b_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_);
v___y_1316_ = _res.v0;
v___y_1317_ = _res.v1;
}
if (v___y_1317_ == 0)
{
v_i_1304_ = v___x_1314_;
v_b_1306_ = v___y_1316_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1316_, v___y_1317_};
return _res;
}
}
else
{
uint8_t v_tag_1320_; 
v_tag_1320_ = 0;
struct lean_results_1 _res = {v_b_1306_, v_tag_1320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_as_1321_, lean_object* v_i_1322_, lean_object* v_stop_1323_, lean_object* v_b_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
size_t v_i_boxed_1330_; size_t v_stop_boxed_1331_; lean_object* v_res_1332_; 
v_i_boxed_1330_ = lean_unbox_usize(v_i_1322_);
lean_dec(v_i_1322_);
v_stop_boxed_1331_ = lean_unbox_usize(v_stop_1323_);
lean_dec(v_stop_1323_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1_spec__3(v_as_1321_, v_i_boxed_1330_, v_stop_boxed_1331_, v_b_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
v_res_1332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1332_, 0, _res.v0);
}
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec(v___y_1326_);
lean_dec_ref(v___y_1325_);
lean_dec_ref(v_as_1321_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1___boxed(lean_object* v_x_1333_, lean_object* v_x_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v_res_1340_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1(v_x_1333_, v_x_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
v_res_1340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1340_, 0, _res.v0);
}
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec_ref(v_x_1333_);
return v_res_1340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0(lean_object* v_t_1341_, lean_object* v_init_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_){
_start:
{
lean_object* v_root_1348_; lean_object* v_tail_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
v_root_1348_ = lean_ctor_get(v_t_1341_, 0);
v_tail_1349_ = lean_ctor_get(v_t_1341_, 1);
v___x_1350_ = lean_array_get_size(v_tail_1349_);
v___x_1351_ = lean_unsigned_to_nat(0u);
v___x_1352_ = lean_nat_dec_lt(v___x_1351_, v___x_1350_);
if (v___x_1352_ == 0)
{
return l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1(v_root_1348_, v_init_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
}
else
{
size_t v___x_1355_; size_t v___x_1356_; lean_object* v___y_1357_; uint8_t v___y_1358_; 
v___x_1355_ = lean_usize_of_nat(v___x_1350_);
v___x_1356_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2(v_tail_1349_, v___x_1355_, v___x_1356_, v_init_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
return l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__1(v_root_1348_, v___y_1357_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
}
else
{
struct lean_results_1 _res = {v___y_1357_, v___y_1358_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0___boxed(lean_object* v_t_1361_, lean_object* v_init_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v_res_1368_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0(v_t_1361_, v_init_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_);
v_res_1368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1368_, 0, _res.v0);
}
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec_ref(v_t_1361_);
return v_res_1368_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0(lean_object* v_lctx_1369_, lean_object* v_init_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_decls_1376_; 
v_decls_1376_ = lean_ctor_get(v_lctx_1369_, 1);
return l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0(v_decls_1376_, v_init_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0___boxed(lean_object* v_lctx_1379_, lean_object* v_init_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
lean_object* v_res_1386_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0(v_lctx_1379_, v_init_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_);
v_res_1386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1386_, 0, _res.v0);
}
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec_ref(v_lctx_1379_);
return v_res_1386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg(size_t v_sz_1387_, size_t v_i_1388_, lean_object* v_bs_1389_, lean_object* v___y_1390_){
_start:
{
uint8_t v___x_1392_; 
v___x_1392_ = lean_usize_dec_lt(v_i_1388_, v_sz_1387_);
if (v___x_1392_ == 0)
{
uint8_t v_tag_1393_; 
v_tag_1393_ = 0;
struct lean_results_1 _res = {v_bs_1389_, v_tag_1393_};
return _res;
}
else
{
lean_object* v_v_1394_; lean_object* v___x_1395_; lean_object* v_bs_x27_1396_; lean_object* v_a_1398_; 
v_v_1394_ = lean_array_uget(v_bs_1389_, v_i_1388_);
v___x_1395_ = lean_unsigned_to_nat(0u);
v_bs_x27_1396_ = lean_array_uset(v_bs_1389_, v_i_1388_, v___x_1395_);
if (!lean_is_scalar(v_v_1394_))
{
lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1418_; 
v_isSharedCheck_1418_ = !lean_is_exclusive(v_v_1394_);
if (v_isSharedCheck_1418_ == 0)
{
lean_object* v_unused_1419_; 
v_unused_1419_ = lean_ctor_get(v_v_1394_, 0);
lean_dec(v_unused_1419_);
v___x_1405_ = v_v_1394_;
v_isShared_1406_ = v_isSharedCheck_1418_;
goto v_resetjp_1404_;
}
else
{
lean_dec(v_v_1394_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1418_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1414_; 
v___x_1407_ = l_Lean_instInhabitedLocalDecl_default;
v___x_1408_ = lean_st_ref_take(v___y_1390_);
v___x_1409_ = lean_array_get_size(v___x_1408_);
v___x_1410_ = lean_unsigned_to_nat(1u);
v___x_1411_ = lean_nat_sub(v___x_1409_, v___x_1410_);
v___x_1412_ = lean_array_get_borrowed(v___x_1407_, v___x_1408_, v___x_1411_);
lean_dec(v___x_1411_);
lean_inc(v___x_1412_);
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 0, v___x_1412_);
v___x_1414_ = v___x_1405_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v___x_1412_);
v___x_1414_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = lean_array_pop(v___x_1408_);
v___x_1416_ = lean_st_ref_put(v___y_1390_, v___x_1415_);
v_a_1398_ = v___x_1414_;
goto v___jp_1397_;
}
}
}
else
{
v_a_1398_ = v_v_1394_;
goto v___jp_1397_;
}
v___jp_1397_:
{
size_t v___x_1399_; size_t v___x_1400_; lean_object* v___x_1401_; 
v___x_1399_ = ((size_t)1ULL);
v___x_1400_ = lean_usize_add(v_i_1388_, v___x_1399_);
v___x_1401_ = lean_array_uset(v_bs_x27_1396_, v_i_1388_, v_a_1398_);
v_i_1388_ = v___x_1400_;
v_bs_1389_ = v___x_1401_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg___boxed(lean_object* v_sz_1420_, lean_object* v_i_1421_, lean_object* v_bs_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
size_t v_sz_boxed_1425_; size_t v_i_boxed_1426_; lean_object* v_res_1427_; 
v_sz_boxed_1425_ = lean_unbox_usize(v_sz_1420_);
lean_dec(v_sz_1420_);
v_i_boxed_1426_ = lean_unbox_usize(v_i_1421_);
lean_dec(v_i_1421_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg(v_sz_boxed_1425_, v_i_boxed_1426_, v_bs_1422_, v___y_1423_);
v_res_1427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1427_, 0, _res.v0);
}
lean_dec(v___y_1423_);
return v_res_1427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2(lean_object* v_x_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_){
_start:
{
if (lean_ptr_tag(v_x_1428_) == 0)
{
lean_object* v_cs_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1448_; 
v_cs_1435_ = lean_ctor_get(v_x_1428_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v_x_1428_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1437_ = v_x_1428_;
v_isShared_1438_ = v_isSharedCheck_1448_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_cs_1435_);
lean_dec(v_x_1428_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1448_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
size_t v_sz_1439_; size_t v___x_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
v_sz_1439_ = lean_array_size(v_cs_1435_);
v___x_1440_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2_spec__5(v_sz_1439_, v___x_1440_, v_cs_1435_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
lean_object* v___x_1444_; 
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 0, v___y_1441_);
v___x_1444_ = v___x_1437_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___y_1441_);
v___x_1444_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
uint8_t v_tag_1445_; 
v_tag_1445_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1445_};
return _res;
}
}
else
{
uint8_t v_tag_1447_; 
lean_del_object(v___x_1437_);
v_tag_1447_ = 1;
struct lean_results_1 _res = {v___y_1441_, v_tag_1447_};
return _res;
}
}
}
else
{
lean_object* v_vs_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1462_; 
v_vs_1449_ = lean_ctor_get(v_x_1428_, 0);
v_isSharedCheck_1462_ = !lean_is_exclusive(v_x_1428_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1451_ = v_x_1428_;
v_isShared_1452_ = v_isSharedCheck_1462_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_vs_1449_);
lean_dec(v_x_1428_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1462_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
size_t v_sz_1453_; size_t v___x_1454_; lean_object* v___y_1455_; uint8_t v___y_1456_; 
v_sz_1453_ = lean_array_size(v_vs_1449_);
v___x_1454_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg(v_sz_1453_, v___x_1454_, v_vs_1449_, v___y_1429_);
v___y_1455_ = _res.v0;
v___y_1456_ = _res.v1;
}
if (v___y_1456_ == 0)
{
lean_object* v___x_1458_; 
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 0, v___y_1455_);
v___x_1458_ = v___x_1451_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v___y_1455_);
v___x_1458_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
uint8_t v_tag_1459_; 
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1459_};
return _res;
}
}
else
{
uint8_t v_tag_1461_; 
lean_del_object(v___x_1451_);
v_tag_1461_ = 1;
struct lean_results_1 _res = {v___y_1455_, v_tag_1461_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2_spec__5(size_t v_sz_1463_, size_t v_i_1464_, lean_object* v_bs_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
uint8_t v___x_1472_; 
v___x_1472_ = lean_usize_dec_lt(v_i_1464_, v_sz_1463_);
if (v___x_1472_ == 0)
{
uint8_t v_tag_1473_; 
v_tag_1473_ = 0;
struct lean_results_1 _res = {v_bs_1465_, v_tag_1473_};
return _res;
}
else
{
lean_object* v_v_1474_; lean_object* v___x_1475_; lean_object* v_bs_x27_1476_; lean_object* v___y_1477_; uint8_t v___y_1478_; 
v_v_1474_ = lean_array_uget(v_bs_1465_, v_i_1464_);
v___x_1475_ = lean_unsigned_to_nat(0u);
v_bs_x27_1476_ = lean_array_uset(v_bs_1465_, v_i_1464_, v___x_1475_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2(v_v_1474_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
size_t v___x_1479_; size_t v___x_1480_; lean_object* v___x_1481_; 
v___x_1479_ = ((size_t)1ULL);
v___x_1480_ = lean_usize_add(v_i_1464_, v___x_1479_);
v___x_1481_ = lean_array_uset(v_bs_x27_1476_, v_i_1464_, v___y_1477_);
v_i_1464_ = v___x_1480_;
v_bs_1465_ = v___x_1481_;
goto _start;
}
else
{
uint8_t v_tag_1484_; 
lean_dec_ref(v_bs_x27_1476_);
v_tag_1484_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1484_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2_spec__5___boxed(lean_object* v_sz_1485_, lean_object* v_i_1486_, lean_object* v_bs_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
size_t v_sz_boxed_1494_; size_t v_i_boxed_1495_; lean_object* v_res_1496_; 
v_sz_boxed_1494_ = lean_unbox_usize(v_sz_1485_);
lean_dec(v_sz_1485_);
v_i_boxed_1495_ = lean_unbox_usize(v_i_1486_);
lean_dec(v_i_1486_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2_spec__5(v_sz_boxed_1494_, v_i_boxed_1495_, v_bs_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
v_res_1496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1496_, 0, _res.v0);
}
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
lean_dec(v___y_1488_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2___boxed(lean_object* v_x_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v_res_1504_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2(v_x_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_);
v_res_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1504_, 0, _res.v0);
}
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
return v_res_1504_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1(lean_object* v_t_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_root_1512_; lean_object* v_tail_1513_; lean_object* v_size_1514_; size_t v_shift_1515_; lean_object* v_tailOff_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1532_; 
v_root_1512_ = lean_ctor_get(v_t_1505_, 0);
v_tail_1513_ = lean_ctor_get(v_t_1505_, 1);
v_size_1514_ = lean_ctor_get(v_t_1505_, 2);
v_shift_1515_ = lean_ctor_get_usize(v_t_1505_, 4);
v_tailOff_1516_ = lean_ctor_get(v_t_1505_, 3);
v_isSharedCheck_1532_ = !lean_is_exclusive(v_t_1505_);
if (v_isSharedCheck_1532_ == 0)
{
v___x_1518_ = v_t_1505_;
v_isShared_1519_ = v_isSharedCheck_1532_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_tailOff_1516_);
lean_inc(v_size_1514_);
lean_inc(v_tail_1513_);
lean_inc(v_root_1512_);
lean_dec(v_t_1505_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1532_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___y_1520_; uint8_t v___y_1521_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__2(v_root_1512_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_);
v___y_1520_ = _res.v0;
v___y_1521_ = _res.v1;
}
if (v___y_1521_ == 0)
{
size_t v_sz_1522_; size_t v___x_1523_; lean_object* v___y_1524_; uint8_t v___y_1525_; 
v_sz_1522_ = lean_array_size(v_tail_1513_);
v___x_1523_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg(v_sz_1522_, v___x_1523_, v_tail_1513_, v___y_1506_);
v___y_1524_ = _res.v0;
v___y_1525_ = _res.v1;
}
if (v___y_1525_ == 0)
{
lean_object* v___x_1527_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 1, v___y_1524_);
lean_ctor_set(v___x_1518_, 0, v___y_1520_);
v___x_1527_ = v___x_1518_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v___y_1520_);
lean_ctor_set(v_reuseFailAlloc_1529_, 1, v___y_1524_);
lean_ctor_set(v_reuseFailAlloc_1529_, 2, v_size_1514_);
lean_ctor_set(v_reuseFailAlloc_1529_, 3, v_tailOff_1516_);
lean_ctor_set_usize(v_reuseFailAlloc_1529_, 4, v_shift_1515_);
v___x_1527_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
uint8_t v_tag_1528_; 
v_tag_1528_ = 0;
struct lean_results_1 _res = {v___x_1527_, v_tag_1528_};
return _res;
}
}
else
{
uint8_t v_tag_1530_; 
lean_dec(v___y_1520_);
lean_del_object(v___x_1518_);
lean_dec(v_tailOff_1516_);
lean_dec(v_size_1514_);
v_tag_1530_ = 1;
struct lean_results_1 _res = {v___y_1524_, v_tag_1530_};
return _res;
}
}
else
{
uint8_t v_tag_1531_; 
lean_del_object(v___x_1518_);
lean_dec(v_tailOff_1516_);
lean_dec(v_size_1514_);
lean_dec_ref(v_tail_1513_);
v_tag_1531_ = 1;
struct lean_results_1 _res = {v___y_1520_, v_tag_1531_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1___boxed(lean_object* v_t_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_){
_start:
{
lean_object* v_res_1540_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1(v_t_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
v_res_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1540_, 0, _res.v0);
}
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec_ref(v___y_1535_);
lean_dec(v___y_1534_);
return v_res_1540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_countUsesLCtx(lean_object* v_ctx_1541_, lean_object* v_targetUses_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_){
_start:
{
lean_object* v_decls_1548_; lean_object* v_fvarIdToDecl_1549_; lean_object* v_auxDeclToFullName_1550_; lean_object* v_size_1551_; lean_object* v_decls_1552_; lean_object* v___x_1553_; lean_object* v___y_1554_; uint8_t v___y_1555_; lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1570_; 
v_decls_1548_ = lean_ctor_get(v_ctx_1541_, 1);
lean_inc_ref(v_decls_1548_);
v_fvarIdToDecl_1549_ = lean_ctor_get(v_ctx_1541_, 0);
lean_inc_ref(v_fvarIdToDecl_1549_);
v_auxDeclToFullName_1550_ = lean_ctor_get(v_ctx_1541_, 2);
lean_inc(v_auxDeclToFullName_1550_);
v_size_1551_ = lean_ctor_get(v_decls_1548_, 2);
v_decls_1552_ = lean_mk_empty_array_with_capacity(v_size_1551_);
v___x_1553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1553_, 0, v_decls_1552_);
lean_ctor_set(v___x_1553_, 1, v_targetUses_1542_);
{
struct lean_results_1 _res = l_Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0(v_ctx_1541_, v___x_1553_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_);
v___y_1554_ = _res.v0;
v___y_1555_ = _res.v1;
}
v_isSharedCheck_1570_ = !lean_is_exclusive(v_ctx_1541_);
if (v_isSharedCheck_1570_ == 0)
{
lean_object* v_unused_1571_; lean_object* v_unused_1572_; lean_object* v_unused_1573_; 
v_unused_1571_ = lean_ctor_get(v_ctx_1541_, 2);
lean_dec(v_unused_1571_);
v_unused_1572_ = lean_ctor_get(v_ctx_1541_, 1);
lean_dec(v_unused_1572_);
v_unused_1573_ = lean_ctor_get(v_ctx_1541_, 0);
lean_dec(v_unused_1573_);
v___x_1557_ = v_ctx_1541_;
v_isShared_1558_ = v_isSharedCheck_1570_;
goto v_resetjp_1556_;
}
else
{
lean_dec(v_ctx_1541_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1570_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
if (v___y_1555_ == 0)
{
lean_object* v_fst_1559_; lean_object* v___x_1560_; lean_object* v___y_1561_; uint8_t v___y_1562_; 
v_fst_1559_ = lean_ctor_get(v___y_1554_, 0);
lean_inc(v_fst_1559_);
lean_dec(v___y_1554_);
v___x_1560_ = lean_st_mk_ref(v_fst_1559_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1(v_decls_1548_, v___x_1560_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_);
v___y_1561_ = _res.v0;
v___y_1562_ = _res.v1;
}
if (v___y_1562_ == 0)
{
lean_object* v___x_1563_; lean_object* v___x_1565_; 
v___x_1563_ = lean_st_ref_get(v___x_1560_);
lean_dec(v___x_1560_);
lean_dec(v___x_1563_);
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 1, v___y_1561_);
v___x_1565_ = v___x_1557_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v_fvarIdToDecl_1549_);
lean_ctor_set(v_reuseFailAlloc_1567_, 1, v___y_1561_);
lean_ctor_set(v_reuseFailAlloc_1567_, 2, v_auxDeclToFullName_1550_);
v___x_1565_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
uint8_t v_tag_1566_; 
v_tag_1566_ = 0;
struct lean_results_1 _res = {v___x_1565_, v_tag_1566_};
return _res;
}
}
else
{
uint8_t v_tag_1568_; 
lean_dec(v___x_1560_);
lean_del_object(v___x_1557_);
lean_dec(v_auxDeclToFullName_1550_);
lean_dec_ref(v_fvarIdToDecl_1549_);
v_tag_1568_ = 1;
struct lean_results_1 _res = {v___y_1561_, v_tag_1568_};
return _res;
}
}
else
{
uint8_t v_tag_1569_; 
lean_del_object(v___x_1557_);
lean_dec(v_auxDeclToFullName_1550_);
lean_dec_ref(v_fvarIdToDecl_1549_);
lean_dec_ref(v_decls_1548_);
v_tag_1569_ = 1;
struct lean_results_1 _res = {v___y_1554_, v_tag_1569_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_countUsesLCtx___boxed(lean_object* v_ctx_1574_, lean_object* v_targetUses_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_){
_start:
{
lean_object* v_res_1581_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUsesLCtx(v_ctx_1574_, v_targetUses_1575_, v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_);
v_res_1581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1581_, 0, _res.v0);
}
lean_dec(v_a_1579_);
lean_dec_ref(v_a_1578_);
lean_dec(v_a_1577_);
lean_dec_ref(v_a_1576_);
return v_res_1581_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3(size_t v_sz_1582_, size_t v_i_1583_, lean_object* v_bs_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___redArg(v_sz_1582_, v_i_1583_, v_bs_1584_, v___y_1585_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3___boxed(lean_object* v_sz_1593_, lean_object* v_i_1594_, lean_object* v_bs_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
size_t v_sz_boxed_1602_; size_t v_i_boxed_1603_; lean_object* v_res_1604_; 
v_sz_boxed_1602_ = lean_unbox_usize(v_sz_1593_);
lean_dec(v_sz_1593_);
v_i_boxed_1603_ = lean_unbox_usize(v_i_1594_);
lean_dec(v_i_1594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__1_spec__3(v_sz_boxed_1602_, v_i_boxed_1603_, v_bs_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_);
v_res_1604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1604_, 0, _res.v0);
}
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec(v___y_1598_);
lean_dec_ref(v___y_1597_);
lean_dec(v___y_1596_);
return v_res_1604_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Do_doNotDup(uint8_t v_u_1605_, lean_object* v_rhs_1606_, uint8_t v_elimTrivial_1607_){
_start:
{
uint8_t v___x_1608_; uint8_t v___x_1609_; 
v___x_1608_ = 2;
v___x_1609_ = l_Lean_Elab_Tactic_Do_instBEqUses_beq(v_u_1605_, v___x_1608_);
if (v___x_1609_ == 0)
{
return v___x_1609_;
}
else
{
if (v_elimTrivial_1607_ == 0)
{
return v___x_1609_;
}
else
{
uint8_t v___x_1610_; 
v___x_1610_ = l___private_Lean_Elab_Tactic_Do_LetElim_0__Lean_Elab_Tactic_Do_okToDup(v_rhs_1606_);
if (v___x_1610_ == 0)
{
return v___x_1609_;
}
else
{
uint8_t v___x_1611_; 
v___x_1611_ = 0;
return v___x_1611_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_doNotDup___boxed(lean_object* v_u_1612_, lean_object* v_rhs_1613_, lean_object* v_elimTrivial_1614_){
_start:
{
uint8_t v_u_boxed_1615_; uint8_t v_elimTrivial_boxed_1616_; uint8_t v_res_1617_; lean_object* v_r_1618_; 
v_u_boxed_1615_ = lean_unbox(v_u_1612_);
v_elimTrivial_boxed_1616_ = lean_unbox(v_elimTrivial_1614_);
v_res_1617_ = l_Lean_Elab_Tactic_Do_doNotDup(v_u_boxed_1615_, v_rhs_1613_, v_elimTrivial_boxed_1616_);
lean_dec_ref(v_rhs_1613_);
v_r_1618_ = lean_box(v_res_1617_);
return v_r_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0(uint8_t v_elimTrivial_1621_, lean_object* v_e_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
if (lean_ptr_tag(v_e_1622_) == 8)
{
lean_object* v_type_1629_; 
v_type_1629_ = lean_ctor_get(v_e_1622_, 1);
if (lean_ptr_tag(v_type_1629_) == 10)
{
lean_object* v_value_1630_; lean_object* v_body_1631_; lean_object* v_data_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; uint8_t v_uses_1636_; uint8_t v___x_1637_; 
v_value_1630_ = lean_ctor_get(v_e_1622_, 2);
v_body_1631_ = lean_ctor_get(v_e_1622_, 3);
v_data_1632_ = lean_ctor_get(v_type_1629_, 0);
v___x_1633_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2));
v___x_1634_ = lean_unsigned_to_nat(2u);
v___x_1635_ = l_Lean_KVMap_getNat(v_data_1632_, v___x_1633_, v___x_1634_);
v_uses_1636_ = l_Lean_Elab_Tactic_Do_Uses_fromNat(v___x_1635_);
lean_dec(v___x_1635_);
v___x_1637_ = l_Lean_Elab_Tactic_Do_doNotDup(v_uses_1636_, v_value_1630_, v_elimTrivial_1621_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; lean_object* v___x_1639_; uint8_t v_tag_1640_; 
v___x_1638_ = lean_expr_instantiate1(v_body_1631_, v_value_1630_);
v___x_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1638_);
v_tag_1640_ = 0;
struct lean_results_1 _res = {v___x_1639_, v_tag_1640_};
return _res;
}
else
{
lean_object* v___x_1641_; uint8_t v_tag_1642_; 
v___x_1641_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___closed__0));
v_tag_1642_ = 0;
struct lean_results_1 _res = {v___x_1641_, v_tag_1642_};
return _res;
}
}
else
{
lean_object* v___x_1643_; uint8_t v_tag_1644_; 
v___x_1643_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___closed__0));
v_tag_1644_ = 0;
struct lean_results_1 _res = {v___x_1643_, v_tag_1644_};
return _res;
}
}
else
{
lean_object* v___x_1645_; uint8_t v_tag_1646_; 
v___x_1645_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___closed__0));
v_tag_1646_ = 0;
struct lean_results_1 _res = {v___x_1645_, v_tag_1646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___boxed(lean_object* v_elimTrivial_1647_, lean_object* v_e_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
uint8_t v_elimTrivial_boxed_1655_; lean_object* v_res_1656_; 
v_elimTrivial_boxed_1655_ = lean_unbox(v_elimTrivial_1647_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0(v_elimTrivial_boxed_1655_, v_e_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_);
v_res_1656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1656_, 0, _res.v0);
}
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
lean_dec(v___y_1649_);
lean_dec_ref(v_e_1648_);
return v_res_1656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLetsCore___lam__1(lean_object* v_e_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v___x_1664_; uint8_t v_tag_1665_; 
v___x_1664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1664_, 0, v_e_1657_);
v_tag_1665_ = 0;
struct lean_results_1 _res = {v___x_1664_, v_tag_1665_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___lam__1___boxed(lean_object* v_e_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
lean_object* v_res_1673_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_elimLetsCore___lam__1(v_e_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_);
v_res_1673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1673_, 0, _res.v0);
}
lean_dec(v___y_1671_);
lean_dec_ref(v___y_1670_);
lean_dec(v___y_1669_);
lean_dec_ref(v___y_1668_);
lean_dec(v___y_1667_);
return v_res_1673_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__2(lean_object* v___x_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
uint8_t v_tag_1681_; 
v_tag_1681_ = 0;
struct lean_results_1 _res = {v___x_1674_, v_tag_1681_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__2___boxed(lean_object* v___x_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v_res_1689_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__2(v___x_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
v_res_1689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1689_, 0, _res.v0);
}
lean_dec(v___y_1687_);
lean_dec_ref(v___y_1686_);
lean_dec(v___y_1685_);
lean_dec_ref(v___y_1684_);
lean_dec(v___y_1683_);
return v_res_1689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___lam__0(lean_object* v_k_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v_b_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_){
_start:
{
lean_object* v___x_1699_; 
lean_inc(v___y_1697_);
lean_inc_ref(v___y_1696_);
lean_inc(v___y_1695_);
lean_inc_ref(v___y_1694_);
lean_inc(v___y_1692_);
lean_inc(v___y_1691_);
v___x_1699_ = lean_apply_8(v_k_1690_, v_b_1693_, v___y_1691_, v___y_1692_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1699_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1699_);
lean_dec_ref(v___x_1699_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed(lean_object* v_k_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v_b_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_){
_start:
{
lean_object* v_res_1709_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___lam__0(v_k_1700_, v___y_1701_, v___y_1702_, v_b_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_);
v_res_1709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1709_, 0, _res.v0);
}
lean_dec(v___y_1707_);
lean_dec_ref(v___y_1706_);
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
lean_dec(v___y_1702_);
lean_dec(v___y_1701_);
return v_res_1709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___redArg(lean_object* v_name_1710_, lean_object* v_type_1711_, lean_object* v_val_1712_, lean_object* v_k_1713_, uint8_t v_nondep_1714_, uint8_t v_kind_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
lean_object* v___f_1723_; lean_object* v___y_1724_; uint8_t v___y_1725_; 
lean_inc(v___y_1717_);
lean_inc(v___y_1716_);
v___f_1723_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1723_, 0, v_k_1713_);
lean_closure_set(v___f_1723_, 1, v___y_1716_);
lean_closure_set(v___f_1723_, 2, v___y_1717_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1710_, v_type_1711_, v_val_1712_, v___f_1723_, v_nondep_1714_, v_kind_1715_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_);
v___y_1724_ = _res.v0;
v___y_1725_ = _res.v1;
}
if (v___y_1725_ == 0)
{
struct lean_results_1 _res = {v___y_1724_, v___y_1725_};
return _res;
}
else
{
uint8_t v_tag_1726_; 
v_tag_1726_ = 1;
struct lean_results_1 _res = {v___y_1724_, v_tag_1726_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___redArg___boxed(lean_object* v_name_1727_, lean_object* v_type_1728_, lean_object* v_val_1729_, lean_object* v_k_1730_, lean_object* v_nondep_1731_, lean_object* v_kind_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_){
_start:
{
uint8_t v_nondep_boxed_1740_; uint8_t v_kind_boxed_1741_; lean_object* v_res_1742_; 
v_nondep_boxed_1740_ = lean_unbox(v_nondep_1731_);
v_kind_boxed_1741_ = lean_unbox(v_kind_1732_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___redArg(v_name_1727_, v_type_1728_, v_val_1729_, v_k_1730_, v_nondep_boxed_1740_, v_kind_boxed_1741_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_);
v_res_1742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1742_, 0, _res.v0);
}
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec(v___y_1733_);
return v_res_1742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg(lean_object* v_name_1743_, uint8_t v_bi_1744_, lean_object* v_type_1745_, lean_object* v_k_1746_, uint8_t v_kind_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_){
_start:
{
lean_object* v___f_1755_; lean_object* v___y_1756_; uint8_t v___y_1757_; 
lean_inc(v___y_1749_);
lean_inc(v___y_1748_);
v___f_1755_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1755_, 0, v_k_1746_);
lean_closure_set(v___f_1755_, 1, v___y_1748_);
lean_closure_set(v___f_1755_, 2, v___y_1749_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1743_, v_bi_1744_, v_type_1745_, v___f_1755_, v_kind_1747_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_);
v___y_1756_ = _res.v0;
v___y_1757_ = _res.v1;
}
if (v___y_1757_ == 0)
{
struct lean_results_1 _res = {v___y_1756_, v___y_1757_};
return _res;
}
else
{
uint8_t v_tag_1758_; 
v_tag_1758_ = 1;
struct lean_results_1 _res = {v___y_1756_, v_tag_1758_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg___boxed(lean_object* v_name_1759_, lean_object* v_bi_1760_, lean_object* v_type_1761_, lean_object* v_k_1762_, lean_object* v_kind_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
uint8_t v_bi_boxed_1771_; uint8_t v_kind_boxed_1772_; lean_object* v_res_1773_; 
v_bi_boxed_1771_ = lean_unbox(v_bi_1760_);
v_kind_boxed_1772_ = lean_unbox(v_kind_1763_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg(v_name_1759_, v_bi_boxed_1771_, v_type_1761_, v_k_1762_, v_kind_boxed_1772_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
v_res_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1773_, 0, _res.v0);
}
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec(v___y_1765_);
lean_dec(v___y_1764_);
return v_res_1773_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_1774_, lean_object* v_x_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
lean_object* v___x_1782_; uint8_t v_tag_1783_; 
v___x_1782_ = lean_apply_1(v_x_1775_, lean_box(0));
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1784_, lean_object* v_x_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
lean_object* v_res_1792_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__0(v_00_u03b1_1784_, v_x_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_);
v_res_1792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1792_, 0, _res.v0);
}
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec(v___y_1786_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__16___redArg(lean_object* v_a_1793_, lean_object* v_b_1794_, lean_object* v_x_1795_){
_start:
{
if (!lean_is_scalar(v_x_1795_))
{
lean_object* v_key_1796_; lean_object* v_value_1797_; lean_object* v_tail_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1810_; 
v_key_1796_ = lean_ctor_get(v_x_1795_, 0);
v_value_1797_ = lean_ctor_get(v_x_1795_, 1);
v_tail_1798_ = lean_ctor_get(v_x_1795_, 2);
v_isSharedCheck_1810_ = !lean_is_exclusive(v_x_1795_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1800_ = v_x_1795_;
v_isShared_1801_ = v_isSharedCheck_1810_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_tail_1798_);
lean_inc(v_value_1797_);
lean_inc(v_key_1796_);
lean_dec(v_x_1795_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1810_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
uint8_t v___x_1802_; 
v___x_1802_ = l_Lean_ExprStructEq_beq(v_key_1796_, v_a_1793_);
if (v___x_1802_ == 0)
{
lean_object* v___x_1803_; lean_object* v___x_1805_; 
v___x_1803_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__16___redArg(v_a_1793_, v_b_1794_, v_tail_1798_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 2, v___x_1803_);
v___x_1805_ = v___x_1800_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v_key_1796_);
lean_ctor_set(v_reuseFailAlloc_1806_, 1, v_value_1797_);
lean_ctor_set(v_reuseFailAlloc_1806_, 2, v___x_1803_);
v___x_1805_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
return v___x_1805_;
}
}
else
{
lean_object* v___x_1808_; 
lean_dec(v_value_1797_);
lean_dec(v_key_1796_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 1, v_b_1794_);
lean_ctor_set(v___x_1800_, 0, v_a_1793_);
v___x_1808_ = v___x_1800_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v_a_1793_);
lean_ctor_set(v_reuseFailAlloc_1809_, 1, v_b_1794_);
lean_ctor_set(v_reuseFailAlloc_1809_, 2, v_tail_1798_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
}
else
{
lean_dec(v_b_1794_);
lean_dec_ref(v_a_1793_);
return v_x_1795_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(lean_object* v_x_1811_, lean_object* v_x_1812_){
_start:
{
if (!lean_is_scalar(v_x_1812_))
{
lean_object* v_key_1813_; lean_object* v_value_1814_; lean_object* v_tail_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1838_; 
v_key_1813_ = lean_ctor_get(v_x_1812_, 0);
v_value_1814_ = lean_ctor_get(v_x_1812_, 1);
v_tail_1815_ = lean_ctor_get(v_x_1812_, 2);
v_isSharedCheck_1838_ = !lean_is_exclusive(v_x_1812_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1817_ = v_x_1812_;
v_isShared_1818_ = v_isSharedCheck_1838_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_tail_1815_);
lean_inc(v_value_1814_);
lean_inc(v_key_1813_);
lean_dec(v_x_1812_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1838_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1819_; uint64_t v___x_1820_; uint64_t v___x_1821_; uint64_t v___x_1822_; uint64_t v_fold_1823_; uint64_t v___x_1824_; uint64_t v___x_1825_; uint64_t v___x_1826_; size_t v___x_1827_; size_t v___x_1828_; size_t v___x_1829_; size_t v___x_1830_; size_t v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1819_ = lean_array_get_size(v_x_1811_);
v___x_1820_ = l_Lean_ExprStructEq_hash(v_key_1813_);
v___x_1821_ = 32ULL;
v___x_1822_ = lean_uint64_shift_right(v___x_1820_, v___x_1821_);
v_fold_1823_ = lean_uint64_xor(v___x_1820_, v___x_1822_);
v___x_1824_ = 16ULL;
v___x_1825_ = lean_uint64_shift_right(v_fold_1823_, v___x_1824_);
v___x_1826_ = lean_uint64_xor(v_fold_1823_, v___x_1825_);
v___x_1827_ = lean_uint64_to_usize(v___x_1826_);
v___x_1828_ = lean_usize_of_nat(v___x_1819_);
v___x_1829_ = ((size_t)1ULL);
v___x_1830_ = lean_usize_sub(v___x_1828_, v___x_1829_);
v___x_1831_ = lean_usize_land(v___x_1827_, v___x_1830_);
v___x_1832_ = lean_array_uget_borrowed(v_x_1811_, v___x_1831_);
lean_inc(v___x_1832_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 2, v___x_1832_);
v___x_1834_ = v___x_1817_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v_key_1813_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v_value_1814_);
lean_ctor_set(v_reuseFailAlloc_1837_, 2, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
lean_object* v___x_1835_; 
v___x_1835_ = lean_array_uset(v_x_1811_, v___x_1831_, v___x_1834_);
v_x_1811_ = v___x_1835_;
v_x_1812_ = v_tail_1815_;
goto _start;
}
}
}
else
{
return v_x_1811_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(lean_object* v_i_1839_, lean_object* v_source_1840_, lean_object* v_target_1841_){
_start:
{
lean_object* v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = lean_array_get_size(v_source_1840_);
v___x_1843_ = lean_nat_dec_lt(v_i_1839_, v___x_1842_);
if (v___x_1843_ == 0)
{
lean_dec_ref(v_source_1840_);
lean_dec(v_i_1839_);
return v_target_1841_;
}
else
{
lean_object* v_xs_1844_; lean_object* v_es_1845_; lean_object* v___x_1846_; lean_object* v_source_1847_; lean_object* v_target_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v_xs_1844_ = lean_ensure_exclusive_array(v_source_1840_);
v_es_1845_ = lean_array_fget_borrowed(v_xs_1844_, v_i_1839_);
v___x_1846_ = lean_box(0);
v_source_1847_ = lean_array_fset_exclusive_no_dec(v_xs_1844_, v_i_1839_, v___x_1846_);
v_target_1848_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(v_target_1841_, v_es_1845_);
v___x_1849_ = lean_unsigned_to_nat(1u);
v___x_1850_ = lean_nat_add(v_i_1839_, v___x_1849_);
lean_dec(v_i_1839_);
v_i_1839_ = v___x_1850_;
v_source_1840_ = v_source_1847_;
v_target_1841_ = v_target_1848_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15___redArg(lean_object* v_data_1852_){
_start:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v_nbuckets_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1853_ = lean_array_get_size(v_data_1852_);
v___x_1854_ = lean_unsigned_to_nat(2u);
v_nbuckets_1855_ = lean_nat_mul(v___x_1853_, v___x_1854_);
v___x_1856_ = lean_unsigned_to_nat(0u);
v___x_1857_ = lean_box(0);
v___x_1858_ = lean_mk_array(v_nbuckets_1855_, v___x_1857_);
v___x_1859_ = lean_array_propagate_mark(v_data_1852_, v___x_1858_);
v___x_1860_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(v___x_1856_, v_data_1852_, v___x_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___redArg(lean_object* v_a_1861_, lean_object* v_x_1862_){
_start:
{
if (!lean_is_scalar(v_x_1862_))
{
lean_object* v_key_1864_; lean_object* v_tail_1865_; uint8_t v___x_1866_; 
v_key_1864_ = lean_ctor_get(v_x_1862_, 0);
v_tail_1865_ = lean_ctor_get(v_x_1862_, 2);
v___x_1866_ = l_Lean_ExprStructEq_beq(v_key_1864_, v_a_1861_);
if (v___x_1866_ == 0)
{
v_x_1862_ = v_tail_1865_;
goto _start;
}
else
{
return v___x_1866_;
}
}
else
{
uint8_t v___x_1863_; 
v___x_1863_ = 0;
return v___x_1863_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___redArg___boxed(lean_object* v_a_1868_, lean_object* v_x_1869_){
_start:
{
uint8_t v_res_1870_; lean_object* v_r_1871_; 
v_res_1870_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___redArg(v_a_1868_, v_x_1869_);
lean_dec(v_x_1869_);
lean_dec_ref(v_a_1868_);
v_r_1871_ = lean_box(v_res_1870_);
return v_r_1871_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9___redArg(lean_object* v_m_1872_, lean_object* v_a_1873_, lean_object* v_b_1874_){
_start:
{
lean_object* v_size_1875_; lean_object* v_buckets_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1919_; 
v_size_1875_ = lean_ctor_get(v_m_1872_, 0);
v_buckets_1876_ = lean_ctor_get(v_m_1872_, 1);
v_isSharedCheck_1919_ = !lean_is_exclusive(v_m_1872_);
if (v_isSharedCheck_1919_ == 0)
{
v___x_1878_ = v_m_1872_;
v_isShared_1879_ = v_isSharedCheck_1919_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_buckets_1876_);
lean_inc(v_size_1875_);
lean_dec(v_m_1872_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1919_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1880_; uint64_t v___x_1881_; uint64_t v___x_1882_; uint64_t v___x_1883_; uint64_t v_fold_1884_; uint64_t v___x_1885_; uint64_t v___x_1886_; uint64_t v___x_1887_; size_t v___x_1888_; size_t v___x_1889_; size_t v___x_1890_; size_t v___x_1891_; size_t v___x_1892_; lean_object* v_bkt_1893_; uint8_t v___x_1894_; 
v___x_1880_ = lean_array_get_size(v_buckets_1876_);
v___x_1881_ = l_Lean_ExprStructEq_hash(v_a_1873_);
v___x_1882_ = 32ULL;
v___x_1883_ = lean_uint64_shift_right(v___x_1881_, v___x_1882_);
v_fold_1884_ = lean_uint64_xor(v___x_1881_, v___x_1883_);
v___x_1885_ = 16ULL;
v___x_1886_ = lean_uint64_shift_right(v_fold_1884_, v___x_1885_);
v___x_1887_ = lean_uint64_xor(v_fold_1884_, v___x_1886_);
v___x_1888_ = lean_uint64_to_usize(v___x_1887_);
v___x_1889_ = lean_usize_of_nat(v___x_1880_);
v___x_1890_ = ((size_t)1ULL);
v___x_1891_ = lean_usize_sub(v___x_1889_, v___x_1890_);
v___x_1892_ = lean_usize_land(v___x_1888_, v___x_1891_);
v_bkt_1893_ = lean_array_uget_borrowed(v_buckets_1876_, v___x_1892_);
v___x_1894_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___redArg(v_a_1873_, v_bkt_1893_);
if (v___x_1894_ == 0)
{
lean_object* v___x_1895_; lean_object* v_size_x27_1896_; lean_object* v___x_1897_; lean_object* v_buckets_x27_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; uint8_t v___x_1904_; 
v___x_1895_ = lean_unsigned_to_nat(1u);
v_size_x27_1896_ = lean_nat_add(v_size_1875_, v___x_1895_);
lean_dec(v_size_1875_);
lean_inc(v_bkt_1893_);
v___x_1897_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1897_, 0, v_a_1873_);
lean_ctor_set(v___x_1897_, 1, v_b_1874_);
lean_ctor_set(v___x_1897_, 2, v_bkt_1893_);
v_buckets_x27_1898_ = lean_array_uset(v_buckets_1876_, v___x_1892_, v___x_1897_);
v___x_1899_ = lean_unsigned_to_nat(4u);
v___x_1900_ = lean_nat_mul(v_size_x27_1896_, v___x_1899_);
v___x_1901_ = lean_unsigned_to_nat(3u);
v___x_1902_ = lean_nat_div(v___x_1900_, v___x_1901_);
lean_dec(v___x_1900_);
v___x_1903_ = lean_array_get_size(v_buckets_x27_1898_);
v___x_1904_ = lean_nat_dec_le(v___x_1902_, v___x_1903_);
lean_dec(v___x_1902_);
if (v___x_1904_ == 0)
{
lean_object* v_val_1905_; lean_object* v___x_1907_; 
v_val_1905_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15___redArg(v_buckets_x27_1898_);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v_val_1905_);
lean_ctor_set(v___x_1878_, 0, v_size_x27_1896_);
v___x_1907_ = v___x_1878_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_size_x27_1896_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_val_1905_);
v___x_1907_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
return v___x_1907_;
}
}
else
{
lean_object* v___x_1910_; 
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v_buckets_x27_1898_);
lean_ctor_set(v___x_1878_, 0, v_size_x27_1896_);
v___x_1910_ = v___x_1878_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v_size_x27_1896_);
lean_ctor_set(v_reuseFailAlloc_1911_, 1, v_buckets_x27_1898_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
else
{
lean_object* v___x_1912_; lean_object* v_buckets_x27_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1917_; 
lean_inc(v_bkt_1893_);
v___x_1912_ = lean_box(0);
v_buckets_x27_1913_ = lean_array_uset(v_buckets_1876_, v___x_1892_, v___x_1912_);
v___x_1914_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__16___redArg(v_a_1873_, v_b_1874_, v_bkt_1893_);
v___x_1915_ = lean_array_uset(v_buckets_x27_1913_, v___x_1892_, v___x_1914_);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v___x_1915_);
v___x_1917_ = v___x_1878_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_size_1875_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v___x_1915_);
v___x_1917_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
return v___x_1917_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__2(lean_object* v_a_1920_, lean_object* v_e_1921_, lean_object* v_a_1922_){
_start:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1924_ = lean_st_ref_take(v_a_1920_);
v___x_1925_ = lean_box(0);
v___x_1926_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9___redArg(v___x_1924_, v_e_1921_, v_a_1922_);
v___x_1927_ = lean_st_ref_put(v_a_1920_, v___x_1926_);
return v___x_1925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__2___boxed(lean_object* v_a_1928_, lean_object* v_e_1929_, lean_object* v_a_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__2(v_a_1928_, v_e_1929_, v_a_1930_);
lean_dec(v_a_1928_);
return v_res_1932_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1938_ = l_Lean_maxRecDepthErrorMessage;
v___x_1939_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1938_);
return v___x_1939_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1940_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__3);
v___x_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
return v___x_1941_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; 
v___x_1942_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__4);
v___x_1943_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__2));
v___x_1944_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1944_, 0, v___x_1943_);
lean_ctor_set(v___x_1944_, 1, v___x_1942_);
return v___x_1944_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg(lean_object* v_ref_1945_){
_start:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; uint8_t v_tag_1949_; 
v___x_1947_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___closed__5);
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v_ref_1945_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v___x_1948_, v_tag_1949_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg___boxed(lean_object* v_ref_1950_, lean_object* v___y_1951_){
_start:
{
lean_object* v_res_1952_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg(v_ref_1950_);
v_res_1952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1952_, 0, _res.v0);
}
return v_res_1952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___redArg(lean_object* v_x_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
lean_object* v___y_1962_; lean_object* v_toCold_1965_; lean_object* v_currRecDepth_1966_; lean_object* v_ref_1967_; uint16_t v_optionFlags_1968_; uint8_t v_suppressElabErrors_1969_; uint8_t v_checkDeprecated_1970_; uint8_t v_isRecordingDeps_1971_; lean_object* v_maxRecDepth_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v_toCold_1965_ = lean_ctor_get(v___y_1958_, 0);
v_currRecDepth_1966_ = lean_ctor_get(v___y_1958_, 1);
v_ref_1967_ = lean_ctor_get(v___y_1958_, 2);
v_optionFlags_1968_ = lean_ctor_get_uint16(v___y_1958_, sizeof(void*)*3);
v_suppressElabErrors_1969_ = lean_ctor_get_uint8(v___y_1958_, sizeof(void*)*3 + 2);
v_checkDeprecated_1970_ = lean_ctor_get_uint8(v___y_1958_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1971_ = lean_ctor_get_uint8(v___y_1958_, sizeof(void*)*3 + 4);
v_maxRecDepth_1977_ = lean_ctor_get(v_toCold_1965_, 3);
v___x_1978_ = lean_unsigned_to_nat(0u);
v___x_1979_ = lean_nat_dec_eq(v_maxRecDepth_1977_, v___x_1978_);
if (v___x_1979_ == 0)
{
uint8_t v___x_1980_; 
v___x_1980_ = lean_nat_dec_eq(v_currRecDepth_1966_, v_maxRecDepth_1977_);
if (v___x_1980_ == 0)
{
goto v___jp_1972_;
}
else
{
lean_object* v___x_1981_; 
lean_dec_ref(v_x_1953_);
lean_inc(v_ref_1967_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg(v_ref_1967_);
v___x_1981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1981_, 0, _res.v0);
}
v___y_1962_ = v___x_1981_;
goto v___jp_1961_;
}
}
else
{
goto v___jp_1972_;
}
v___jp_1961_:
{
if (lean_ptr_tag(v___y_1962_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1962_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1962_);
lean_dec_ref(v___y_1962_);
return _res;
}
else
{
lean_object* v_a_1963_; uint8_t v_tag_1964_; 
v_a_1963_ = lean_ctor_get(v___y_1962_, 0);
lean_inc(v_a_1963_);
lean_dec_ref_known(v___y_1962_, 1);
v_tag_1964_ = 1;
struct lean_results_1 _res = {v_a_1963_, v_tag_1964_};
return _res;
}
}
v___jp_1972_:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; 
v___x_1973_ = lean_unsigned_to_nat(1u);
v___x_1974_ = lean_nat_add(v_currRecDepth_1966_, v___x_1973_);
lean_inc(v_ref_1967_);
lean_inc_ref(v_toCold_1965_);
v___x_1975_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1975_, 0, v_toCold_1965_);
lean_ctor_set(v___x_1975_, 1, v___x_1974_);
lean_ctor_set(v___x_1975_, 2, v_ref_1967_);
lean_ctor_set_uint16(v___x_1975_, sizeof(void*)*3, v_optionFlags_1968_);
lean_ctor_set_uint8(v___x_1975_, sizeof(void*)*3 + 2, v_suppressElabErrors_1969_);
lean_ctor_set_uint8(v___x_1975_, sizeof(void*)*3 + 3, v_checkDeprecated_1970_);
lean_ctor_set_uint8(v___x_1975_, sizeof(void*)*3 + 4, v_isRecordingDeps_1971_);
lean_inc(v___y_1959_);
lean_inc(v___y_1957_);
lean_inc_ref(v___y_1956_);
lean_inc(v___y_1955_);
lean_inc(v___y_1954_);
v___x_1976_ = lean_apply_7(v_x_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___x_1975_, v___y_1959_, lean_box(0));
v___y_1962_ = v___x_1976_;
goto v___jp_1961_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___redArg___boxed(lean_object* v_x_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_){
_start:
{
lean_object* v_res_1990_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___redArg(v_x_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_);
v_res_1990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1990_, 0, _res.v0);
}
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec(v___y_1983_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_1991_, lean_object* v_x_1992_){
_start:
{
if (!lean_is_scalar(v_x_1992_))
{
lean_object* v_key_1994_; lean_object* v_value_1995_; lean_object* v_tail_1996_; uint8_t v___x_1997_; 
v_key_1994_ = lean_ctor_get(v_x_1992_, 0);
v_value_1995_ = lean_ctor_get(v_x_1992_, 1);
v_tail_1996_ = lean_ctor_get(v_x_1992_, 2);
v___x_1997_ = l_Lean_ExprStructEq_beq(v_key_1994_, v_a_1991_);
if (v___x_1997_ == 0)
{
v_x_1992_ = v_tail_1996_;
goto _start;
}
else
{
lean_object* v___x_1999_; 
lean_inc(v_value_1995_);
v___x_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1999_, 0, v_value_1995_);
return v___x_1999_;
}
}
else
{
lean_object* v___x_1993_; 
v___x_1993_ = lean_box(0);
return v___x_1993_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_2000_, lean_object* v_x_2001_){
_start:
{
lean_object* v_res_2002_; 
v_res_2002_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___redArg(v_a_2000_, v_x_2001_);
lean_dec(v_x_2001_);
lean_dec_ref(v_a_2000_);
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___redArg(lean_object* v_m_2003_, lean_object* v_a_2004_){
_start:
{
lean_object* v_buckets_2005_; lean_object* v___x_2006_; uint64_t v___x_2007_; uint64_t v___x_2008_; uint64_t v___x_2009_; uint64_t v_fold_2010_; uint64_t v___x_2011_; uint64_t v___x_2012_; uint64_t v___x_2013_; size_t v___x_2014_; size_t v___x_2015_; size_t v___x_2016_; size_t v___x_2017_; size_t v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v_buckets_2005_ = lean_ctor_get(v_m_2003_, 1);
v___x_2006_ = lean_array_get_size(v_buckets_2005_);
v___x_2007_ = l_Lean_ExprStructEq_hash(v_a_2004_);
v___x_2008_ = 32ULL;
v___x_2009_ = lean_uint64_shift_right(v___x_2007_, v___x_2008_);
v_fold_2010_ = lean_uint64_xor(v___x_2007_, v___x_2009_);
v___x_2011_ = 16ULL;
v___x_2012_ = lean_uint64_shift_right(v_fold_2010_, v___x_2011_);
v___x_2013_ = lean_uint64_xor(v_fold_2010_, v___x_2012_);
v___x_2014_ = lean_uint64_to_usize(v___x_2013_);
v___x_2015_ = lean_usize_of_nat(v___x_2006_);
v___x_2016_ = ((size_t)1ULL);
v___x_2017_ = lean_usize_sub(v___x_2015_, v___x_2016_);
v___x_2018_ = lean_usize_land(v___x_2014_, v___x_2017_);
v___x_2019_ = lean_array_uget_borrowed(v_buckets_2005_, v___x_2018_);
v___x_2020_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___redArg(v_a_2004_, v___x_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_2021_, lean_object* v_a_2022_){
_start:
{
lean_object* v_res_2023_; 
v_res_2023_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___redArg(v_m_2021_, v_a_2022_);
lean_dec_ref(v_a_2022_);
lean_dec_ref(v_m_2021_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___lam__0___boxed(lean_object* v_fvars_2024_, lean_object* v_pre_2025_, lean_object* v_post_2026_, lean_object* v_usedLetOnly_2027_, lean_object* v_skipConstInApp_2028_, lean_object* v_skipInstances_2029_, lean_object* v_body_2030_, lean_object* v_x_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
uint8_t v_usedLetOnly_boxed_2039_; uint8_t v_skipConstInApp_boxed_2040_; uint8_t v_skipInstances_boxed_2041_; lean_object* v_res_2042_; 
v_usedLetOnly_boxed_2039_ = lean_unbox(v_usedLetOnly_2027_);
v_skipConstInApp_boxed_2040_ = lean_unbox(v_skipConstInApp_2028_);
v_skipInstances_boxed_2041_ = lean_unbox(v_skipInstances_2029_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___lam__0(v_fvars_2024_, v_pre_2025_, v_post_2026_, v_usedLetOnly_boxed_2039_, v_skipConstInApp_boxed_2040_, v_skipInstances_boxed_2041_, v_body_2030_, v_x_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
v_res_2042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2042_, 0, _res.v0);
}
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
lean_dec(v___y_2032_);
return v_res_2042_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__2(lean_object* v_pre_2044_, lean_object* v_post_2045_, uint8_t v_usedLetOnly_2046_, uint8_t v_skipConstInApp_2047_, uint8_t v_skipInstances_2048_, size_t v_sz_2049_, size_t v_i_2050_, lean_object* v_bs_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_){
_start:
{
uint8_t v___x_2059_; 
v___x_2059_ = lean_usize_dec_lt(v_i_2050_, v_sz_2049_);
if (v___x_2059_ == 0)
{
uint8_t v_tag_2060_; 
lean_dec_ref(v_post_2045_);
lean_dec_ref(v_pre_2044_);
v_tag_2060_ = 0;
struct lean_results_1 _res = {v_bs_2051_, v_tag_2060_};
return _res;
}
else
{
lean_object* v_v_2061_; lean_object* v___x_2062_; lean_object* v_bs_x27_2063_; lean_object* v___y_2064_; uint8_t v___y_2065_; 
v_v_2061_ = lean_array_uget(v_bs_2051_, v_i_2050_);
v___x_2062_ = lean_unsigned_to_nat(0u);
v_bs_x27_2063_ = lean_array_uset(v_bs_2051_, v_i_2050_, v___x_2062_);
lean_inc_ref(v_post_2045_);
lean_inc_ref(v_pre_2044_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2044_, v_post_2045_, v_usedLetOnly_2046_, v_skipConstInApp_2047_, v_skipInstances_2048_, v_v_2061_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
if (v___y_2065_ == 0)
{
size_t v___x_2066_; size_t v___x_2067_; lean_object* v___x_2068_; 
v___x_2066_ = ((size_t)1ULL);
v___x_2067_ = lean_usize_add(v_i_2050_, v___x_2066_);
v___x_2068_ = lean_array_uset(v_bs_x27_2063_, v_i_2050_, v___y_2064_);
v_i_2050_ = v___x_2067_;
v_bs_2051_ = v___x_2068_;
goto _start;
}
else
{
uint8_t v_tag_2071_; 
lean_dec_ref(v_bs_x27_2063_);
lean_dec_ref(v_post_2045_);
lean_dec_ref(v_pre_2044_);
v_tag_2071_ = 1;
struct lean_results_1 _res = {v___y_2064_, v_tag_2071_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(lean_object* v_pre_2072_, lean_object* v_post_2073_, uint8_t v_usedLetOnly_2074_, uint8_t v_skipConstInApp_2075_, uint8_t v_skipInstances_2076_, lean_object* v_e_2077_, lean_object* v_a_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v___x_2085_; 
lean_inc_ref(v_post_2073_);
lean_inc(v___y_2083_);
lean_inc_ref(v___y_2082_);
lean_inc(v___y_2081_);
lean_inc_ref(v___y_2080_);
lean_inc(v___y_2079_);
lean_inc_ref(v_e_2077_);
v___x_2085_ = lean_apply_7(v_post_2073_, v_e_2077_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, lean_box(0));
if (lean_ptr_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_a_2086_);
lean_dec_ref_known(v___x_2085_, 1);
switch(lean_obj_tag(v_a_2086_))
{
case 0:
{
lean_object* v_e_2087_; uint8_t v_tag_2088_; 
lean_dec_ref(v_e_2077_);
lean_dec_ref(v_post_2073_);
lean_dec_ref(v_pre_2072_);
v_e_2087_ = lean_ctor_get(v_a_2086_, 0);
lean_inc_ref(v_e_2087_);
lean_dec_ref_known(v_a_2086_, 1);
v_tag_2088_ = 0;
struct lean_results_1 _res = {v_e_2087_, v_tag_2088_};
return _res;
}
case 1:
{
lean_object* v_e_2089_; 
lean_dec_ref(v_e_2077_);
v_e_2089_ = lean_ctor_get(v_a_2086_, 0);
lean_inc_ref(v_e_2089_);
lean_dec_ref_known(v_a_2086_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2072_, v_post_2073_, v_usedLetOnly_2074_, v_skipConstInApp_2075_, v_skipInstances_2076_, v_e_2089_, v_a_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
}
case 2:
{
lean_object* v_e_x3f_2092_; 
lean_dec_ref(v_post_2073_);
lean_dec_ref(v_pre_2072_);
v_e_x3f_2092_ = lean_ctor_get(v_a_2086_, 0);
lean_inc(v_e_x3f_2092_);
lean_dec_ref_known(v_a_2086_, 1);
if (!lean_is_scalar(v_e_x3f_2092_))
{
lean_object* v_val_2094_; uint8_t v_tag_2095_; 
lean_dec_ref(v_e_2077_);
v_val_2094_ = lean_ctor_get(v_e_x3f_2092_, 0);
lean_inc(v_val_2094_);
lean_dec_ref_known(v_e_x3f_2092_, 1);
v_tag_2095_ = 0;
struct lean_results_1 _res = {v_val_2094_, v_tag_2095_};
return _res;
}
else
{
uint8_t v_tag_2093_; 
v_tag_2093_ = 0;
struct lean_results_1 _res = {v_e_2077_, v_tag_2093_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_2096_; uint8_t v_tag_2097_; 
lean_dec_ref(v_e_2077_);
lean_dec_ref(v_post_2073_);
lean_dec_ref(v_pre_2072_);
v_a_2096_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_a_2096_);
lean_dec_ref_known(v___x_2085_, 1);
v_tag_2097_ = 1;
struct lean_results_1 _res = {v_a_2096_, v_tag_2097_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__0(lean_object* v_pre_2098_, lean_object* v_post_2099_, uint8_t v_usedLetOnly_2100_, uint8_t v_skipConstInApp_2101_, uint8_t v_skipInstances_2102_, lean_object* v___x_2103_, lean_object* v___y_2104_, lean_object* v_b_2105_, lean_object* v_a_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_){
_start:
{
lean_object* v___y_2113_; uint8_t v___y_2114_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2098_, v_post_2099_, v_usedLetOnly_2100_, v_skipConstInApp_2101_, v_skipInstances_2102_, v___x_2103_, v___y_2104_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
if (v___y_2114_ == 0)
{
lean_object* v___x_2115_; lean_object* v___x_2116_; uint8_t v_tag_2117_; 
v___x_2115_ = lean_array_fset(v_b_2105_, v_a_2106_, v___y_2113_);
v___x_2116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2115_);
v_tag_2117_ = 0;
struct lean_results_1 _res = {v___x_2116_, v_tag_2117_};
return _res;
}
else
{
uint8_t v_tag_2118_; 
lean_dec_ref(v_b_2105_);
v_tag_2118_ = 1;
struct lean_results_1 _res = {v___y_2113_, v_tag_2118_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__0___boxed(lean_object* v_pre_2119_, lean_object* v_post_2120_, lean_object* v_usedLetOnly_2121_, lean_object* v_skipConstInApp_2122_, lean_object* v_skipInstances_2123_, lean_object* v___x_2124_, lean_object* v___y_2125_, lean_object* v_b_2126_, lean_object* v_a_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_){
_start:
{
uint8_t v_usedLetOnly_boxed_2134_; uint8_t v_skipConstInApp_boxed_2135_; uint8_t v_skipInstances_boxed_2136_; lean_object* v_res_2137_; 
v_usedLetOnly_boxed_2134_ = lean_unbox(v_usedLetOnly_2121_);
v_skipConstInApp_boxed_2135_ = lean_unbox(v_skipConstInApp_2122_);
v_skipInstances_boxed_2136_ = lean_unbox(v_skipInstances_2123_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__0(v_pre_2119_, v_post_2120_, v_usedLetOnly_boxed_2134_, v_skipConstInApp_boxed_2135_, v_skipInstances_boxed_2136_, v___x_2124_, v___y_2125_, v_b_2126_, v_a_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
v_res_2137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2137_, 0, _res.v0);
}
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec(v_a_2127_);
lean_dec(v___y_2125_);
return v_res_2137_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg(lean_object* v_upperBound_2138_, lean_object* v___x_2139_, lean_object* v_pre_2140_, lean_object* v_post_2141_, uint8_t v_usedLetOnly_2142_, uint8_t v_skipConstInApp_2143_, uint8_t v_skipInstances_2144_, lean_object* v_a_2145_, lean_object* v_b_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
lean_object* v___y_2155_; uint8_t v___x_2167_; 
v___x_2167_ = lean_nat_dec_lt(v_a_2145_, v_upperBound_2138_);
if (v___x_2167_ == 0)
{
uint8_t v_tag_2168_; 
lean_dec(v_a_2145_);
lean_dec_ref(v_post_2141_);
lean_dec_ref(v_pre_2140_);
v_tag_2168_ = 0;
struct lean_results_1 _res = {v_b_2146_, v_tag_2168_};
return _res;
}
else
{
lean_object* v___x_2169_; lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2169_ = lean_array_fget_borrowed(v_b_2146_, v_a_2145_);
v___x_2170_ = lean_array_get_size(v___x_2139_);
v___x_2171_ = lean_nat_dec_lt(v_a_2145_, v___x_2170_);
if (v___x_2171_ == 0)
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___f_2175_; 
lean_inc(v___x_2169_);
v___x_2172_ = lean_box(v_usedLetOnly_2142_);
v___x_2173_ = lean_box(v_skipConstInApp_2143_);
v___x_2174_ = lean_box(v_skipInstances_2144_);
lean_inc(v_a_2145_);
lean_inc(v___y_2147_);
lean_inc_ref(v_post_2141_);
lean_inc_ref(v_pre_2140_);
v___f_2175_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__0___boxed), 15, 9);
lean_closure_set(v___f_2175_, 0, v_pre_2140_);
lean_closure_set(v___f_2175_, 1, v_post_2141_);
lean_closure_set(v___f_2175_, 2, v___x_2172_);
lean_closure_set(v___f_2175_, 3, v___x_2173_);
lean_closure_set(v___f_2175_, 4, v___x_2174_);
lean_closure_set(v___f_2175_, 5, v___x_2169_);
lean_closure_set(v___f_2175_, 6, v___y_2147_);
lean_closure_set(v___f_2175_, 7, v_b_2146_);
lean_closure_set(v___f_2175_, 8, v_a_2145_);
v___y_2155_ = v___f_2175_;
goto v___jp_2154_;
}
else
{
lean_object* v___x_2176_; uint8_t v_isInstance_2177_; 
v___x_2176_ = lean_array_fget_borrowed(v___x_2139_, v_a_2145_);
v_isInstance_2177_ = lean_ctor_get_uint8(v___x_2176_, sizeof(void*)*1 + 4);
if (v_isInstance_2177_ == 0)
{
lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___f_2181_; 
lean_inc(v___x_2169_);
v___x_2178_ = lean_box(v_usedLetOnly_2142_);
v___x_2179_ = lean_box(v_skipConstInApp_2143_);
v___x_2180_ = lean_box(v_skipInstances_2144_);
lean_inc(v_a_2145_);
lean_inc(v___y_2147_);
lean_inc_ref(v_post_2141_);
lean_inc_ref(v_pre_2140_);
v___f_2181_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__0___boxed), 15, 9);
lean_closure_set(v___f_2181_, 0, v_pre_2140_);
lean_closure_set(v___f_2181_, 1, v_post_2141_);
lean_closure_set(v___f_2181_, 2, v___x_2178_);
lean_closure_set(v___f_2181_, 3, v___x_2179_);
lean_closure_set(v___f_2181_, 4, v___x_2180_);
lean_closure_set(v___f_2181_, 5, v___x_2169_);
lean_closure_set(v___f_2181_, 6, v___y_2147_);
lean_closure_set(v___f_2181_, 7, v_b_2146_);
lean_closure_set(v___f_2181_, 8, v_a_2145_);
v___y_2155_ = v___f_2181_;
goto v___jp_2154_;
}
else
{
lean_object* v___x_2182_; lean_object* v___f_2183_; 
v___x_2182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2182_, 0, v_b_2146_);
v___f_2183_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___lam__2___boxed), 7, 1);
lean_closure_set(v___f_2183_, 0, v___x_2182_);
v___y_2155_ = v___f_2183_;
goto v___jp_2154_;
}
}
}
v___jp_2154_:
{
lean_object* v___x_2156_; 
lean_inc(v___y_2152_);
lean_inc_ref(v___y_2151_);
lean_inc(v___y_2150_);
lean_inc_ref(v___y_2149_);
lean_inc(v___y_2148_);
v___x_2156_ = lean_apply_6(v___y_2155_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, lean_box(0));
if (lean_ptr_tag(v___x_2156_) == 0)
{
lean_object* v_a_2157_; 
v_a_2157_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_a_2157_);
lean_dec_ref_known(v___x_2156_, 1);
if (lean_obj_tag(v_a_2157_) == 0)
{
lean_object* v_a_2158_; uint8_t v_tag_2159_; 
lean_dec(v_a_2145_);
lean_dec_ref(v_post_2141_);
lean_dec_ref(v_pre_2140_);
v_a_2158_ = lean_ctor_get(v_a_2157_, 0);
lean_inc(v_a_2158_);
lean_dec_ref_known(v_a_2157_, 1);
v_tag_2159_ = 0;
struct lean_results_1 _res = {v_a_2158_, v_tag_2159_};
return _res;
}
else
{
lean_object* v_a_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; 
v_a_2160_ = lean_ctor_get(v_a_2157_, 0);
lean_inc(v_a_2160_);
lean_dec_ref_known(v_a_2157_, 1);
v___x_2161_ = lean_unsigned_to_nat(1u);
v___x_2162_ = lean_nat_add(v_a_2145_, v___x_2161_);
lean_dec(v_a_2145_);
v_a_2145_ = v___x_2162_;
v_b_2146_ = v_a_2160_;
goto _start;
}
}
else
{
lean_object* v_a_2165_; uint8_t v_tag_2166_; 
lean_dec(v_a_2145_);
lean_dec_ref(v_post_2141_);
lean_dec_ref(v_pre_2140_);
v_a_2165_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_a_2165_);
lean_dec_ref_known(v___x_2156_, 1);
v_tag_2166_ = 1;
struct lean_results_1 _res = {v_a_2165_, v_tag_2166_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___lam__0(lean_object* v_fvars_2186_, lean_object* v_pre_2187_, lean_object* v_post_2188_, uint8_t v_usedLetOnly_2189_, uint8_t v_skipConstInApp_2190_, uint8_t v_skipInstances_2191_, lean_object* v_body_2192_, lean_object* v_x_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v___x_2201_; 
v___x_2201_ = lean_array_push(v_fvars_2186_, v_x_2193_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6(v_pre_2187_, v_post_2188_, v_usedLetOnly_2189_, v_skipConstInApp_2190_, v_skipInstances_2191_, v___x_2201_, v_body_2192_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___lam__0___boxed(lean_object* v_fvars_2204_, lean_object* v_pre_2205_, lean_object* v_post_2206_, lean_object* v_usedLetOnly_2207_, lean_object* v_skipConstInApp_2208_, lean_object* v_skipInstances_2209_, lean_object* v_body_2210_, lean_object* v_x_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_){
_start:
{
uint8_t v_usedLetOnly_boxed_2219_; uint8_t v_skipConstInApp_boxed_2220_; uint8_t v_skipInstances_boxed_2221_; lean_object* v_res_2222_; 
v_usedLetOnly_boxed_2219_ = lean_unbox(v_usedLetOnly_2207_);
v_skipConstInApp_boxed_2220_ = lean_unbox(v_skipConstInApp_2208_);
v_skipInstances_boxed_2221_ = lean_unbox(v_skipInstances_2209_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___lam__0(v_fvars_2204_, v_pre_2205_, v_post_2206_, v_usedLetOnly_boxed_2219_, v_skipConstInApp_boxed_2220_, v_skipInstances_boxed_2221_, v_body_2210_, v_x_2211_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_);
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
lean_dec(v___y_2217_);
lean_dec_ref(v___y_2216_);
lean_dec(v___y_2215_);
lean_dec_ref(v___y_2214_);
lean_dec(v___y_2213_);
lean_dec(v___y_2212_);
return v_res_2222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6(lean_object* v_pre_2223_, lean_object* v_post_2224_, uint8_t v_usedLetOnly_2225_, uint8_t v_skipConstInApp_2226_, uint8_t v_skipInstances_2227_, lean_object* v_fvars_2228_, lean_object* v_e_2229_, lean_object* v_a_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
if (lean_ptr_tag(v_e_2229_) == 6)
{
lean_object* v_binderName_2237_; lean_object* v_binderType_2238_; lean_object* v_body_2239_; uint8_t v_binderInfo_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___f_2244_; lean_object* v___x_2245_; lean_object* v___y_2246_; uint8_t v___y_2247_; 
v_binderName_2237_ = lean_ctor_get(v_e_2229_, 0);
lean_inc(v_binderName_2237_);
v_binderType_2238_ = lean_ctor_get(v_e_2229_, 1);
lean_inc_ref(v_binderType_2238_);
v_body_2239_ = lean_ctor_get(v_e_2229_, 2);
lean_inc_ref(v_body_2239_);
v_binderInfo_2240_ = lean_ctor_get_uint8(v_e_2229_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2229_, 3);
v___x_2241_ = lean_box(v_usedLetOnly_2225_);
v___x_2242_ = lean_box(v_skipConstInApp_2226_);
v___x_2243_ = lean_box(v_skipInstances_2227_);
lean_inc_ref(v_post_2224_);
lean_inc_ref(v_pre_2223_);
lean_inc_ref(v_fvars_2228_);
v___f_2244_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___lam__0___boxed), 15, 7);
lean_closure_set(v___f_2244_, 0, v_fvars_2228_);
lean_closure_set(v___f_2244_, 1, v_pre_2223_);
lean_closure_set(v___f_2244_, 2, v_post_2224_);
lean_closure_set(v___f_2244_, 3, v___x_2241_);
lean_closure_set(v___f_2244_, 4, v___x_2242_);
lean_closure_set(v___f_2244_, 5, v___x_2243_);
lean_closure_set(v___f_2244_, 6, v_body_2239_);
v___x_2245_ = lean_expr_instantiate_rev(v_binderType_2238_, v_fvars_2228_);
lean_dec_ref(v_fvars_2228_);
lean_dec_ref(v_binderType_2238_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2223_, v_post_2224_, v_usedLetOnly_2225_, v_skipConstInApp_2226_, v_skipInstances_2227_, v___x_2245_, v_a_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
v___y_2246_ = _res.v0;
v___y_2247_ = _res.v1;
}
if (v___y_2247_ == 0)
{
uint8_t v___x_2248_; 
v___x_2248_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg(v_binderName_2237_, v_binderInfo_2240_, v___y_2246_, v___f_2244_, v___x_2248_, v_a_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
}
else
{
lean_dec_ref(v___f_2244_);
lean_dec(v_binderName_2237_);
struct lean_results_1 _res = {v___y_2246_, v___y_2247_};
return _res;
}
}
else
{
lean_object* v___x_2251_; lean_object* v___y_2252_; uint8_t v___y_2253_; 
v___x_2251_ = lean_expr_instantiate_rev(v_e_2229_, v_fvars_2228_);
lean_dec_ref(v_e_2229_);
lean_inc_ref(v_post_2224_);
lean_inc_ref(v_pre_2223_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2223_, v_post_2224_, v_usedLetOnly_2225_, v_skipConstInApp_2226_, v_skipInstances_2227_, v___x_2251_, v_a_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
v___y_2252_ = _res.v0;
v___y_2253_ = _res.v1;
}
if (v___y_2253_ == 0)
{
uint8_t v___x_2254_; uint8_t v___x_2255_; uint8_t v___x_2256_; lean_object* v___y_2257_; uint8_t v___y_2258_; 
v___x_2254_ = 0;
v___x_2255_ = 1;
v___x_2256_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_2228_, v___y_2252_, v___x_2254_, v_usedLetOnly_2225_, v___x_2254_, v___x_2255_, v___x_2256_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
v___y_2257_ = _res.v0;
v___y_2258_ = _res.v1;
}
lean_dec_ref(v_fvars_2228_);
if (v___y_2258_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2223_, v_post_2224_, v_usedLetOnly_2225_, v_skipConstInApp_2226_, v_skipInstances_2227_, v___y_2257_, v_a_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
}
else
{
lean_dec_ref(v_post_2224_);
lean_dec_ref(v_pre_2223_);
struct lean_results_1 _res = {v___y_2257_, v___y_2258_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2228_);
lean_dec_ref(v_post_2224_);
lean_dec_ref(v_pre_2223_);
struct lean_results_1 _res = {v___y_2252_, v___y_2253_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___lam__0(lean_object* v_fvars_2261_, lean_object* v_pre_2262_, lean_object* v_post_2263_, uint8_t v_usedLetOnly_2264_, uint8_t v_skipConstInApp_2265_, uint8_t v_skipInstances_2266_, lean_object* v_body_2267_, lean_object* v_x_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_){
_start:
{
lean_object* v___x_2276_; 
v___x_2276_ = lean_array_push(v_fvars_2261_, v_x_2268_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7(v_pre_2262_, v_post_2263_, v_usedLetOnly_2264_, v_skipConstInApp_2265_, v_skipInstances_2266_, v___x_2276_, v_body_2267_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___lam__0___boxed(lean_object* v_fvars_2279_, lean_object* v_pre_2280_, lean_object* v_post_2281_, lean_object* v_usedLetOnly_2282_, lean_object* v_skipConstInApp_2283_, lean_object* v_skipInstances_2284_, lean_object* v_body_2285_, lean_object* v_x_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
uint8_t v_usedLetOnly_boxed_2294_; uint8_t v_skipConstInApp_boxed_2295_; uint8_t v_skipInstances_boxed_2296_; lean_object* v_res_2297_; 
v_usedLetOnly_boxed_2294_ = lean_unbox(v_usedLetOnly_2282_);
v_skipConstInApp_boxed_2295_ = lean_unbox(v_skipConstInApp_2283_);
v_skipInstances_boxed_2296_ = lean_unbox(v_skipInstances_2284_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___lam__0(v_fvars_2279_, v_pre_2280_, v_post_2281_, v_usedLetOnly_boxed_2294_, v_skipConstInApp_boxed_2295_, v_skipInstances_boxed_2296_, v_body_2285_, v_x_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_);
v_res_2297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2297_, 0, _res.v0);
}
lean_dec(v___y_2292_);
lean_dec_ref(v___y_2291_);
lean_dec(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec(v___y_2288_);
lean_dec(v___y_2287_);
return v_res_2297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7(lean_object* v_pre_2298_, lean_object* v_post_2299_, uint8_t v_usedLetOnly_2300_, uint8_t v_skipConstInApp_2301_, uint8_t v_skipInstances_2302_, lean_object* v_fvars_2303_, lean_object* v_e_2304_, lean_object* v_a_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
if (lean_ptr_tag(v_e_2304_) == 8)
{
lean_object* v_declName_2312_; lean_object* v_type_2313_; lean_object* v_value_2314_; lean_object* v_body_2315_; uint8_t v_nondep_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___f_2320_; lean_object* v___x_2321_; lean_object* v___y_2322_; uint8_t v___y_2323_; 
v_declName_2312_ = lean_ctor_get(v_e_2304_, 0);
lean_inc(v_declName_2312_);
v_type_2313_ = lean_ctor_get(v_e_2304_, 1);
lean_inc_ref(v_type_2313_);
v_value_2314_ = lean_ctor_get(v_e_2304_, 2);
lean_inc_ref(v_value_2314_);
v_body_2315_ = lean_ctor_get(v_e_2304_, 3);
lean_inc_ref(v_body_2315_);
v_nondep_2316_ = lean_ctor_get_uint8(v_e_2304_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2304_, 4);
v___x_2317_ = lean_box(v_usedLetOnly_2300_);
v___x_2318_ = lean_box(v_skipConstInApp_2301_);
v___x_2319_ = lean_box(v_skipInstances_2302_);
lean_inc_ref_n(v_post_2299_, 2);
lean_inc_ref_n(v_pre_2298_, 2);
lean_inc_ref(v_fvars_2303_);
v___f_2320_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___lam__0___boxed), 15, 7);
lean_closure_set(v___f_2320_, 0, v_fvars_2303_);
lean_closure_set(v___f_2320_, 1, v_pre_2298_);
lean_closure_set(v___f_2320_, 2, v_post_2299_);
lean_closure_set(v___f_2320_, 3, v___x_2317_);
lean_closure_set(v___f_2320_, 4, v___x_2318_);
lean_closure_set(v___f_2320_, 5, v___x_2319_);
lean_closure_set(v___f_2320_, 6, v_body_2315_);
v___x_2321_ = lean_expr_instantiate_rev(v_type_2313_, v_fvars_2303_);
lean_dec_ref(v_type_2313_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2298_, v_post_2299_, v_usedLetOnly_2300_, v_skipConstInApp_2301_, v_skipInstances_2302_, v___x_2321_, v_a_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2322_ = _res.v0;
v___y_2323_ = _res.v1;
}
if (v___y_2323_ == 0)
{
lean_object* v___x_2324_; lean_object* v___y_2325_; uint8_t v___y_2326_; 
v___x_2324_ = lean_expr_instantiate_rev(v_value_2314_, v_fvars_2303_);
lean_dec_ref(v_fvars_2303_);
lean_dec_ref(v_value_2314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2298_, v_post_2299_, v_usedLetOnly_2300_, v_skipConstInApp_2301_, v_skipInstances_2302_, v___x_2324_, v_a_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2325_ = _res.v0;
v___y_2326_ = _res.v1;
}
if (v___y_2326_ == 0)
{
uint8_t v___x_2327_; 
v___x_2327_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___redArg(v_declName_2312_, v___y_2322_, v___y_2325_, v___f_2320_, v_nondep_2316_, v___x_2327_, v_a_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
}
else
{
lean_dec(v___y_2322_);
lean_dec_ref(v___f_2320_);
lean_dec(v_declName_2312_);
struct lean_results_1 _res = {v___y_2325_, v___y_2326_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2320_);
lean_dec_ref(v_value_2314_);
lean_dec(v_declName_2312_);
lean_dec_ref(v_fvars_2303_);
lean_dec_ref(v_post_2299_);
lean_dec_ref(v_pre_2298_);
struct lean_results_1 _res = {v___y_2322_, v___y_2323_};
return _res;
}
}
else
{
lean_object* v___x_2330_; lean_object* v___y_2331_; uint8_t v___y_2332_; 
v___x_2330_ = lean_expr_instantiate_rev(v_e_2304_, v_fvars_2303_);
lean_dec_ref(v_e_2304_);
lean_inc_ref(v_post_2299_);
lean_inc_ref(v_pre_2298_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2298_, v_post_2299_, v_usedLetOnly_2300_, v_skipConstInApp_2301_, v_skipInstances_2302_, v___x_2330_, v_a_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2331_ = _res.v0;
v___y_2332_ = _res.v1;
}
if (v___y_2332_ == 0)
{
uint8_t v___x_2333_; uint8_t v___x_2334_; lean_object* v___y_2335_; uint8_t v___y_2336_; 
v___x_2333_ = 0;
v___x_2334_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_2303_, v___y_2331_, v_usedLetOnly_2300_, v___x_2333_, v___x_2334_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2335_ = _res.v0;
v___y_2336_ = _res.v1;
}
lean_dec_ref(v_fvars_2303_);
if (v___y_2336_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2298_, v_post_2299_, v_usedLetOnly_2300_, v_skipConstInApp_2301_, v_skipInstances_2302_, v___y_2335_, v_a_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
}
else
{
lean_dec_ref(v_post_2299_);
lean_dec_ref(v_pre_2298_);
struct lean_results_1 _res = {v___y_2335_, v___y_2336_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2303_);
lean_dec_ref(v_post_2299_);
lean_dec_ref(v_pre_2298_);
struct lean_results_1 _res = {v___y_2331_, v___y_2332_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1(uint8_t v_skipInstances_2339_, lean_object* v_pre_2340_, lean_object* v_post_2341_, uint8_t v_usedLetOnly_2342_, uint8_t v_skipConstInApp_2343_, lean_object* v___x_2344_, lean_object* v_e_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_){
_start:
{
lean_object* v___y_2354_; lean_object* v_f_2355_; lean_object* v___y_2356_; lean_object* v___y_2377_; uint8_t v___y_2378_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_2344_, v___y_2350_, v___y_2351_);
v___y_2377_ = _res.v0;
v___y_2378_ = _res.v1;
}
if (v___y_2378_ == 0)
{
lean_object* v___x_2379_; 
lean_dec(v___y_2377_);
lean_inc_ref(v_pre_2340_);
lean_inc(v___y_2351_);
lean_inc_ref(v___y_2350_);
lean_inc(v___y_2349_);
lean_inc_ref(v___y_2348_);
lean_inc(v___y_2347_);
lean_inc_ref(v_e_2345_);
v___x_2379_ = lean_apply_7(v_pre_2340_, v_e_2345_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, lean_box(0));
if (lean_ptr_tag(v___x_2379_) == 0)
{
lean_object* v_a_2380_; lean_object* v___y_2382_; lean_object* v___y_2383_; lean_object* v___y_2384_; lean_object* v_f_2388_; lean_object* v_args_2389_; lean_object* v___y_2390_; lean_object* v___y_2393_; 
v_a_2380_ = lean_ctor_get(v___x_2379_, 0);
lean_inc(v_a_2380_);
lean_dec_ref_known(v___x_2379_, 1);
switch(lean_obj_tag(v_a_2380_))
{
case 0:
{
lean_object* v_e_2435_; uint8_t v_tag_2436_; 
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_e_2435_ = lean_ctor_get(v_a_2380_, 0);
lean_inc_ref(v_e_2435_);
lean_dec_ref_known(v_a_2380_, 1);
v_tag_2436_ = 0;
struct lean_results_1 _res = {v_e_2435_, v_tag_2436_};
return _res;
}
case 1:
{
lean_object* v_e_2437_; 
lean_dec_ref(v_e_2345_);
v_e_2437_ = lean_ctor_get(v_a_2380_, 0);
lean_inc_ref(v_e_2437_);
lean_dec_ref_known(v_a_2380_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v_e_2437_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
case 2:
{
lean_object* v_e_x3f_2440_; 
v_e_x3f_2440_ = lean_ctor_get(v_a_2380_, 0);
lean_inc(v_e_x3f_2440_);
lean_dec_ref_known(v_a_2380_, 1);
if (!lean_is_scalar(v_e_x3f_2440_))
{
lean_object* v_val_2441_; 
lean_dec_ref(v_e_2345_);
v_val_2441_ = lean_ctor_get(v_e_x3f_2440_, 0);
lean_inc(v_val_2441_);
lean_dec_ref_known(v_e_x3f_2440_, 1);
v___y_2393_ = v_val_2441_;
goto v___jp_2392_;
}
else
{
v___y_2393_ = v_e_2345_;
goto v___jp_2392_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2381_:
{
lean_object* v___y_2385_; uint8_t v___y_2386_; 
lean_inc_ref(v_post_2341_);
lean_inc_ref(v_pre_2340_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___y_2382_, v___y_2383_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
if (v___y_2386_ == 0)
{
v___y_2354_ = v___y_2384_;
v_f_2355_ = v___y_2385_;
v___y_2356_ = v___y_2383_;
goto v___jp_2353_;
}
else
{
lean_dec_ref(v___y_2384_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
struct lean_results_1 _res = {v___y_2385_, v___y_2386_};
return _res;
}
}
v___jp_2387_:
{
if (v_skipConstInApp_2343_ == 0)
{
v___y_2382_ = v_f_2388_;
v___y_2383_ = v___y_2390_;
v___y_2384_ = v_args_2389_;
goto v___jp_2381_;
}
else
{
uint8_t v___x_2391_; 
v___x_2391_ = l_Lean_Expr_isConst(v_f_2388_);
if (v___x_2391_ == 0)
{
v___y_2382_ = v_f_2388_;
v___y_2383_ = v___y_2390_;
v___y_2384_ = v_args_2389_;
goto v___jp_2381_;
}
else
{
v___y_2354_ = v_args_2389_;
v_f_2355_ = v_f_2388_;
v___y_2356_ = v___y_2390_;
goto v___jp_2353_;
}
}
}
v___jp_2392_:
{
switch(lean_ptr_tag(v___y_2393_))
{
case 7:
{
lean_object* v___x_2394_; 
v___x_2394_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2394_, v___y_2393_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
case 6:
{
lean_object* v___x_2397_; 
v___x_2397_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2397_, v___y_2393_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
case 8:
{
lean_object* v___x_2400_; 
v___x_2400_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2400_, v___y_2393_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
case 5:
{
lean_object* v___x_2403_; uint8_t v___x_2404_; 
v___x_2403_ = l_Lean_Expr_getAppFn(v___y_2393_);
v___x_2404_ = l_Lean_Expr_isApp(v___y_2393_);
if (v___x_2404_ == 0)
{
lean_object* v___x_2405_; 
lean_dec_ref_known(v___y_2393_, 2);
v___x_2405_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___closed__0));
v_f_2388_ = v___x_2403_;
v_args_2389_ = v___x_2405_;
v___y_2390_ = v___y_2346_;
goto v___jp_2387_;
}
else
{
lean_object* v___x_2406_; lean_object* v___x_2407_; 
v___x_2406_ = l_Lean_Expr_getAppNumArgs(v___y_2393_);
v___x_2407_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2406_, v___y_2393_);
lean_dec_ref_known(v___y_2393_, 2);
lean_dec(v___x_2406_);
v_f_2388_ = v___x_2403_;
v_args_2389_ = v___x_2407_;
v___y_2390_ = v___y_2346_;
goto v___jp_2387_;
}
}
case 10:
{
lean_object* v_data_2408_; lean_object* v_expr_2409_; lean_object* v___y_2410_; uint8_t v___y_2411_; 
v_data_2408_ = lean_ctor_get(v___y_2393_, 0);
v_expr_2409_ = lean_ctor_get(v___y_2393_, 1);
lean_inc_ref(v_expr_2409_);
lean_inc_ref(v_post_2341_);
lean_inc_ref(v_pre_2340_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v_expr_2409_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
v___y_2410_ = _res.v0;
v___y_2411_ = _res.v1;
}
if (v___y_2411_ == 0)
{
size_t v___x_2412_; size_t v___x_2413_; uint8_t v___x_2414_; 
v___x_2412_ = lean_ptr_addr(v_expr_2409_);
v___x_2413_ = lean_ptr_addr(v___y_2410_);
v___x_2414_ = lean_usize_dec_eq(v___x_2412_, v___x_2413_);
if (v___x_2414_ == 0)
{
lean_object* v___x_2415_; 
lean_inc(v_data_2408_);
lean_dec_ref_known(v___y_2393_, 2);
v___x_2415_ = l_Lean_Expr_mdata___override(v_data_2408_, v___y_2410_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2415_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
else
{
lean_dec(v___y_2410_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___y_2393_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
}
else
{
lean_dec_ref_known(v___y_2393_, 2);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
struct lean_results_1 _res = {v___y_2410_, v___y_2411_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2420_; lean_object* v_idx_2421_; lean_object* v_struct_2422_; lean_object* v___y_2423_; uint8_t v___y_2424_; 
v_typeName_2420_ = lean_ctor_get(v___y_2393_, 0);
v_idx_2421_ = lean_ctor_get(v___y_2393_, 1);
v_struct_2422_ = lean_ctor_get(v___y_2393_, 2);
lean_inc_ref(v_struct_2422_);
lean_inc_ref(v_post_2341_);
lean_inc_ref(v_pre_2340_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v_struct_2422_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
v___y_2423_ = _res.v0;
v___y_2424_ = _res.v1;
}
if (v___y_2424_ == 0)
{
size_t v___x_2425_; size_t v___x_2426_; uint8_t v___x_2427_; 
v___x_2425_ = lean_ptr_addr(v_struct_2422_);
v___x_2426_ = lean_ptr_addr(v___y_2423_);
v___x_2427_ = lean_usize_dec_eq(v___x_2425_, v___x_2426_);
if (v___x_2427_ == 0)
{
lean_object* v___x_2428_; 
lean_inc(v_idx_2421_);
lean_inc(v_typeName_2420_);
lean_dec_ref_known(v___y_2393_, 3);
v___x_2428_ = l_Lean_Expr_proj___override(v_typeName_2420_, v_idx_2421_, v___y_2423_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2428_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
else
{
lean_dec(v___y_2423_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___y_2393_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
}
else
{
lean_dec_ref_known(v___y_2393_, 3);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
struct lean_results_1 _res = {v___y_2423_, v___y_2424_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___y_2393_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
}
}
}
else
{
lean_object* v_a_2442_; uint8_t v_tag_2443_; 
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_a_2442_ = lean_ctor_get(v___x_2379_, 0);
lean_inc(v_a_2442_);
lean_dec_ref_known(v___x_2379_, 1);
v_tag_2443_ = 1;
struct lean_results_1 _res = {v_a_2442_, v_tag_2443_};
return _res;
}
}
else
{
uint8_t v_tag_2444_; 
lean_dec_ref(v_e_2345_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_tag_2444_ = 1;
struct lean_results_1 _res = {v___y_2377_, v_tag_2444_};
return _res;
}
v___jp_2353_:
{
if (v_skipInstances_2339_ == 0)
{
size_t v_sz_2357_; size_t v___x_2358_; lean_object* v___y_2359_; uint8_t v___y_2360_; 
v_sz_2357_ = lean_array_size(v___y_2354_);
v___x_2358_ = ((size_t)0ULL);
lean_inc_ref(v_post_2341_);
lean_inc_ref(v_pre_2340_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__2(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v_sz_2357_, v___x_2358_, v___y_2354_, v___y_2356_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
lean_object* v___x_2361_; 
v___x_2361_ = l_Lean_mkAppN(v_f_2355_, v___y_2359_);
lean_dec(v___y_2359_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2361_, v___y_2356_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
else
{
uint8_t v_tag_2364_; 
lean_dec_ref(v_f_2355_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_tag_2364_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2364_};
return _res;
}
}
else
{
lean_object* v___x_2365_; lean_object* v___y_2366_; uint8_t v___y_2367_; 
v___x_2365_ = lean_array_get_size(v___y_2354_);
lean_inc_ref(v_f_2355_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_2355_, v___x_2365_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
v___y_2366_ = _res.v0;
v___y_2367_ = _res.v1;
}
if (v___y_2367_ == 0)
{
lean_object* v_paramInfo_2368_; lean_object* v___x_2369_; lean_object* v___y_2370_; uint8_t v___y_2371_; 
v_paramInfo_2368_ = lean_ctor_get(v___y_2366_, 0);
lean_inc_ref(v_paramInfo_2368_);
lean_dec(v___y_2366_);
v___x_2369_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_2341_);
lean_inc_ref(v_pre_2340_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg(v___x_2365_, v_paramInfo_2368_, v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2369_, v___y_2354_, v___y_2356_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
v___y_2370_ = _res.v0;
v___y_2371_ = _res.v1;
}
lean_dec_ref(v_paramInfo_2368_);
if (v___y_2371_ == 0)
{
lean_object* v___x_2372_; 
v___x_2372_ = l_Lean_mkAppN(v_f_2355_, v___y_2370_);
lean_dec(v___y_2370_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2340_, v_post_2341_, v_usedLetOnly_2342_, v_skipConstInApp_2343_, v_skipInstances_2339_, v___x_2372_, v___y_2356_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
else
{
uint8_t v_tag_2375_; 
lean_dec_ref(v_f_2355_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_tag_2375_ = 1;
struct lean_results_1 _res = {v___y_2370_, v_tag_2375_};
return _res;
}
}
else
{
uint8_t v_tag_2376_; 
lean_dec_ref(v_f_2355_);
lean_dec_ref(v___y_2354_);
lean_dec_ref(v_post_2341_);
lean_dec_ref(v_pre_2340_);
v_tag_2376_ = 1;
struct lean_results_1 _res = {v___y_2366_, v_tag_2376_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___boxed(lean_object* v_skipInstances_2445_, lean_object* v_pre_2446_, lean_object* v_post_2447_, lean_object* v_usedLetOnly_2448_, lean_object* v_skipConstInApp_2449_, lean_object* v___x_2450_, lean_object* v_e_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_){
_start:
{
uint8_t v_skipInstances_boxed_2459_; uint8_t v_usedLetOnly_boxed_2460_; uint8_t v_skipConstInApp_boxed_2461_; lean_object* v_res_2462_; 
v_skipInstances_boxed_2459_ = lean_unbox(v_skipInstances_2445_);
v_usedLetOnly_boxed_2460_ = lean_unbox(v_usedLetOnly_2448_);
v_skipConstInApp_boxed_2461_ = lean_unbox(v_skipConstInApp_2449_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1(v_skipInstances_boxed_2459_, v_pre_2446_, v_post_2447_, v_usedLetOnly_boxed_2460_, v_skipConstInApp_boxed_2461_, v___x_2450_, v_e_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_);
v_res_2462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2462_, 0, _res.v0);
}
lean_dec(v___y_2457_);
lean_dec_ref(v___y_2456_);
lean_dec(v___y_2455_);
lean_dec_ref(v___y_2454_);
lean_dec(v___y_2453_);
lean_dec(v___y_2452_);
return v_res_2462_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(lean_object* v_pre_2463_, lean_object* v_post_2464_, uint8_t v_usedLetOnly_2465_, uint8_t v_skipConstInApp_2466_, uint8_t v_skipInstances_2467_, lean_object* v_e_2468_, lean_object* v_a_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_){
_start:
{
lean_object* v___x_2476_; lean_object* v___y_2477_; uint8_t v___y_2478_; 
lean_inc(v_a_2469_);
v___x_2476_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2476_, 0, lean_box(0));
lean_closure_set(v___x_2476_, 1, lean_box(0));
lean_closure_set(v___x_2476_, 2, v_a_2469_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__0(lean_box(0), v___x_2476_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v___y_2477_ = _res.v0;
v___y_2478_ = _res.v1;
}
if (v___y_2478_ == 0)
{
lean_object* v___x_2479_; 
v___x_2479_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___redArg(v___y_2477_, v_e_2468_);
lean_dec(v___y_2477_);
if (!lean_is_scalar(v___x_2479_))
{
lean_object* v_val_2492_; uint8_t v_tag_2493_; 
lean_dec_ref(v_e_2468_);
lean_dec_ref(v_post_2464_);
lean_dec_ref(v_pre_2463_);
v_val_2492_ = lean_ctor_get(v___x_2479_, 0);
lean_inc(v_val_2492_);
lean_dec_ref_known(v___x_2479_, 1);
v_tag_2493_ = 0;
struct lean_results_1 _res = {v_val_2492_, v_tag_2493_};
return _res;
}
else
{
lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___f_2484_; lean_object* v___y_2485_; uint8_t v___y_2486_; 
v___x_2480_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___closed__0));
v___x_2481_ = lean_box(v_skipInstances_2467_);
v___x_2482_ = lean_box(v_usedLetOnly_2465_);
v___x_2483_ = lean_box(v_skipConstInApp_2466_);
lean_inc_ref(v_e_2468_);
v___f_2484_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__1___boxed), 14, 7);
lean_closure_set(v___f_2484_, 0, v___x_2481_);
lean_closure_set(v___f_2484_, 1, v_pre_2463_);
lean_closure_set(v___f_2484_, 2, v_post_2464_);
lean_closure_set(v___f_2484_, 3, v___x_2482_);
lean_closure_set(v___f_2484_, 4, v___x_2483_);
lean_closure_set(v___f_2484_, 5, v___x_2480_);
lean_closure_set(v___f_2484_, 6, v_e_2468_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___redArg(v___f_2484_, v_a_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v___y_2485_ = _res.v0;
v___y_2486_ = _res.v1;
}
if (v___y_2486_ == 0)
{
lean_object* v___f_2487_; lean_object* v___y_2488_; uint8_t v___y_2489_; 
lean_inc(v___y_2485_);
lean_inc(v_a_2469_);
v___f_2487_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2487_, 0, v_a_2469_);
lean_closure_set(v___f_2487_, 1, v_e_2468_);
lean_closure_set(v___f_2487_, 2, v___y_2485_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___lam__0(lean_box(0), v___f_2487_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v___y_2488_ = _res.v0;
v___y_2489_ = _res.v1;
}
if (v___y_2489_ == 0)
{
uint8_t v_tag_2490_; 
lean_dec(v___y_2488_);
v_tag_2490_ = 0;
struct lean_results_1 _res = {v___y_2485_, v_tag_2490_};
return _res;
}
else
{
uint8_t v_tag_2491_; 
lean_dec(v___y_2485_);
v_tag_2491_ = 1;
struct lean_results_1 _res = {v___y_2488_, v_tag_2491_};
return _res;
}
}
else
{
lean_dec_ref(v_e_2468_);
struct lean_results_1 _res = {v___y_2485_, v___y_2486_};
return _res;
}
}
}
else
{
uint8_t v_tag_2494_; 
lean_dec_ref(v_e_2468_);
lean_dec_ref(v_post_2464_);
lean_dec_ref(v_pre_2463_);
v_tag_2494_ = 1;
struct lean_results_1 _res = {v___y_2477_, v_tag_2494_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5(lean_object* v_pre_2495_, lean_object* v_post_2496_, uint8_t v_usedLetOnly_2497_, uint8_t v_skipConstInApp_2498_, uint8_t v_skipInstances_2499_, lean_object* v_fvars_2500_, lean_object* v_e_2501_, lean_object* v_a_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
if (lean_ptr_tag(v_e_2501_) == 7)
{
lean_object* v_binderName_2509_; lean_object* v_binderType_2510_; lean_object* v_body_2511_; uint8_t v_binderInfo_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___f_2516_; lean_object* v___x_2517_; lean_object* v___y_2518_; uint8_t v___y_2519_; 
v_binderName_2509_ = lean_ctor_get(v_e_2501_, 0);
lean_inc(v_binderName_2509_);
v_binderType_2510_ = lean_ctor_get(v_e_2501_, 1);
lean_inc_ref(v_binderType_2510_);
v_body_2511_ = lean_ctor_get(v_e_2501_, 2);
lean_inc_ref(v_body_2511_);
v_binderInfo_2512_ = lean_ctor_get_uint8(v_e_2501_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2501_, 3);
v___x_2513_ = lean_box(v_usedLetOnly_2497_);
v___x_2514_ = lean_box(v_skipConstInApp_2498_);
v___x_2515_ = lean_box(v_skipInstances_2499_);
lean_inc_ref(v_post_2496_);
lean_inc_ref(v_pre_2495_);
lean_inc_ref(v_fvars_2500_);
v___f_2516_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___lam__0___boxed), 15, 7);
lean_closure_set(v___f_2516_, 0, v_fvars_2500_);
lean_closure_set(v___f_2516_, 1, v_pre_2495_);
lean_closure_set(v___f_2516_, 2, v_post_2496_);
lean_closure_set(v___f_2516_, 3, v___x_2513_);
lean_closure_set(v___f_2516_, 4, v___x_2514_);
lean_closure_set(v___f_2516_, 5, v___x_2515_);
lean_closure_set(v___f_2516_, 6, v_body_2511_);
v___x_2517_ = lean_expr_instantiate_rev(v_binderType_2510_, v_fvars_2500_);
lean_dec_ref(v_fvars_2500_);
lean_dec_ref(v_binderType_2510_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2495_, v_post_2496_, v_usedLetOnly_2497_, v_skipConstInApp_2498_, v_skipInstances_2499_, v___x_2517_, v_a_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
if (v___y_2519_ == 0)
{
uint8_t v___x_2520_; 
v___x_2520_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg(v_binderName_2509_, v_binderInfo_2512_, v___y_2518_, v___f_2516_, v___x_2520_, v_a_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
}
else
{
lean_dec_ref(v___f_2516_);
lean_dec(v_binderName_2509_);
struct lean_results_1 _res = {v___y_2518_, v___y_2519_};
return _res;
}
}
else
{
lean_object* v___x_2523_; lean_object* v___y_2524_; uint8_t v___y_2525_; 
v___x_2523_ = lean_expr_instantiate_rev(v_e_2501_, v_fvars_2500_);
lean_dec_ref(v_e_2501_);
lean_inc_ref(v_post_2496_);
lean_inc_ref(v_pre_2495_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2495_, v_post_2496_, v_usedLetOnly_2497_, v_skipConstInApp_2498_, v_skipInstances_2499_, v___x_2523_, v_a_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
v___y_2524_ = _res.v0;
v___y_2525_ = _res.v1;
}
if (v___y_2525_ == 0)
{
uint8_t v___x_2526_; uint8_t v___x_2527_; uint8_t v___x_2528_; lean_object* v___y_2529_; uint8_t v___y_2530_; 
v___x_2526_ = 0;
v___x_2527_ = 1;
v___x_2528_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_2500_, v___y_2524_, v___x_2526_, v_usedLetOnly_2497_, v___x_2527_, v___x_2528_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
v___y_2529_ = _res.v0;
v___y_2530_ = _res.v1;
}
lean_dec_ref(v_fvars_2500_);
if (v___y_2530_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2495_, v_post_2496_, v_usedLetOnly_2497_, v_skipConstInApp_2498_, v_skipInstances_2499_, v___y_2529_, v_a_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
}
else
{
lean_dec_ref(v_post_2496_);
lean_dec_ref(v_pre_2495_);
struct lean_results_1 _res = {v___y_2529_, v___y_2530_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_2500_);
lean_dec_ref(v_post_2496_);
lean_dec_ref(v_pre_2495_);
struct lean_results_1 _res = {v___y_2524_, v___y_2525_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___lam__0(lean_object* v_fvars_2533_, lean_object* v_pre_2534_, lean_object* v_post_2535_, uint8_t v_usedLetOnly_2536_, uint8_t v_skipConstInApp_2537_, uint8_t v_skipInstances_2538_, lean_object* v_body_2539_, lean_object* v_x_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_){
_start:
{
lean_object* v___x_2548_; 
v___x_2548_ = lean_array_push(v_fvars_2533_, v_x_2540_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5(v_pre_2534_, v_post_2535_, v_usedLetOnly_2536_, v_skipConstInApp_2537_, v_skipInstances_2538_, v___x_2548_, v_body_2539_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_2551_, lean_object* v_post_2552_, lean_object* v_usedLetOnly_2553_, lean_object* v_skipConstInApp_2554_, lean_object* v_skipInstances_2555_, lean_object* v_e_2556_, lean_object* v_a_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_){
_start:
{
uint8_t v_usedLetOnly_boxed_2564_; uint8_t v_skipConstInApp_boxed_2565_; uint8_t v_skipInstances_boxed_2566_; lean_object* v_res_2567_; 
v_usedLetOnly_boxed_2564_ = lean_unbox(v_usedLetOnly_2553_);
v_skipConstInApp_boxed_2565_ = lean_unbox(v_skipConstInApp_2554_);
v_skipInstances_boxed_2566_ = lean_unbox(v_skipInstances_2555_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__3(v_pre_2551_, v_post_2552_, v_usedLetOnly_boxed_2564_, v_skipConstInApp_boxed_2565_, v_skipInstances_boxed_2566_, v_e_2556_, v_a_2557_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_);
v_res_2567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2567_, 0, _res.v0);
}
lean_dec(v___y_2562_);
lean_dec_ref(v___y_2561_);
lean_dec(v___y_2560_);
lean_dec_ref(v___y_2559_);
lean_dec(v___y_2558_);
lean_dec(v_a_2557_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_2568_, lean_object* v_post_2569_, lean_object* v_usedLetOnly_2570_, lean_object* v_skipConstInApp_2571_, lean_object* v_skipInstances_2572_, lean_object* v_sz_2573_, lean_object* v_i_2574_, lean_object* v_bs_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_){
_start:
{
uint8_t v_usedLetOnly_boxed_2583_; uint8_t v_skipConstInApp_boxed_2584_; uint8_t v_skipInstances_boxed_2585_; size_t v_sz_boxed_2586_; size_t v_i_boxed_2587_; lean_object* v_res_2588_; 
v_usedLetOnly_boxed_2583_ = lean_unbox(v_usedLetOnly_2570_);
v_skipConstInApp_boxed_2584_ = lean_unbox(v_skipConstInApp_2571_);
v_skipInstances_boxed_2585_ = lean_unbox(v_skipInstances_2572_);
v_sz_boxed_2586_ = lean_unbox_usize(v_sz_2573_);
lean_dec(v_sz_2573_);
v_i_boxed_2587_ = lean_unbox_usize(v_i_2574_);
lean_dec(v_i_2574_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__2(v_pre_2568_, v_post_2569_, v_usedLetOnly_boxed_2583_, v_skipConstInApp_boxed_2584_, v_skipInstances_boxed_2585_, v_sz_boxed_2586_, v_i_boxed_2587_, v_bs_2575_, v___y_2576_, v___y_2577_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
v_res_2588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2588_, 0, _res.v0);
}
lean_dec(v___y_2581_);
lean_dec_ref(v___y_2580_);
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec(v___y_2577_);
lean_dec(v___y_2576_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0___boxed(lean_object* v_pre_2589_, lean_object* v_post_2590_, lean_object* v_usedLetOnly_2591_, lean_object* v_skipConstInApp_2592_, lean_object* v_skipInstances_2593_, lean_object* v_e_2594_, lean_object* v_a_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_){
_start:
{
uint8_t v_usedLetOnly_boxed_2602_; uint8_t v_skipConstInApp_boxed_2603_; uint8_t v_skipInstances_boxed_2604_; lean_object* v_res_2605_; 
v_usedLetOnly_boxed_2602_ = lean_unbox(v_usedLetOnly_2591_);
v_skipConstInApp_boxed_2603_ = lean_unbox(v_skipConstInApp_2592_);
v_skipInstances_boxed_2604_ = lean_unbox(v_skipInstances_2593_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2589_, v_post_2590_, v_usedLetOnly_boxed_2602_, v_skipConstInApp_boxed_2603_, v_skipInstances_boxed_2604_, v_e_2594_, v_a_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
v_res_2605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2605_, 0, _res.v0);
}
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec(v___y_2598_);
lean_dec_ref(v___y_2597_);
lean_dec(v___y_2596_);
lean_dec(v_a_2595_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5___boxed(lean_object* v_pre_2606_, lean_object* v_post_2607_, lean_object* v_usedLetOnly_2608_, lean_object* v_skipConstInApp_2609_, lean_object* v_skipInstances_2610_, lean_object* v_fvars_2611_, lean_object* v_e_2612_, lean_object* v_a_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_){
_start:
{
uint8_t v_usedLetOnly_boxed_2620_; uint8_t v_skipConstInApp_boxed_2621_; uint8_t v_skipInstances_boxed_2622_; lean_object* v_res_2623_; 
v_usedLetOnly_boxed_2620_ = lean_unbox(v_usedLetOnly_2608_);
v_skipConstInApp_boxed_2621_ = lean_unbox(v_skipConstInApp_2609_);
v_skipInstances_boxed_2622_ = lean_unbox(v_skipInstances_2610_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5(v_pre_2606_, v_post_2607_, v_usedLetOnly_boxed_2620_, v_skipConstInApp_boxed_2621_, v_skipInstances_boxed_2622_, v_fvars_2611_, v_e_2612_, v_a_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_);
v_res_2623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2623_, 0, _res.v0);
}
lean_dec(v___y_2618_);
lean_dec_ref(v___y_2617_);
lean_dec(v___y_2616_);
lean_dec_ref(v___y_2615_);
lean_dec(v___y_2614_);
lean_dec(v_a_2613_);
return v_res_2623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6___boxed(lean_object* v_pre_2624_, lean_object* v_post_2625_, lean_object* v_usedLetOnly_2626_, lean_object* v_skipConstInApp_2627_, lean_object* v_skipInstances_2628_, lean_object* v_fvars_2629_, lean_object* v_e_2630_, lean_object* v_a_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_){
_start:
{
uint8_t v_usedLetOnly_boxed_2638_; uint8_t v_skipConstInApp_boxed_2639_; uint8_t v_skipInstances_boxed_2640_; lean_object* v_res_2641_; 
v_usedLetOnly_boxed_2638_ = lean_unbox(v_usedLetOnly_2626_);
v_skipConstInApp_boxed_2639_ = lean_unbox(v_skipConstInApp_2627_);
v_skipInstances_boxed_2640_ = lean_unbox(v_skipInstances_2628_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__6(v_pre_2624_, v_post_2625_, v_usedLetOnly_boxed_2638_, v_skipConstInApp_boxed_2639_, v_skipInstances_boxed_2640_, v_fvars_2629_, v_e_2630_, v_a_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_);
v_res_2641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2641_, 0, _res.v0);
}
lean_dec(v___y_2636_);
lean_dec_ref(v___y_2635_);
lean_dec(v___y_2634_);
lean_dec_ref(v___y_2633_);
lean_dec(v___y_2632_);
lean_dec(v_a_2631_);
return v_res_2641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7___boxed(lean_object* v_pre_2642_, lean_object* v_post_2643_, lean_object* v_usedLetOnly_2644_, lean_object* v_skipConstInApp_2645_, lean_object* v_skipInstances_2646_, lean_object* v_fvars_2647_, lean_object* v_e_2648_, lean_object* v_a_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
uint8_t v_usedLetOnly_boxed_2656_; uint8_t v_skipConstInApp_boxed_2657_; uint8_t v_skipInstances_boxed_2658_; lean_object* v_res_2659_; 
v_usedLetOnly_boxed_2656_ = lean_unbox(v_usedLetOnly_2644_);
v_skipConstInApp_boxed_2657_ = lean_unbox(v_skipConstInApp_2645_);
v_skipInstances_boxed_2658_ = lean_unbox(v_skipInstances_2646_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7(v_pre_2642_, v_post_2643_, v_usedLetOnly_boxed_2656_, v_skipConstInApp_boxed_2657_, v_skipInstances_boxed_2658_, v_fvars_2647_, v_e_2648_, v_a_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
v_res_2659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2659_, 0, _res.v0);
}
lean_dec(v___y_2654_);
lean_dec_ref(v___y_2653_);
lean_dec(v___y_2652_);
lean_dec_ref(v___y_2651_);
lean_dec(v___y_2650_);
lean_dec(v_a_2649_);
return v_res_2659_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_upperBound_2660_, lean_object* v___x_2661_, lean_object* v_pre_2662_, lean_object* v_post_2663_, lean_object* v_usedLetOnly_2664_, lean_object* v_skipConstInApp_2665_, lean_object* v_skipInstances_2666_, lean_object* v_a_2667_, lean_object* v_b_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_){
_start:
{
uint8_t v_usedLetOnly_boxed_2676_; uint8_t v_skipConstInApp_boxed_2677_; uint8_t v_skipInstances_boxed_2678_; lean_object* v_res_2679_; 
v_usedLetOnly_boxed_2676_ = lean_unbox(v_usedLetOnly_2664_);
v_skipConstInApp_boxed_2677_ = lean_unbox(v_skipConstInApp_2665_);
v_skipInstances_boxed_2678_ = lean_unbox(v_skipInstances_2666_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg(v_upperBound_2660_, v___x_2661_, v_pre_2662_, v_post_2663_, v_usedLetOnly_boxed_2676_, v_skipConstInApp_boxed_2677_, v_skipInstances_boxed_2678_, v_a_2667_, v_b_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
v_res_2679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2679_, 0, _res.v0);
}
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2673_);
lean_dec(v___y_2672_);
lean_dec_ref(v___y_2671_);
lean_dec(v___y_2670_);
lean_dec(v___y_2669_);
lean_dec_ref(v___x_2661_);
lean_dec(v_upperBound_2660_);
return v_res_2679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___lam__0(lean_object* v_00_u03b1_2680_, lean_object* v_x_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_){
_start:
{
lean_object* v___x_2688_; uint8_t v_tag_2689_; 
v___x_2688_ = lean_apply_1(v_x_2681_, lean_box(0));
v_tag_2689_ = 0;
struct lean_results_1 _res = {v___x_2688_, v_tag_2689_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___lam__0___boxed(lean_object* v_00_u03b1_2690_, lean_object* v_x_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_){
_start:
{
lean_object* v_res_2698_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___lam__0(v_00_u03b1_2690_, v_x_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_);
v_res_2698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2698_, 0, _res.v0);
}
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec(v___y_2692_);
return v_res_2698_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2699_ = lean_box(0);
v___x_2700_ = lean_unsigned_to_nat(16u);
v___x_2701_ = lean_mk_array(v___x_2700_, v___x_2699_);
return v___x_2701_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2702_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__0, &l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__0);
v___x_2703_ = lean_unsigned_to_nat(0u);
v___x_2704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2703_);
lean_ctor_set(v___x_2704_, 1, v___x_2702_);
return v___x_2704_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__2(void){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; 
v___x_2705_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__1, &l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__1);
v___x_2706_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_2706_, 0, lean_box(0));
lean_closure_set(v___x_2706_, 1, lean_box(0));
lean_closure_set(v___x_2706_, 2, v___x_2705_);
return v___x_2706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0(lean_object* v_input_2707_, lean_object* v_pre_2708_, lean_object* v_post_2709_, uint8_t v_usedLetOnly_2710_, uint8_t v_skipConstInApp_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
uint8_t v___x_2718_; lean_object* v___x_2719_; lean_object* v___y_2720_; uint8_t v___y_2721_; lean_object* v___y_2722_; uint8_t v___y_2723_; 
v___x_2718_ = 0;
v___x_2719_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__2, &l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__2_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___lam__0(lean_box(0), v___x_2719_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_);
v___y_2720_ = _res.v0;
v___y_2721_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0(v_pre_2708_, v_post_2709_, v_usedLetOnly_2710_, v_skipConstInApp_2711_, v___x_2718_, v_input_2707_, v___y_2720_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_);
v___y_2722_ = _res.v0;
v___y_2723_ = _res.v1;
}
if (v___y_2723_ == 0)
{
lean_object* v___x_2724_; lean_object* v___y_2725_; uint8_t v___y_2726_; uint8_t v_tag_2727_; 
v___x_2724_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2724_, 0, lean_box(0));
lean_closure_set(v___x_2724_, 1, lean_box(0));
lean_closure_set(v___x_2724_, 2, v___y_2720_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___lam__0(lean_box(0), v___x_2724_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_);
v___y_2725_ = _res.v0;
v___y_2726_ = _res.v1;
}
lean_dec(v___y_2725_);
v_tag_2727_ = 0;
struct lean_results_1 _res = {v___y_2722_, v_tag_2727_};
return _res;
}
else
{
lean_dec(v___y_2720_);
struct lean_results_1 _res = {v___y_2722_, v___y_2723_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0___boxed(lean_object* v_input_2728_, lean_object* v_pre_2729_, lean_object* v_post_2730_, lean_object* v_usedLetOnly_2731_, lean_object* v_skipConstInApp_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_){
_start:
{
uint8_t v_usedLetOnly_boxed_2739_; uint8_t v_skipConstInApp_boxed_2740_; lean_object* v_res_2741_; 
v_usedLetOnly_boxed_2739_ = lean_unbox(v_usedLetOnly_2731_);
v_skipConstInApp_boxed_2740_ = lean_unbox(v_skipConstInApp_2732_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0(v_input_2728_, v_pre_2729_, v_post_2730_, v_usedLetOnly_boxed_2739_, v_skipConstInApp_boxed_2740_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
v_res_2741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2741_, 0, _res.v0);
}
lean_dec(v___y_2737_);
lean_dec_ref(v___y_2736_);
lean_dec(v___y_2735_);
lean_dec_ref(v___y_2734_);
lean_dec(v___y_2733_);
return v_res_2741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLetsCore(lean_object* v_e_2743_, uint8_t v_elimTrivial_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_){
_start:
{
lean_object* v___x_2750_; lean_object* v_pre_2751_; lean_object* v___f_2752_; uint8_t v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___y_2756_; uint8_t v___y_2757_; 
v___x_2750_ = lean_box(v_elimTrivial_2744_);
v_pre_2751_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_elimLetsCore___lam__0___boxed), 8, 1);
lean_closure_set(v_pre_2751_, 0, v___x_2750_);
v___f_2752_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_elimLetsCore___closed__0));
v___x_2753_ = 0;
v___x_2754_ = lean_obj_once(&l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4, &l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4_once, _init_l_Lean_Elab_Tactic_Do_countUsesDecl___closed__4);
v___x_2755_ = lean_st_mk_ref(v___x_2754_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0(v_e_2743_, v_pre_2751_, v___f_2752_, v___x_2753_, v___x_2753_, v___x_2755_, v_a_2745_, v_a_2746_, v_a_2747_, v_a_2748_);
v___y_2756_ = _res.v0;
v___y_2757_ = _res.v1;
}
if (v___y_2757_ == 0)
{
lean_object* v___x_2758_; uint8_t v_tag_2759_; 
v___x_2758_ = lean_st_ref_get(v___x_2755_);
lean_dec(v___x_2755_);
lean_dec(v___x_2758_);
v_tag_2759_ = 0;
struct lean_results_1 _res = {v___y_2756_, v_tag_2759_};
return _res;
}
else
{
lean_dec(v___x_2755_);
struct lean_results_1 _res = {v___y_2756_, v___y_2757_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLetsCore___boxed(lean_object* v_e_2760_, lean_object* v_elimTrivial_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_){
_start:
{
uint8_t v_elimTrivial_boxed_2767_; lean_object* v_res_2768_; 
v_elimTrivial_boxed_2767_ = lean_unbox(v_elimTrivial_2761_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_elimLetsCore(v_e_2760_, v_elimTrivial_boxed_2767_, v_a_2762_, v_a_2763_, v_a_2764_, v_a_2765_);
v_res_2768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2768_, 0, _res.v0);
}
lean_dec(v_a_2765_);
lean_dec_ref(v_a_2764_);
lean_dec(v_a_2763_);
lean_dec_ref(v_a_2762_);
return v_res_2768_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2769_, lean_object* v_m_2770_, lean_object* v_a_2771_){
_start:
{
lean_object* v___x_2772_; 
v___x_2772_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___redArg(v_m_2770_, v_a_2771_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2773_, lean_object* v_m_2774_, lean_object* v_a_2775_){
_start:
{
lean_object* v_res_2776_; 
v_res_2776_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1(v_00_u03b2_2773_, v_m_2774_, v_a_2775_);
lean_dec_ref(v_a_2775_);
lean_dec_ref(v_m_2774_);
return v_res_2776_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4(lean_object* v_upperBound_2777_, lean_object* v___x_2778_, lean_object* v_pre_2779_, lean_object* v_post_2780_, uint8_t v_usedLetOnly_2781_, uint8_t v_skipConstInApp_2782_, uint8_t v_skipInstances_2783_, lean_object* v___x_2784_, lean_object* v_inst_2785_, lean_object* v_R_2786_, lean_object* v_a_2787_, lean_object* v_b_2788_, lean_object* v_c_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___redArg(v_upperBound_2777_, v___x_2778_, v_pre_2779_, v_post_2780_, v_usedLetOnly_2781_, v_skipConstInApp_2782_, v_skipInstances_2783_, v_a_2787_, v_b_2788_, v___y_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_2799_ = _args[0];
lean_object* v___x_2800_ = _args[1];
lean_object* v_pre_2801_ = _args[2];
lean_object* v_post_2802_ = _args[3];
lean_object* v_usedLetOnly_2803_ = _args[4];
lean_object* v_skipConstInApp_2804_ = _args[5];
lean_object* v_skipInstances_2805_ = _args[6];
lean_object* v___x_2806_ = _args[7];
lean_object* v_inst_2807_ = _args[8];
lean_object* v_R_2808_ = _args[9];
lean_object* v_a_2809_ = _args[10];
lean_object* v_b_2810_ = _args[11];
lean_object* v_c_2811_ = _args[12];
lean_object* v___y_2812_ = _args[13];
lean_object* v___y_2813_ = _args[14];
lean_object* v___y_2814_ = _args[15];
lean_object* v___y_2815_ = _args[16];
lean_object* v___y_2816_ = _args[17];
lean_object* v___y_2817_ = _args[18];
lean_object* v___y_2818_ = _args[19];
_start:
{
uint8_t v_usedLetOnly_boxed_2819_; uint8_t v_skipConstInApp_boxed_2820_; uint8_t v_skipInstances_boxed_2821_; lean_object* v_res_2822_; 
v_usedLetOnly_boxed_2819_ = lean_unbox(v_usedLetOnly_2803_);
v_skipConstInApp_boxed_2820_ = lean_unbox(v_skipConstInApp_2804_);
v_skipInstances_boxed_2821_ = lean_unbox(v_skipInstances_2805_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__4(v_upperBound_2799_, v___x_2800_, v_pre_2801_, v_post_2802_, v_usedLetOnly_boxed_2819_, v_skipConstInApp_boxed_2820_, v_skipInstances_boxed_2821_, v___x_2806_, v_inst_2807_, v_R_2808_, v_a_2809_, v_b_2810_, v_c_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v_res_2822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2822_, 0, _res.v0);
}
lean_dec(v___y_2817_);
lean_dec_ref(v___y_2816_);
lean_dec(v___y_2815_);
lean_dec_ref(v___y_2814_);
lean_dec(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec(v___x_2806_);
lean_dec_ref(v___x_2800_);
lean_dec(v_upperBound_2799_);
return v_res_2822_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7(lean_object* v_00_u03b1_2823_, lean_object* v_name_2824_, uint8_t v_bi_2825_, lean_object* v_type_2826_, lean_object* v_k_2827_, uint8_t v_kind_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___redArg(v_name_2824_, v_bi_2825_, v_type_2826_, v_k_2827_, v_kind_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_, v___y_2833_, v___y_2834_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2838_, lean_object* v_name_2839_, lean_object* v_bi_2840_, lean_object* v_type_2841_, lean_object* v_k_2842_, lean_object* v_kind_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_){
_start:
{
uint8_t v_bi_boxed_2851_; uint8_t v_kind_boxed_2852_; lean_object* v_res_2853_; 
v_bi_boxed_2851_ = lean_unbox(v_bi_2840_);
v_kind_boxed_2852_ = lean_unbox(v_kind_2843_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__5_spec__7(v_00_u03b1_2838_, v_name_2839_, v_bi_boxed_2851_, v_type_2841_, v_k_2842_, v_kind_boxed_2852_, v___y_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_, v___y_2849_);
v_res_2853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2853_, 0, _res.v0);
}
lean_dec(v___y_2849_);
lean_dec_ref(v___y_2848_);
lean_dec(v___y_2847_);
lean_dec_ref(v___y_2846_);
lean_dec(v___y_2845_);
lean_dec(v___y_2844_);
return v_res_2853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10(lean_object* v_00_u03b1_2854_, lean_object* v_name_2855_, lean_object* v_type_2856_, lean_object* v_val_2857_, lean_object* v_k_2858_, uint8_t v_nondep_2859_, uint8_t v_kind_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___redArg(v_name_2855_, v_type_2856_, v_val_2857_, v_k_2858_, v_nondep_2859_, v_kind_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10___boxed(lean_object* v_00_u03b1_2870_, lean_object* v_name_2871_, lean_object* v_type_2872_, lean_object* v_val_2873_, lean_object* v_k_2874_, lean_object* v_nondep_2875_, lean_object* v_kind_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_){
_start:
{
uint8_t v_nondep_boxed_2884_; uint8_t v_kind_boxed_2885_; lean_object* v_res_2886_; 
v_nondep_boxed_2884_ = lean_unbox(v_nondep_2875_);
v_kind_boxed_2885_ = lean_unbox(v_kind_2876_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__7_spec__10(v_00_u03b1_2870_, v_name_2871_, v_type_2872_, v_val_2873_, v_k_2874_, v_nondep_boxed_2884_, v_kind_boxed_2885_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_, v___y_2882_);
v_res_2886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2886_, 0, _res.v0);
}
lean_dec(v___y_2882_);
lean_dec_ref(v___y_2881_);
lean_dec(v___y_2880_);
lean_dec_ref(v___y_2879_);
lean_dec(v___y_2878_);
lean_dec(v___y_2877_);
return v_res_2886_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12(lean_object* v_00_u03b1_2887_, lean_object* v_ref_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___redArg(v_ref_2888_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12___boxed(lean_object* v_00_u03b1_2896_, lean_object* v_ref_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_){
_start:
{
lean_object* v_res_2903_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8_spec__12(v_00_u03b1_2896_, v_ref_2897_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_);
v_res_2903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2903_, 0, _res.v0);
}
lean_dec(v___y_2901_);
lean_dec_ref(v___y_2900_);
lean_dec(v___y_2899_);
lean_dec_ref(v___y_2898_);
return v_res_2903_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8(lean_object* v_00_u03b1_2904_, lean_object* v_x_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___redArg(v_x_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8___boxed(lean_object* v_00_u03b1_2915_, lean_object* v_x_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_){
_start:
{
lean_object* v_res_2924_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__8(v_00_u03b1_2915_, v_x_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_);
v_res_2924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2924_, 0, _res.v0);
}
lean_dec(v___y_2922_);
lean_dec_ref(v___y_2921_);
lean_dec(v___y_2920_);
lean_dec_ref(v___y_2919_);
lean_dec(v___y_2918_);
lean_dec(v___y_2917_);
return v_res_2924_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9(lean_object* v_00_u03b2_2925_, lean_object* v_m_2926_, lean_object* v_a_2927_, lean_object* v_b_2928_){
_start:
{
lean_object* v___x_2929_; 
v___x_2929_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9___redArg(v_m_2926_, v_a_2927_, v_b_2928_);
return v___x_2929_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2930_, lean_object* v_a_2931_, lean_object* v_x_2932_){
_start:
{
lean_object* v___x_2933_; 
v___x_2933_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___redArg(v_a_2931_, v_x_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2934_, lean_object* v_a_2935_, lean_object* v_x_2936_){
_start:
{
lean_object* v_res_2937_; 
v_res_2937_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_2934_, v_a_2935_, v_x_2936_);
lean_dec(v_x_2936_);
lean_dec_ref(v_a_2935_);
return v_res_2937_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14(lean_object* v_00_u03b2_2938_, lean_object* v_a_2939_, lean_object* v_x_2940_){
_start:
{
uint8_t v___x_2941_; 
v___x_2941_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___redArg(v_a_2939_, v_x_2940_);
return v___x_2941_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14___boxed(lean_object* v_00_u03b2_2942_, lean_object* v_a_2943_, lean_object* v_x_2944_){
_start:
{
uint8_t v_res_2945_; lean_object* v_r_2946_; 
v_res_2945_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__14(v_00_u03b2_2942_, v_a_2943_, v_x_2944_);
lean_dec(v_x_2944_);
lean_dec_ref(v_a_2943_);
v_r_2946_ = lean_box(v_res_2945_);
return v_r_2946_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15(lean_object* v_00_u03b2_2947_, lean_object* v_data_2948_){
_start:
{
lean_object* v___x_2949_; 
v___x_2949_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15___redArg(v_data_2948_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__16(lean_object* v_00_u03b2_2950_, lean_object* v_a_2951_, lean_object* v_b_2952_, lean_object* v_x_2953_){
_start:
{
lean_object* v___x_2954_; 
v___x_2954_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__16___redArg(v_a_2951_, v_b_2952_, v_x_2953_);
return v___x_2954_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16(lean_object* v_00_u03b2_2955_, lean_object* v_i_2956_, lean_object* v_source_2957_, lean_object* v_target_2958_){
_start:
{
lean_object* v___x_2959_; 
v___x_2959_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16___redArg(v_i_2956_, v_source_2957_, v_target_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17(lean_object* v_00_u03b2_2960_, lean_object* v_x_2961_, lean_object* v_x_2962_){
_start:
{
lean_object* v___x_2963_; 
v___x_2963_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_Tactic_Do_elimLetsCore_spec__0_spec__0_spec__9_spec__15_spec__16_spec__17___redArg(v_x_2961_, v_x_2962_);
return v___x_2963_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___redArg(lean_object* v_mvarId_2964_, lean_object* v_x_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_){
_start:
{
lean_object* v___y_2971_; uint8_t v___y_2972_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2964_, v_x_2965_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
v___y_2971_ = _res.v0;
v___y_2972_ = _res.v1;
}
if (v___y_2972_ == 0)
{
uint8_t v_tag_2973_; 
v_tag_2973_ = 0;
struct lean_results_1 _res = {v___y_2971_, v_tag_2973_};
return _res;
}
else
{
uint8_t v_tag_2974_; 
v_tag_2974_ = 1;
struct lean_results_1 _res = {v___y_2971_, v_tag_2974_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___redArg___boxed(lean_object* v_mvarId_2975_, lean_object* v_x_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_){
_start:
{
lean_object* v_res_2982_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___redArg(v_mvarId_2975_, v_x_2976_, v___y_2977_, v___y_2978_, v___y_2979_, v___y_2980_);
v_res_2982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2982_, 0, _res.v0);
}
lean_dec(v___y_2980_);
lean_dec_ref(v___y_2979_);
lean_dec(v___y_2978_);
lean_dec_ref(v___y_2977_);
return v_res_2982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3(lean_object* v_00_u03b1_2983_, lean_object* v_mvarId_2984_, lean_object* v_x_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___redArg(v_mvarId_2984_, v_x_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___boxed(lean_object* v_00_u03b1_2993_, lean_object* v_mvarId_2994_, lean_object* v_x_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_){
_start:
{
lean_object* v_res_3001_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3(v_00_u03b1_2993_, v_mvarId_2994_, v_x_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_);
v_res_3001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3001_, 0, _res.v0);
}
lean_dec(v___y_2999_);
lean_dec_ref(v___y_2998_);
lean_dec(v___y_2997_);
lean_dec_ref(v___y_2996_);
return v_res_3001_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___redArg(uint8_t v_elimTrivial_3002_, lean_object* v_as_3003_, size_t v_sz_3004_, size_t v_i_3005_, lean_object* v_b_3006_){
_start:
{
uint8_t v___x_3008_; 
v___x_3008_ = lean_usize_dec_lt(v_i_3005_, v_sz_3004_);
if (v___x_3008_ == 0)
{
uint8_t v_tag_3009_; 
v_tag_3009_ = 0;
struct lean_results_1 _res = {v_b_3006_, v_tag_3009_};
return _res;
}
else
{
lean_object* v_snd_3010_; lean_object* v___x_3012_; uint8_t v_isShared_3013_; uint8_t v_isSharedCheck_3058_; 
v_snd_3010_ = lean_ctor_get(v_b_3006_, 1);
v_isSharedCheck_3058_ = !lean_is_exclusive(v_b_3006_);
if (v_isSharedCheck_3058_ == 0)
{
lean_object* v_unused_3059_; 
v_unused_3059_ = lean_ctor_get(v_b_3006_, 0);
lean_dec(v_unused_3059_);
v___x_3012_ = v_b_3006_;
v_isShared_3013_ = v_isSharedCheck_3058_;
goto v_resetjp_3011_;
}
else
{
lean_inc(v_snd_3010_);
lean_dec(v_b_3006_);
v___x_3012_ = lean_box(0);
v_isShared_3013_ = v_isSharedCheck_3058_;
goto v_resetjp_3011_;
}
v_resetjp_3011_:
{
lean_object* v___x_3014_; lean_object* v_a_3016_; lean_object* v_a_3024_; 
v___x_3014_ = lean_box(0);
v_a_3024_ = lean_array_uget_borrowed(v_as_3003_, v_i_3005_);
if (!lean_is_scalar(v_a_3024_))
{
lean_object* v_val_3025_; lean_object* v_fst_3026_; lean_object* v_snd_3027_; lean_object* v___x_3029_; uint8_t v_isShared_3030_; uint8_t v_isSharedCheck_3057_; 
v_val_3025_ = lean_ctor_get(v_a_3024_, 0);
v_fst_3026_ = lean_ctor_get(v_snd_3010_, 0);
v_snd_3027_ = lean_ctor_get(v_snd_3010_, 1);
v_isSharedCheck_3057_ = !lean_is_exclusive(v_snd_3010_);
if (v_isSharedCheck_3057_ == 0)
{
v___x_3029_ = v_snd_3010_;
v_isShared_3030_ = v_isSharedCheck_3057_;
goto v_resetjp_3028_;
}
else
{
lean_inc(v_snd_3027_);
lean_inc(v_fst_3026_);
lean_dec(v_snd_3010_);
v___x_3029_ = lean_box(0);
v_isShared_3030_ = v_isSharedCheck_3057_;
goto v_resetjp_3028_;
}
v_resetjp_3028_:
{
uint8_t v___x_3031_; lean_object* v___x_3032_; 
v___x_3031_ = 0;
v___x_3032_ = l_Lean_LocalDecl_value_x3f(v_val_3025_, v___x_3031_);
if (lean_obj_tag(v___x_3032_) == 1)
{
lean_object* v_val_3033_; lean_object* v___x_3034_; 
v_val_3033_ = lean_ctor_get(v___x_3032_, 0);
lean_inc(v_val_3033_);
lean_dec_ref_known(v___x_3032_, 1);
v___x_3034_ = l_Lean_LocalDecl_type(v_val_3025_);
if (lean_ptr_tag(v___x_3034_) == 10)
{
lean_object* v_data_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; uint8_t v___x_3039_; uint8_t v___x_3040_; 
v_data_3035_ = lean_ctor_get(v___x_3034_, 0);
lean_inc(v_data_3035_);
lean_dec_ref_known(v___x_3034_, 2);
v___x_3036_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2));
v___x_3037_ = lean_unsigned_to_nat(2u);
v___x_3038_ = l_Lean_KVMap_getNat(v_data_3035_, v___x_3036_, v___x_3037_);
lean_dec(v_data_3035_);
v___x_3039_ = l_Lean_Elab_Tactic_Do_Uses_fromNat(v___x_3038_);
lean_dec(v___x_3038_);
v___x_3040_ = l_Lean_Elab_Tactic_Do_doNotDup(v___x_3039_, v_val_3033_, v_elimTrivial_3002_);
if (v___x_3040_ == 0)
{
lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3046_; 
v___x_3041_ = l_Lean_LocalDecl_fvarId(v_val_3025_);
v___x_3042_ = l_Lean_mkFVar(v___x_3041_);
v___x_3043_ = lean_array_push(v_fst_3026_, v___x_3042_);
v___x_3044_ = lean_array_push(v_snd_3027_, v_val_3033_);
if (v_isShared_3030_ == 0)
{
lean_ctor_set(v___x_3029_, 1, v___x_3044_);
lean_ctor_set(v___x_3029_, 0, v___x_3043_);
v___x_3046_ = v___x_3029_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3047_; 
v_reuseFailAlloc_3047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3047_, 0, v___x_3043_);
lean_ctor_set(v_reuseFailAlloc_3047_, 1, v___x_3044_);
v___x_3046_ = v_reuseFailAlloc_3047_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
v_a_3016_ = v___x_3046_;
goto v___jp_3015_;
}
}
else
{
lean_object* v___x_3049_; 
lean_dec(v_val_3033_);
if (v_isShared_3030_ == 0)
{
v___x_3049_ = v___x_3029_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3050_; 
v_reuseFailAlloc_3050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3050_, 0, v_fst_3026_);
lean_ctor_set(v_reuseFailAlloc_3050_, 1, v_snd_3027_);
v___x_3049_ = v_reuseFailAlloc_3050_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
v_a_3016_ = v___x_3049_;
goto v___jp_3015_;
}
}
}
else
{
lean_object* v___x_3052_; 
lean_dec_ref(v___x_3034_);
lean_dec(v_val_3033_);
if (v_isShared_3030_ == 0)
{
v___x_3052_ = v___x_3029_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3053_; 
v_reuseFailAlloc_3053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3053_, 0, v_fst_3026_);
lean_ctor_set(v_reuseFailAlloc_3053_, 1, v_snd_3027_);
v___x_3052_ = v_reuseFailAlloc_3053_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
v_a_3016_ = v___x_3052_;
goto v___jp_3015_;
}
}
}
else
{
lean_object* v___x_3055_; 
lean_dec(v___x_3032_);
if (v_isShared_3030_ == 0)
{
v___x_3055_ = v___x_3029_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3056_; 
v_reuseFailAlloc_3056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3056_, 0, v_fst_3026_);
lean_ctor_set(v_reuseFailAlloc_3056_, 1, v_snd_3027_);
v___x_3055_ = v_reuseFailAlloc_3056_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
v_a_3016_ = v___x_3055_;
goto v___jp_3015_;
}
}
}
}
else
{
v_a_3016_ = v_snd_3010_;
goto v___jp_3015_;
}
v___jp_3015_:
{
lean_object* v___x_3018_; 
if (v_isShared_3013_ == 0)
{
lean_ctor_set(v___x_3012_, 1, v_a_3016_);
lean_ctor_set(v___x_3012_, 0, v___x_3014_);
v___x_3018_ = v___x_3012_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v___x_3014_);
lean_ctor_set(v_reuseFailAlloc_3023_, 1, v_a_3016_);
v___x_3018_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
size_t v___x_3019_; size_t v___x_3020_; 
v___x_3019_ = ((size_t)1ULL);
v___x_3020_ = lean_usize_add(v_i_3005_, v___x_3019_);
v_i_3005_ = v___x_3020_;
v_b_3006_ = v___x_3018_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_elimTrivial_3060_, lean_object* v_as_3061_, lean_object* v_sz_3062_, lean_object* v_i_3063_, lean_object* v_b_3064_, lean_object* v___y_3065_){
_start:
{
uint8_t v_elimTrivial_boxed_3066_; size_t v_sz_boxed_3067_; size_t v_i_boxed_3068_; lean_object* v_res_3069_; 
v_elimTrivial_boxed_3066_ = lean_unbox(v_elimTrivial_3060_);
v_sz_boxed_3067_ = lean_unbox_usize(v_sz_3062_);
lean_dec(v_sz_3062_);
v_i_boxed_3068_ = lean_unbox_usize(v_i_3063_);
lean_dec(v_i_3063_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___redArg(v_elimTrivial_boxed_3066_, v_as_3061_, v_sz_boxed_3067_, v_i_boxed_3068_, v_b_3064_);
v_res_3069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3069_, 0, _res.v0);
}
lean_dec_ref(v_as_3061_);
return v_res_3069_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1(uint8_t v_elimTrivial_3070_, lean_object* v_as_3071_, size_t v_sz_3072_, size_t v_i_3073_, lean_object* v_b_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_){
_start:
{
uint8_t v___x_3080_; 
v___x_3080_ = lean_usize_dec_lt(v_i_3073_, v_sz_3072_);
if (v___x_3080_ == 0)
{
uint8_t v_tag_3081_; 
v_tag_3081_ = 0;
struct lean_results_1 _res = {v_b_3074_, v_tag_3081_};
return _res;
}
else
{
lean_object* v_snd_3082_; lean_object* v___x_3084_; uint8_t v_isShared_3085_; uint8_t v_isSharedCheck_3130_; 
v_snd_3082_ = lean_ctor_get(v_b_3074_, 1);
v_isSharedCheck_3130_ = !lean_is_exclusive(v_b_3074_);
if (v_isSharedCheck_3130_ == 0)
{
lean_object* v_unused_3131_; 
v_unused_3131_ = lean_ctor_get(v_b_3074_, 0);
lean_dec(v_unused_3131_);
v___x_3084_ = v_b_3074_;
v_isShared_3085_ = v_isSharedCheck_3130_;
goto v_resetjp_3083_;
}
else
{
lean_inc(v_snd_3082_);
lean_dec(v_b_3074_);
v___x_3084_ = lean_box(0);
v_isShared_3085_ = v_isSharedCheck_3130_;
goto v_resetjp_3083_;
}
v_resetjp_3083_:
{
lean_object* v___x_3086_; lean_object* v_a_3088_; lean_object* v_a_3096_; 
v___x_3086_ = lean_box(0);
v_a_3096_ = lean_array_uget_borrowed(v_as_3071_, v_i_3073_);
if (!lean_is_scalar(v_a_3096_))
{
lean_object* v_val_3097_; lean_object* v_fst_3098_; lean_object* v_snd_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3129_; 
v_val_3097_ = lean_ctor_get(v_a_3096_, 0);
v_fst_3098_ = lean_ctor_get(v_snd_3082_, 0);
v_snd_3099_ = lean_ctor_get(v_snd_3082_, 1);
v_isSharedCheck_3129_ = !lean_is_exclusive(v_snd_3082_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_3101_ = v_snd_3082_;
v_isShared_3102_ = v_isSharedCheck_3129_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_snd_3099_);
lean_inc(v_fst_3098_);
lean_dec(v_snd_3082_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3129_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
uint8_t v___x_3103_; lean_object* v___x_3104_; 
v___x_3103_ = 0;
v___x_3104_ = l_Lean_LocalDecl_value_x3f(v_val_3097_, v___x_3103_);
if (lean_obj_tag(v___x_3104_) == 1)
{
lean_object* v_val_3105_; lean_object* v___x_3106_; 
v_val_3105_ = lean_ctor_get(v___x_3104_, 0);
lean_inc(v_val_3105_);
lean_dec_ref_known(v___x_3104_, 1);
v___x_3106_ = l_Lean_LocalDecl_type(v_val_3097_);
if (lean_ptr_tag(v___x_3106_) == 10)
{
lean_object* v_data_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; uint8_t v___x_3111_; uint8_t v___x_3112_; 
v_data_3107_ = lean_ctor_get(v___x_3106_, 0);
lean_inc(v_data_3107_);
lean_dec_ref_known(v___x_3106_, 2);
v___x_3108_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2));
v___x_3109_ = lean_unsigned_to_nat(2u);
v___x_3110_ = l_Lean_KVMap_getNat(v_data_3107_, v___x_3108_, v___x_3109_);
lean_dec(v_data_3107_);
v___x_3111_ = l_Lean_Elab_Tactic_Do_Uses_fromNat(v___x_3110_);
lean_dec(v___x_3110_);
v___x_3112_ = l_Lean_Elab_Tactic_Do_doNotDup(v___x_3111_, v_val_3105_, v_elimTrivial_3070_);
if (v___x_3112_ == 0)
{
lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3118_; 
v___x_3113_ = l_Lean_LocalDecl_fvarId(v_val_3097_);
v___x_3114_ = l_Lean_mkFVar(v___x_3113_);
v___x_3115_ = lean_array_push(v_fst_3098_, v___x_3114_);
v___x_3116_ = lean_array_push(v_snd_3099_, v_val_3105_);
if (v_isShared_3102_ == 0)
{
lean_ctor_set(v___x_3101_, 1, v___x_3116_);
lean_ctor_set(v___x_3101_, 0, v___x_3115_);
v___x_3118_ = v___x_3101_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v___x_3115_);
lean_ctor_set(v_reuseFailAlloc_3119_, 1, v___x_3116_);
v___x_3118_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
v_a_3088_ = v___x_3118_;
goto v___jp_3087_;
}
}
else
{
lean_object* v___x_3121_; 
lean_dec(v_val_3105_);
if (v_isShared_3102_ == 0)
{
v___x_3121_ = v___x_3101_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v_fst_3098_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v_snd_3099_);
v___x_3121_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
v_a_3088_ = v___x_3121_;
goto v___jp_3087_;
}
}
}
else
{
lean_object* v___x_3124_; 
lean_dec_ref(v___x_3106_);
lean_dec(v_val_3105_);
if (v_isShared_3102_ == 0)
{
v___x_3124_ = v___x_3101_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v_fst_3098_);
lean_ctor_set(v_reuseFailAlloc_3125_, 1, v_snd_3099_);
v___x_3124_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
v_a_3088_ = v___x_3124_;
goto v___jp_3087_;
}
}
}
else
{
lean_object* v___x_3127_; 
lean_dec(v___x_3104_);
if (v_isShared_3102_ == 0)
{
v___x_3127_ = v___x_3101_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v_fst_3098_);
lean_ctor_set(v_reuseFailAlloc_3128_, 1, v_snd_3099_);
v___x_3127_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
v_a_3088_ = v___x_3127_;
goto v___jp_3087_;
}
}
}
}
else
{
v_a_3088_ = v_snd_3082_;
goto v___jp_3087_;
}
v___jp_3087_:
{
lean_object* v___x_3090_; 
if (v_isShared_3085_ == 0)
{
lean_ctor_set(v___x_3084_, 1, v_a_3088_);
lean_ctor_set(v___x_3084_, 0, v___x_3086_);
v___x_3090_ = v___x_3084_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v___x_3086_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v_a_3088_);
v___x_3090_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
size_t v___x_3091_; size_t v___x_3092_; 
v___x_3091_ = ((size_t)1ULL);
v___x_3092_ = lean_usize_add(v_i_3073_, v___x_3091_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___redArg(v_elimTrivial_3070_, v_as_3071_, v_sz_3072_, v___x_3092_, v___x_3090_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1___boxed(lean_object* v_elimTrivial_3132_, lean_object* v_as_3133_, lean_object* v_sz_3134_, lean_object* v_i_3135_, lean_object* v_b_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_){
_start:
{
uint8_t v_elimTrivial_boxed_3142_; size_t v_sz_boxed_3143_; size_t v_i_boxed_3144_; lean_object* v_res_3145_; 
v_elimTrivial_boxed_3142_ = lean_unbox(v_elimTrivial_3132_);
v_sz_boxed_3143_ = lean_unbox_usize(v_sz_3134_);
lean_dec(v_sz_3134_);
v_i_boxed_3144_ = lean_unbox_usize(v_i_3135_);
lean_dec(v_i_3135_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1(v_elimTrivial_boxed_3142_, v_as_3133_, v_sz_boxed_3143_, v_i_boxed_3144_, v_b_3136_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_);
v_res_3145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3145_, 0, _res.v0);
}
lean_dec(v___y_3140_);
lean_dec_ref(v___y_3139_);
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
lean_dec_ref(v_as_3133_);
return v_res_3145_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___redArg(uint8_t v_elimTrivial_3146_, lean_object* v_as_3147_, size_t v_sz_3148_, size_t v_i_3149_, lean_object* v_b_3150_){
_start:
{
uint8_t v___x_3152_; 
v___x_3152_ = lean_usize_dec_lt(v_i_3149_, v_sz_3148_);
if (v___x_3152_ == 0)
{
uint8_t v_tag_3153_; 
v_tag_3153_ = 0;
struct lean_results_1 _res = {v_b_3150_, v_tag_3153_};
return _res;
}
else
{
lean_object* v_snd_3154_; lean_object* v___x_3156_; uint8_t v_isShared_3157_; uint8_t v_isSharedCheck_3202_; 
v_snd_3154_ = lean_ctor_get(v_b_3150_, 1);
v_isSharedCheck_3202_ = !lean_is_exclusive(v_b_3150_);
if (v_isSharedCheck_3202_ == 0)
{
lean_object* v_unused_3203_; 
v_unused_3203_ = lean_ctor_get(v_b_3150_, 0);
lean_dec(v_unused_3203_);
v___x_3156_ = v_b_3150_;
v_isShared_3157_ = v_isSharedCheck_3202_;
goto v_resetjp_3155_;
}
else
{
lean_inc(v_snd_3154_);
lean_dec(v_b_3150_);
v___x_3156_ = lean_box(0);
v_isShared_3157_ = v_isSharedCheck_3202_;
goto v_resetjp_3155_;
}
v_resetjp_3155_:
{
lean_object* v___x_3158_; lean_object* v_a_3160_; lean_object* v_a_3168_; 
v___x_3158_ = lean_box(0);
v_a_3168_ = lean_array_uget_borrowed(v_as_3147_, v_i_3149_);
if (!lean_is_scalar(v_a_3168_))
{
lean_object* v_val_3169_; lean_object* v_fst_3170_; lean_object* v_snd_3171_; lean_object* v___x_3173_; uint8_t v_isShared_3174_; uint8_t v_isSharedCheck_3201_; 
v_val_3169_ = lean_ctor_get(v_a_3168_, 0);
v_fst_3170_ = lean_ctor_get(v_snd_3154_, 0);
v_snd_3171_ = lean_ctor_get(v_snd_3154_, 1);
v_isSharedCheck_3201_ = !lean_is_exclusive(v_snd_3154_);
if (v_isSharedCheck_3201_ == 0)
{
v___x_3173_ = v_snd_3154_;
v_isShared_3174_ = v_isSharedCheck_3201_;
goto v_resetjp_3172_;
}
else
{
lean_inc(v_snd_3171_);
lean_inc(v_fst_3170_);
lean_dec(v_snd_3154_);
v___x_3173_ = lean_box(0);
v_isShared_3174_ = v_isSharedCheck_3201_;
goto v_resetjp_3172_;
}
v_resetjp_3172_:
{
uint8_t v___x_3175_; lean_object* v___x_3176_; 
v___x_3175_ = 0;
v___x_3176_ = l_Lean_LocalDecl_value_x3f(v_val_3169_, v___x_3175_);
if (lean_obj_tag(v___x_3176_) == 1)
{
lean_object* v_val_3177_; lean_object* v___x_3178_; 
v_val_3177_ = lean_ctor_get(v___x_3176_, 0);
lean_inc(v_val_3177_);
lean_dec_ref_known(v___x_3176_, 1);
v___x_3178_ = l_Lean_LocalDecl_type(v_val_3169_);
if (lean_ptr_tag(v___x_3178_) == 10)
{
lean_object* v_data_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; uint8_t v___x_3183_; uint8_t v___x_3184_; 
v_data_3179_ = lean_ctor_get(v___x_3178_, 0);
lean_inc(v_data_3179_);
lean_dec_ref_known(v___x_3178_, 2);
v___x_3180_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2));
v___x_3181_ = lean_unsigned_to_nat(2u);
v___x_3182_ = l_Lean_KVMap_getNat(v_data_3179_, v___x_3180_, v___x_3181_);
lean_dec(v_data_3179_);
v___x_3183_ = l_Lean_Elab_Tactic_Do_Uses_fromNat(v___x_3182_);
lean_dec(v___x_3182_);
v___x_3184_ = l_Lean_Elab_Tactic_Do_doNotDup(v___x_3183_, v_val_3177_, v_elimTrivial_3146_);
if (v___x_3184_ == 0)
{
lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3190_; 
v___x_3185_ = l_Lean_LocalDecl_fvarId(v_val_3169_);
v___x_3186_ = l_Lean_mkFVar(v___x_3185_);
v___x_3187_ = lean_array_push(v_fst_3170_, v___x_3186_);
v___x_3188_ = lean_array_push(v_snd_3171_, v_val_3177_);
if (v_isShared_3174_ == 0)
{
lean_ctor_set(v___x_3173_, 1, v___x_3188_);
lean_ctor_set(v___x_3173_, 0, v___x_3187_);
v___x_3190_ = v___x_3173_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v___x_3187_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v___x_3188_);
v___x_3190_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
v_a_3160_ = v___x_3190_;
goto v___jp_3159_;
}
}
else
{
lean_object* v___x_3193_; 
lean_dec(v_val_3177_);
if (v_isShared_3174_ == 0)
{
v___x_3193_ = v___x_3173_;
goto v_reusejp_3192_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v_fst_3170_);
lean_ctor_set(v_reuseFailAlloc_3194_, 1, v_snd_3171_);
v___x_3193_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3192_;
}
v_reusejp_3192_:
{
v_a_3160_ = v___x_3193_;
goto v___jp_3159_;
}
}
}
else
{
lean_object* v___x_3196_; 
lean_dec_ref(v___x_3178_);
lean_dec(v_val_3177_);
if (v_isShared_3174_ == 0)
{
v___x_3196_ = v___x_3173_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v_fst_3170_);
lean_ctor_set(v_reuseFailAlloc_3197_, 1, v_snd_3171_);
v___x_3196_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
v_a_3160_ = v___x_3196_;
goto v___jp_3159_;
}
}
}
else
{
lean_object* v___x_3199_; 
lean_dec(v___x_3176_);
if (v_isShared_3174_ == 0)
{
v___x_3199_ = v___x_3173_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_fst_3170_);
lean_ctor_set(v_reuseFailAlloc_3200_, 1, v_snd_3171_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
v_a_3160_ = v___x_3199_;
goto v___jp_3159_;
}
}
}
}
else
{
v_a_3160_ = v_snd_3154_;
goto v___jp_3159_;
}
v___jp_3159_:
{
lean_object* v___x_3162_; 
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v_a_3160_);
lean_ctor_set(v___x_3156_, 0, v___x_3158_);
v___x_3162_ = v___x_3156_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v___x_3158_);
lean_ctor_set(v_reuseFailAlloc_3167_, 1, v_a_3160_);
v___x_3162_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
size_t v___x_3163_; size_t v___x_3164_; 
v___x_3163_ = ((size_t)1ULL);
v___x_3164_ = lean_usize_add(v_i_3149_, v___x_3163_);
v_i_3149_ = v___x_3164_;
v_b_3150_ = v___x_3162_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___redArg___boxed(lean_object* v_elimTrivial_3204_, lean_object* v_as_3205_, lean_object* v_sz_3206_, lean_object* v_i_3207_, lean_object* v_b_3208_, lean_object* v___y_3209_){
_start:
{
uint8_t v_elimTrivial_boxed_3210_; size_t v_sz_boxed_3211_; size_t v_i_boxed_3212_; lean_object* v_res_3213_; 
v_elimTrivial_boxed_3210_ = lean_unbox(v_elimTrivial_3204_);
v_sz_boxed_3211_ = lean_unbox_usize(v_sz_3206_);
lean_dec(v_sz_3206_);
v_i_boxed_3212_ = lean_unbox_usize(v_i_3207_);
lean_dec(v_i_3207_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___redArg(v_elimTrivial_boxed_3210_, v_as_3205_, v_sz_boxed_3211_, v_i_boxed_3212_, v_b_3208_);
v_res_3213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3213_, 0, _res.v0);
}
lean_dec_ref(v_as_3205_);
return v_res_3213_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3(uint8_t v_elimTrivial_3214_, lean_object* v_as_3215_, size_t v_sz_3216_, size_t v_i_3217_, lean_object* v_b_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_){
_start:
{
uint8_t v___x_3224_; 
v___x_3224_ = lean_usize_dec_lt(v_i_3217_, v_sz_3216_);
if (v___x_3224_ == 0)
{
uint8_t v_tag_3225_; 
v_tag_3225_ = 0;
struct lean_results_1 _res = {v_b_3218_, v_tag_3225_};
return _res;
}
else
{
lean_object* v_snd_3226_; lean_object* v___x_3228_; uint8_t v_isShared_3229_; uint8_t v_isSharedCheck_3274_; 
v_snd_3226_ = lean_ctor_get(v_b_3218_, 1);
v_isSharedCheck_3274_ = !lean_is_exclusive(v_b_3218_);
if (v_isSharedCheck_3274_ == 0)
{
lean_object* v_unused_3275_; 
v_unused_3275_ = lean_ctor_get(v_b_3218_, 0);
lean_dec(v_unused_3275_);
v___x_3228_ = v_b_3218_;
v_isShared_3229_ = v_isSharedCheck_3274_;
goto v_resetjp_3227_;
}
else
{
lean_inc(v_snd_3226_);
lean_dec(v_b_3218_);
v___x_3228_ = lean_box(0);
v_isShared_3229_ = v_isSharedCheck_3274_;
goto v_resetjp_3227_;
}
v_resetjp_3227_:
{
lean_object* v___x_3230_; lean_object* v_a_3232_; lean_object* v_a_3240_; 
v___x_3230_ = lean_box(0);
v_a_3240_ = lean_array_uget_borrowed(v_as_3215_, v_i_3217_);
if (!lean_is_scalar(v_a_3240_))
{
lean_object* v_val_3241_; lean_object* v_fst_3242_; lean_object* v_snd_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3273_; 
v_val_3241_ = lean_ctor_get(v_a_3240_, 0);
v_fst_3242_ = lean_ctor_get(v_snd_3226_, 0);
v_snd_3243_ = lean_ctor_get(v_snd_3226_, 1);
v_isSharedCheck_3273_ = !lean_is_exclusive(v_snd_3226_);
if (v_isSharedCheck_3273_ == 0)
{
v___x_3245_ = v_snd_3226_;
v_isShared_3246_ = v_isSharedCheck_3273_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_snd_3243_);
lean_inc(v_fst_3242_);
lean_dec(v_snd_3226_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3273_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
uint8_t v___x_3247_; lean_object* v___x_3248_; 
v___x_3247_ = 0;
v___x_3248_ = l_Lean_LocalDecl_value_x3f(v_val_3241_, v___x_3247_);
if (lean_obj_tag(v___x_3248_) == 1)
{
lean_object* v_val_3249_; lean_object* v___x_3250_; 
v_val_3249_ = lean_ctor_get(v___x_3248_, 0);
lean_inc(v_val_3249_);
lean_dec_ref_known(v___x_3248_, 1);
v___x_3250_ = l_Lean_LocalDecl_type(v_val_3241_);
if (lean_ptr_tag(v___x_3250_) == 10)
{
lean_object* v_data_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; uint8_t v___x_3255_; uint8_t v___x_3256_; 
v_data_3251_ = lean_ctor_get(v___x_3250_, 0);
lean_inc(v_data_3251_);
lean_dec_ref_known(v___x_3250_, 2);
v___x_3252_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_countUsesDecl___closed__2));
v___x_3253_ = lean_unsigned_to_nat(2u);
v___x_3254_ = l_Lean_KVMap_getNat(v_data_3251_, v___x_3252_, v___x_3253_);
lean_dec(v_data_3251_);
v___x_3255_ = l_Lean_Elab_Tactic_Do_Uses_fromNat(v___x_3254_);
lean_dec(v___x_3254_);
v___x_3256_ = l_Lean_Elab_Tactic_Do_doNotDup(v___x_3255_, v_val_3249_, v_elimTrivial_3214_);
if (v___x_3256_ == 0)
{
lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3262_; 
v___x_3257_ = l_Lean_LocalDecl_fvarId(v_val_3241_);
v___x_3258_ = l_Lean_mkFVar(v___x_3257_);
v___x_3259_ = lean_array_push(v_fst_3242_, v___x_3258_);
v___x_3260_ = lean_array_push(v_snd_3243_, v_val_3249_);
if (v_isShared_3246_ == 0)
{
lean_ctor_set(v___x_3245_, 1, v___x_3260_);
lean_ctor_set(v___x_3245_, 0, v___x_3259_);
v___x_3262_ = v___x_3245_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3263_; 
v_reuseFailAlloc_3263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3263_, 0, v___x_3259_);
lean_ctor_set(v_reuseFailAlloc_3263_, 1, v___x_3260_);
v___x_3262_ = v_reuseFailAlloc_3263_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
v_a_3232_ = v___x_3262_;
goto v___jp_3231_;
}
}
else
{
lean_object* v___x_3265_; 
lean_dec(v_val_3249_);
if (v_isShared_3246_ == 0)
{
v___x_3265_ = v___x_3245_;
goto v_reusejp_3264_;
}
else
{
lean_object* v_reuseFailAlloc_3266_; 
v_reuseFailAlloc_3266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3266_, 0, v_fst_3242_);
lean_ctor_set(v_reuseFailAlloc_3266_, 1, v_snd_3243_);
v___x_3265_ = v_reuseFailAlloc_3266_;
goto v_reusejp_3264_;
}
v_reusejp_3264_:
{
v_a_3232_ = v___x_3265_;
goto v___jp_3231_;
}
}
}
else
{
lean_object* v___x_3268_; 
lean_dec_ref(v___x_3250_);
lean_dec(v_val_3249_);
if (v_isShared_3246_ == 0)
{
v___x_3268_ = v___x_3245_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v_fst_3242_);
lean_ctor_set(v_reuseFailAlloc_3269_, 1, v_snd_3243_);
v___x_3268_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
v_a_3232_ = v___x_3268_;
goto v___jp_3231_;
}
}
}
else
{
lean_object* v___x_3271_; 
lean_dec(v___x_3248_);
if (v_isShared_3246_ == 0)
{
v___x_3271_ = v___x_3245_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3272_; 
v_reuseFailAlloc_3272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3272_, 0, v_fst_3242_);
lean_ctor_set(v_reuseFailAlloc_3272_, 1, v_snd_3243_);
v___x_3271_ = v_reuseFailAlloc_3272_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
v_a_3232_ = v___x_3271_;
goto v___jp_3231_;
}
}
}
}
else
{
v_a_3232_ = v_snd_3226_;
goto v___jp_3231_;
}
v___jp_3231_:
{
lean_object* v___x_3234_; 
if (v_isShared_3229_ == 0)
{
lean_ctor_set(v___x_3228_, 1, v_a_3232_);
lean_ctor_set(v___x_3228_, 0, v___x_3230_);
v___x_3234_ = v___x_3228_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v___x_3230_);
lean_ctor_set(v_reuseFailAlloc_3239_, 1, v_a_3232_);
v___x_3234_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
size_t v___x_3235_; size_t v___x_3236_; 
v___x_3235_ = ((size_t)1ULL);
v___x_3236_ = lean_usize_add(v_i_3217_, v___x_3235_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___redArg(v_elimTrivial_3214_, v_as_3215_, v_sz_3216_, v___x_3236_, v___x_3234_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3___boxed(lean_object* v_elimTrivial_3276_, lean_object* v_as_3277_, lean_object* v_sz_3278_, lean_object* v_i_3279_, lean_object* v_b_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_){
_start:
{
uint8_t v_elimTrivial_boxed_3286_; size_t v_sz_boxed_3287_; size_t v_i_boxed_3288_; lean_object* v_res_3289_; 
v_elimTrivial_boxed_3286_ = lean_unbox(v_elimTrivial_3276_);
v_sz_boxed_3287_ = lean_unbox_usize(v_sz_3278_);
lean_dec(v_sz_3278_);
v_i_boxed_3288_ = lean_unbox_usize(v_i_3279_);
lean_dec(v_i_3279_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3(v_elimTrivial_boxed_3286_, v_as_3277_, v_sz_boxed_3287_, v_i_boxed_3288_, v_b_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_);
v_res_3289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3289_, 0, _res.v0);
}
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec_ref(v_as_3277_);
return v_res_3289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0(lean_object* v_init_3290_, uint8_t v_elimTrivial_3291_, lean_object* v_n_3292_, lean_object* v_b_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_){
_start:
{
if (lean_ptr_tag(v_n_3292_) == 0)
{
lean_object* v_cs_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; size_t v_sz_3302_; size_t v___x_3303_; lean_object* v___y_3304_; uint8_t v___y_3305_; 
v_cs_3299_ = lean_ctor_get(v_n_3292_, 0);
v___x_3300_ = lean_box(0);
v___x_3301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3301_, 0, v___x_3300_);
lean_ctor_set(v___x_3301_, 1, v_b_3293_);
v_sz_3302_ = lean_array_size(v_cs_3299_);
v___x_3303_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__2(v_init_3290_, v_elimTrivial_3291_, v_cs_3299_, v_sz_3302_, v___x_3303_, v___x_3301_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_);
v___y_3304_ = _res.v0;
v___y_3305_ = _res.v1;
}
if (v___y_3305_ == 0)
{
lean_object* v_fst_3306_; 
v_fst_3306_ = lean_ctor_get(v___y_3304_, 0);
if (!lean_is_scalar(v_fst_3306_))
{
lean_object* v_val_3310_; uint8_t v_tag_3311_; 
lean_inc_ref(v_fst_3306_);
lean_dec(v___y_3304_);
v_val_3310_ = lean_ctor_get(v_fst_3306_, 0);
lean_inc(v_val_3310_);
lean_dec_ref_known(v_fst_3306_, 1);
v_tag_3311_ = 0;
struct lean_results_1 _res = {v_val_3310_, v_tag_3311_};
return _res;
}
else
{
lean_object* v_snd_3307_; lean_object* v___x_3308_; uint8_t v_tag_3309_; 
v_snd_3307_ = lean_ctor_get(v___y_3304_, 1);
lean_inc(v_snd_3307_);
lean_dec(v___y_3304_);
v___x_3308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3308_, 0, v_snd_3307_);
v_tag_3309_ = 0;
struct lean_results_1 _res = {v___x_3308_, v_tag_3309_};
return _res;
}
}
else
{
uint8_t v_tag_3312_; 
v_tag_3312_ = 1;
struct lean_results_1 _res = {v___y_3304_, v_tag_3312_};
return _res;
}
}
else
{
lean_object* v_vs_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; size_t v_sz_3316_; size_t v___x_3317_; lean_object* v___y_3318_; uint8_t v___y_3319_; 
v_vs_3313_ = lean_ctor_get(v_n_3292_, 0);
v___x_3314_ = lean_box(0);
v___x_3315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3315_, 0, v___x_3314_);
lean_ctor_set(v___x_3315_, 1, v_b_3293_);
v_sz_3316_ = lean_array_size(v_vs_3313_);
v___x_3317_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3(v_elimTrivial_3291_, v_vs_3313_, v_sz_3316_, v___x_3317_, v___x_3315_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_);
v___y_3318_ = _res.v0;
v___y_3319_ = _res.v1;
}
if (v___y_3319_ == 0)
{
lean_object* v_fst_3320_; 
v_fst_3320_ = lean_ctor_get(v___y_3318_, 0);
if (!lean_is_scalar(v_fst_3320_))
{
lean_object* v_val_3324_; uint8_t v_tag_3325_; 
lean_inc_ref(v_fst_3320_);
lean_dec(v___y_3318_);
v_val_3324_ = lean_ctor_get(v_fst_3320_, 0);
lean_inc(v_val_3324_);
lean_dec_ref_known(v_fst_3320_, 1);
v_tag_3325_ = 0;
struct lean_results_1 _res = {v_val_3324_, v_tag_3325_};
return _res;
}
else
{
lean_object* v_snd_3321_; lean_object* v___x_3322_; uint8_t v_tag_3323_; 
v_snd_3321_ = lean_ctor_get(v___y_3318_, 1);
lean_inc(v_snd_3321_);
lean_dec(v___y_3318_);
v___x_3322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3322_, 0, v_snd_3321_);
v_tag_3323_ = 0;
struct lean_results_1 _res = {v___x_3322_, v_tag_3323_};
return _res;
}
}
else
{
uint8_t v_tag_3326_; 
v_tag_3326_ = 1;
struct lean_results_1 _res = {v___y_3318_, v_tag_3326_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__2(lean_object* v_init_3327_, uint8_t v_elimTrivial_3328_, lean_object* v_as_3329_, size_t v_sz_3330_, size_t v_i_3331_, lean_object* v_b_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_){
_start:
{
uint8_t v___x_3338_; 
v___x_3338_ = lean_usize_dec_lt(v_i_3331_, v_sz_3330_);
if (v___x_3338_ == 0)
{
uint8_t v_tag_3339_; 
v_tag_3339_ = 0;
struct lean_results_1 _res = {v_b_3332_, v_tag_3339_};
return _res;
}
else
{
lean_object* v_snd_3340_; lean_object* v___x_3342_; uint8_t v_isShared_3343_; uint8_t v_isSharedCheck_3362_; 
v_snd_3340_ = lean_ctor_get(v_b_3332_, 1);
v_isSharedCheck_3362_ = !lean_is_exclusive(v_b_3332_);
if (v_isSharedCheck_3362_ == 0)
{
lean_object* v_unused_3363_; 
v_unused_3363_ = lean_ctor_get(v_b_3332_, 0);
lean_dec(v_unused_3363_);
v___x_3342_ = v_b_3332_;
v_isShared_3343_ = v_isSharedCheck_3362_;
goto v_resetjp_3341_;
}
else
{
lean_inc(v_snd_3340_);
lean_dec(v_b_3332_);
v___x_3342_ = lean_box(0);
v_isShared_3343_ = v_isSharedCheck_3362_;
goto v_resetjp_3341_;
}
v_resetjp_3341_:
{
lean_object* v___x_3344_; lean_object* v_a_3345_; lean_object* v___y_3346_; uint8_t v___y_3347_; 
v___x_3344_ = lean_box(0);
v_a_3345_ = lean_array_uget_borrowed(v_as_3329_, v_i_3331_);
lean_inc(v_snd_3340_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0(v_init_3327_, v_elimTrivial_3328_, v_a_3345_, v_snd_3340_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_);
v___y_3346_ = _res.v0;
v___y_3347_ = _res.v1;
}
if (v___y_3347_ == 0)
{
if (lean_obj_tag(v___y_3346_) == 0)
{
lean_object* v___x_3348_; lean_object* v___x_3350_; 
v___x_3348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3348_, 0, v___y_3346_);
if (v_isShared_3343_ == 0)
{
lean_ctor_set(v___x_3342_, 0, v___x_3348_);
v___x_3350_ = v___x_3342_;
goto v_reusejp_3349_;
}
else
{
lean_object* v_reuseFailAlloc_3352_; 
v_reuseFailAlloc_3352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3352_, 0, v___x_3348_);
lean_ctor_set(v_reuseFailAlloc_3352_, 1, v_snd_3340_);
v___x_3350_ = v_reuseFailAlloc_3352_;
goto v_reusejp_3349_;
}
v_reusejp_3349_:
{
uint8_t v_tag_3351_; 
v_tag_3351_ = 0;
struct lean_results_1 _res = {v___x_3350_, v_tag_3351_};
return _res;
}
}
else
{
lean_object* v_a_3353_; lean_object* v___x_3355_; 
lean_dec(v_snd_3340_);
v_a_3353_ = lean_ctor_get(v___y_3346_, 0);
lean_inc(v_a_3353_);
lean_dec_ref_known(v___y_3346_, 1);
if (v_isShared_3343_ == 0)
{
lean_ctor_set(v___x_3342_, 1, v_a_3353_);
lean_ctor_set(v___x_3342_, 0, v___x_3344_);
v___x_3355_ = v___x_3342_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3360_; 
v_reuseFailAlloc_3360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3360_, 0, v___x_3344_);
lean_ctor_set(v_reuseFailAlloc_3360_, 1, v_a_3353_);
v___x_3355_ = v_reuseFailAlloc_3360_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
size_t v___x_3356_; size_t v___x_3357_; 
v___x_3356_ = ((size_t)1ULL);
v___x_3357_ = lean_usize_add(v_i_3331_, v___x_3356_);
v_i_3331_ = v___x_3357_;
v_b_3332_ = v___x_3355_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3361_; 
lean_del_object(v___x_3342_);
lean_dec(v_snd_3340_);
v_tag_3361_ = 1;
struct lean_results_1 _res = {v___y_3346_, v_tag_3361_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__2___boxed(lean_object* v_init_3364_, lean_object* v_elimTrivial_3365_, lean_object* v_as_3366_, lean_object* v_sz_3367_, lean_object* v_i_3368_, lean_object* v_b_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_){
_start:
{
uint8_t v_elimTrivial_boxed_3375_; size_t v_sz_boxed_3376_; size_t v_i_boxed_3377_; lean_object* v_res_3378_; 
v_elimTrivial_boxed_3375_ = lean_unbox(v_elimTrivial_3365_);
v_sz_boxed_3376_ = lean_unbox_usize(v_sz_3367_);
lean_dec(v_sz_3367_);
v_i_boxed_3377_ = lean_unbox_usize(v_i_3368_);
lean_dec(v_i_3368_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__2(v_init_3364_, v_elimTrivial_boxed_3375_, v_as_3366_, v_sz_boxed_3376_, v_i_boxed_3377_, v_b_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_);
v_res_3378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3378_, 0, _res.v0);
}
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec_ref(v___y_3370_);
lean_dec_ref(v_as_3366_);
lean_dec_ref(v_init_3364_);
return v_res_3378_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0___boxed(lean_object* v_init_3379_, lean_object* v_elimTrivial_3380_, lean_object* v_n_3381_, lean_object* v_b_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_){
_start:
{
uint8_t v_elimTrivial_boxed_3388_; lean_object* v_res_3389_; 
v_elimTrivial_boxed_3388_ = lean_unbox(v_elimTrivial_3380_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0(v_init_3379_, v_elimTrivial_boxed_3388_, v_n_3381_, v_b_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_);
v_res_3389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3389_, 0, _res.v0);
}
lean_dec(v___y_3386_);
lean_dec_ref(v___y_3385_);
lean_dec(v___y_3384_);
lean_dec_ref(v___y_3383_);
lean_dec_ref(v_n_3381_);
lean_dec_ref(v_init_3379_);
return v_res_3389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0(uint8_t v_elimTrivial_3390_, lean_object* v_t_3391_, lean_object* v_init_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_){
_start:
{
lean_object* v_root_3398_; lean_object* v_tail_3399_; lean_object* v___y_3400_; uint8_t v___y_3401_; 
v_root_3398_ = lean_ctor_get(v_t_3391_, 0);
v_tail_3399_ = lean_ctor_get(v_t_3391_, 1);
lean_inc_ref(v_init_3392_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0(v_init_3392_, v_elimTrivial_3390_, v_root_3398_, v_init_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
v___y_3400_ = _res.v0;
v___y_3401_ = _res.v1;
}
lean_dec_ref(v_init_3392_);
if (v___y_3401_ == 0)
{
if (lean_obj_tag(v___y_3400_) == 0)
{
lean_object* v_a_3402_; uint8_t v_tag_3403_; 
v_a_3402_ = lean_ctor_get(v___y_3400_, 0);
lean_inc(v_a_3402_);
lean_dec_ref_known(v___y_3400_, 1);
v_tag_3403_ = 0;
struct lean_results_1 _res = {v_a_3402_, v_tag_3403_};
return _res;
}
else
{
lean_object* v_a_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; size_t v_sz_3407_; size_t v___x_3408_; lean_object* v___y_3409_; uint8_t v___y_3410_; 
v_a_3404_ = lean_ctor_get(v___y_3400_, 0);
lean_inc(v_a_3404_);
lean_dec_ref_known(v___y_3400_, 1);
v___x_3405_ = lean_box(0);
v___x_3406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3406_, 0, v___x_3405_);
lean_ctor_set(v___x_3406_, 1, v_a_3404_);
v_sz_3407_ = lean_array_size(v_tail_3399_);
v___x_3408_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1(v_elimTrivial_3390_, v_tail_3399_, v_sz_3407_, v___x_3408_, v___x_3406_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
v___y_3409_ = _res.v0;
v___y_3410_ = _res.v1;
}
if (v___y_3410_ == 0)
{
lean_object* v_fst_3411_; 
v_fst_3411_ = lean_ctor_get(v___y_3409_, 0);
if (!lean_is_scalar(v_fst_3411_))
{
lean_object* v_val_3414_; uint8_t v_tag_3415_; 
lean_inc_ref(v_fst_3411_);
lean_dec(v___y_3409_);
v_val_3414_ = lean_ctor_get(v_fst_3411_, 0);
lean_inc(v_val_3414_);
lean_dec_ref_known(v_fst_3411_, 1);
v_tag_3415_ = 0;
struct lean_results_1 _res = {v_val_3414_, v_tag_3415_};
return _res;
}
else
{
lean_object* v_snd_3412_; uint8_t v_tag_3413_; 
v_snd_3412_ = lean_ctor_get(v___y_3409_, 1);
lean_inc(v_snd_3412_);
lean_dec(v___y_3409_);
v_tag_3413_ = 0;
struct lean_results_1 _res = {v_snd_3412_, v_tag_3413_};
return _res;
}
}
else
{
uint8_t v_tag_3416_; 
v_tag_3416_ = 1;
struct lean_results_1 _res = {v___y_3409_, v_tag_3416_};
return _res;
}
}
}
else
{
uint8_t v_tag_3417_; 
v_tag_3417_ = 1;
struct lean_results_1 _res = {v___y_3400_, v_tag_3417_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0___boxed(lean_object* v_elimTrivial_3418_, lean_object* v_t_3419_, lean_object* v_init_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_){
_start:
{
uint8_t v_elimTrivial_boxed_3426_; lean_object* v_res_3427_; 
v_elimTrivial_boxed_3426_ = lean_unbox(v_elimTrivial_3418_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0(v_elimTrivial_boxed_3426_, v_t_3419_, v_init_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_);
v_res_3427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3427_, 0, _res.v0);
}
lean_dec(v___y_3424_);
lean_dec_ref(v___y_3423_);
lean_dec(v___y_3422_);
lean_dec_ref(v___y_3421_);
lean_dec_ref(v_t_3419_);
return v_res_3427_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_elimLets_spec__2(lean_object* v_as_3428_, size_t v_sz_3429_, size_t v_i_3430_, lean_object* v_b_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_){
_start:
{
uint8_t v___x_3437_; 
v___x_3437_ = lean_usize_dec_lt(v_i_3430_, v_sz_3429_);
if (v___x_3437_ == 0)
{
uint8_t v_tag_3438_; 
v_tag_3438_ = 0;
struct lean_results_1 _res = {v_b_3431_, v_tag_3438_};
return _res;
}
else
{
lean_object* v_a_3439_; lean_object* v___x_3440_; lean_object* v___y_3441_; uint8_t v___y_3442_; 
v_a_3439_ = lean_array_uget_borrowed(v_as_3428_, v_i_3430_);
v___x_3440_ = l_Lean_Expr_fvarId_x21(v_a_3439_);
{
struct lean_results_1 _res = l_Lean_MVarId_tryClear(v_b_3431_, v___x_3440_, v___y_3432_, v___y_3433_, v___y_3434_, v___y_3435_);
v___y_3441_ = _res.v0;
v___y_3442_ = _res.v1;
}
if (v___y_3442_ == 0)
{
size_t v___x_3443_; size_t v___x_3444_; 
v___x_3443_ = ((size_t)1ULL);
v___x_3444_ = lean_usize_add(v_i_3430_, v___x_3443_);
v_i_3430_ = v___x_3444_;
v_b_3431_ = v___y_3441_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3441_, v___y_3442_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_elimLets_spec__2___boxed(lean_object* v_as_3447_, lean_object* v_sz_3448_, lean_object* v_i_3449_, lean_object* v_b_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_){
_start:
{
size_t v_sz_boxed_3456_; size_t v_i_boxed_3457_; lean_object* v_res_3458_; 
v_sz_boxed_3456_ = lean_unbox_usize(v_sz_3448_);
lean_dec(v_sz_3448_);
v_i_boxed_3457_ = lean_unbox_usize(v_i_3449_);
lean_dec(v_i_3449_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_elimLets_spec__2(v_as_3447_, v_sz_boxed_3456_, v_i_boxed_3457_, v_b_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_);
v_res_3458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3458_, 0, _res.v0);
}
lean_dec(v___y_3454_);
lean_dec_ref(v___y_3453_);
lean_dec(v___y_3452_);
lean_dec_ref(v___y_3451_);
lean_dec_ref(v_as_3447_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11_spec__12___redArg(lean_object* v_x_3459_, lean_object* v_x_3460_, lean_object* v_x_3461_, lean_object* v_x_3462_){
_start:
{
lean_object* v_ks_3463_; lean_object* v_vs_3464_; lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3488_; 
v_ks_3463_ = lean_ctor_get(v_x_3459_, 0);
v_vs_3464_ = lean_ctor_get(v_x_3459_, 1);
v_isSharedCheck_3488_ = !lean_is_exclusive(v_x_3459_);
if (v_isSharedCheck_3488_ == 0)
{
v___x_3466_ = v_x_3459_;
v_isShared_3467_ = v_isSharedCheck_3488_;
goto v_resetjp_3465_;
}
else
{
lean_inc(v_vs_3464_);
lean_inc(v_ks_3463_);
lean_dec(v_x_3459_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3488_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v___x_3468_; uint8_t v___x_3469_; 
v___x_3468_ = lean_array_get_size(v_ks_3463_);
v___x_3469_ = lean_nat_dec_lt(v_x_3460_, v___x_3468_);
if (v___x_3469_ == 0)
{
lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3473_; 
lean_dec(v_x_3460_);
v___x_3470_ = lean_array_push(v_ks_3463_, v_x_3461_);
v___x_3471_ = lean_array_push(v_vs_3464_, v_x_3462_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 1, v___x_3471_);
lean_ctor_set(v___x_3466_, 0, v___x_3470_);
v___x_3473_ = v___x_3466_;
goto v_reusejp_3472_;
}
else
{
lean_object* v_reuseFailAlloc_3474_; 
v_reuseFailAlloc_3474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3474_, 0, v___x_3470_);
lean_ctor_set(v_reuseFailAlloc_3474_, 1, v___x_3471_);
v___x_3473_ = v_reuseFailAlloc_3474_;
goto v_reusejp_3472_;
}
v_reusejp_3472_:
{
return v___x_3473_;
}
}
else
{
lean_object* v_k_x27_3475_; uint8_t v___x_3476_; 
v_k_x27_3475_ = lean_array_fget_borrowed(v_ks_3463_, v_x_3460_);
v___x_3476_ = l_Lean_instBEqMVarId_beq(v_x_3461_, v_k_x27_3475_);
if (v___x_3476_ == 0)
{
lean_object* v___x_3478_; 
if (v_isShared_3467_ == 0)
{
v___x_3478_ = v___x_3466_;
goto v_reusejp_3477_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_ks_3463_);
lean_ctor_set(v_reuseFailAlloc_3482_, 1, v_vs_3464_);
v___x_3478_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3477_;
}
v_reusejp_3477_:
{
lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3479_ = lean_unsigned_to_nat(1u);
v___x_3480_ = lean_nat_add(v_x_3460_, v___x_3479_);
lean_dec(v_x_3460_);
v_x_3459_ = v___x_3478_;
v_x_3460_ = v___x_3480_;
goto _start;
}
}
else
{
lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3486_; 
v___x_3483_ = lean_array_fset(v_ks_3463_, v_x_3460_, v_x_3461_);
v___x_3484_ = lean_array_fset(v_vs_3464_, v_x_3460_, v_x_3462_);
lean_dec(v_x_3460_);
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 1, v___x_3484_);
lean_ctor_set(v___x_3466_, 0, v___x_3483_);
v___x_3486_ = v___x_3466_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3487_; 
v_reuseFailAlloc_3487_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3487_, 0, v___x_3483_);
lean_ctor_set(v_reuseFailAlloc_3487_, 1, v___x_3484_);
v___x_3486_ = v_reuseFailAlloc_3487_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
return v___x_3486_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11___redArg(lean_object* v_n_3489_, lean_object* v_k_3490_, lean_object* v_v_3491_){
_start:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; 
v___x_3492_ = lean_unsigned_to_nat(0u);
v___x_3493_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11_spec__12___redArg(v_n_3489_, v___x_3492_, v_k_3490_, v_v_3491_);
return v___x_3493_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_3494_; 
v___x_3494_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3494_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg(lean_object* v_x_3495_, size_t v_x_3496_, size_t v_x_3497_, lean_object* v_x_3498_, lean_object* v_x_3499_){
_start:
{
if (lean_ptr_tag(v_x_3495_) == 0)
{
lean_object* v_es_3500_; size_t v___x_3501_; size_t v___x_3502_; lean_object* v_j_3503_; lean_object* v___x_3504_; uint8_t v___x_3505_; 
v_es_3500_ = lean_ctor_get(v_x_3495_, 0);
v___x_3501_ = ((size_t)31ULL);
v___x_3502_ = lean_usize_land(v_x_3496_, v___x_3501_);
v_j_3503_ = lean_usize_to_nat(v___x_3502_);
v___x_3504_ = lean_array_get_size(v_es_3500_);
v___x_3505_ = lean_nat_dec_lt(v_j_3503_, v___x_3504_);
if (v___x_3505_ == 0)
{
lean_dec(v_j_3503_);
lean_dec(v_x_3499_);
lean_dec(v_x_3498_);
return v_x_3495_;
}
else
{
lean_object* v___x_3507_; uint8_t v_isShared_3508_; uint8_t v_isSharedCheck_3545_; 
lean_inc_ref(v_es_3500_);
v_isSharedCheck_3545_ = !lean_is_exclusive(v_x_3495_);
if (v_isSharedCheck_3545_ == 0)
{
lean_object* v_unused_3546_; 
v_unused_3546_ = lean_ctor_get(v_x_3495_, 0);
lean_dec(v_unused_3546_);
v___x_3507_ = v_x_3495_;
v_isShared_3508_ = v_isSharedCheck_3545_;
goto v_resetjp_3506_;
}
else
{
lean_dec(v_x_3495_);
v___x_3507_ = lean_box(0);
v_isShared_3508_ = v_isSharedCheck_3545_;
goto v_resetjp_3506_;
}
v_resetjp_3506_:
{
lean_object* v_xs_3509_; lean_object* v_v_3510_; lean_object* v___x_3511_; lean_object* v_xs_x27_3512_; lean_object* v___y_3514_; 
v_xs_3509_ = lean_ensure_exclusive_array(v_es_3500_);
v_v_3510_ = lean_array_fget_borrowed(v_xs_3509_, v_j_3503_);
v___x_3511_ = lean_box(0);
v_xs_x27_3512_ = lean_array_fset_exclusive_no_dec(v_xs_3509_, v_j_3503_, v___x_3511_);
switch(lean_obj_tag(v_v_3510_))
{
case 0:
{
lean_object* v_key_3519_; lean_object* v_val_3520_; lean_object* v___x_3522_; uint8_t v_isShared_3523_; uint8_t v_isSharedCheck_3530_; 
v_key_3519_ = lean_ctor_get(v_v_3510_, 0);
v_val_3520_ = lean_ctor_get(v_v_3510_, 1);
v_isSharedCheck_3530_ = !lean_is_exclusive(v_v_3510_);
if (v_isSharedCheck_3530_ == 0)
{
v___x_3522_ = v_v_3510_;
v_isShared_3523_ = v_isSharedCheck_3530_;
goto v_resetjp_3521_;
}
else
{
lean_inc(v_val_3520_);
lean_inc(v_key_3519_);
lean_dec(v_v_3510_);
v___x_3522_ = lean_box(0);
v_isShared_3523_ = v_isSharedCheck_3530_;
goto v_resetjp_3521_;
}
v_resetjp_3521_:
{
uint8_t v___x_3524_; 
v___x_3524_ = l_Lean_instBEqMVarId_beq(v_x_3498_, v_key_3519_);
if (v___x_3524_ == 0)
{
lean_object* v___x_3525_; lean_object* v___x_3526_; 
lean_del_object(v___x_3522_);
v___x_3525_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3519_, v_val_3520_, v_x_3498_, v_x_3499_);
v___x_3526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3526_, 0, v___x_3525_);
v___y_3514_ = v___x_3526_;
goto v___jp_3513_;
}
else
{
lean_object* v___x_3528_; 
lean_dec(v_val_3520_);
lean_dec(v_key_3519_);
if (v_isShared_3523_ == 0)
{
lean_ctor_set(v___x_3522_, 1, v_x_3499_);
lean_ctor_set(v___x_3522_, 0, v_x_3498_);
v___x_3528_ = v___x_3522_;
goto v_reusejp_3527_;
}
else
{
lean_object* v_reuseFailAlloc_3529_; 
v_reuseFailAlloc_3529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3529_, 0, v_x_3498_);
lean_ctor_set(v_reuseFailAlloc_3529_, 1, v_x_3499_);
v___x_3528_ = v_reuseFailAlloc_3529_;
goto v_reusejp_3527_;
}
v_reusejp_3527_:
{
v___y_3514_ = v___x_3528_;
goto v___jp_3513_;
}
}
}
}
case 1:
{
lean_object* v_node_3531_; lean_object* v___x_3533_; uint8_t v_isShared_3534_; uint8_t v_isSharedCheck_3543_; 
v_node_3531_ = lean_ctor_get(v_v_3510_, 0);
v_isSharedCheck_3543_ = !lean_is_exclusive(v_v_3510_);
if (v_isSharedCheck_3543_ == 0)
{
v___x_3533_ = v_v_3510_;
v_isShared_3534_ = v_isSharedCheck_3543_;
goto v_resetjp_3532_;
}
else
{
lean_inc(v_node_3531_);
lean_dec(v_v_3510_);
v___x_3533_ = lean_box(0);
v_isShared_3534_ = v_isSharedCheck_3543_;
goto v_resetjp_3532_;
}
v_resetjp_3532_:
{
size_t v___x_3535_; size_t v___x_3536_; size_t v___x_3537_; size_t v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3541_; 
v___x_3535_ = ((size_t)5ULL);
v___x_3536_ = lean_usize_shift_right(v_x_3496_, v___x_3535_);
v___x_3537_ = ((size_t)1ULL);
v___x_3538_ = lean_usize_add(v_x_3497_, v___x_3537_);
v___x_3539_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg(v_node_3531_, v___x_3536_, v___x_3538_, v_x_3498_, v_x_3499_);
if (v_isShared_3534_ == 0)
{
lean_ctor_set(v___x_3533_, 0, v___x_3539_);
v___x_3541_ = v___x_3533_;
goto v_reusejp_3540_;
}
else
{
lean_object* v_reuseFailAlloc_3542_; 
v_reuseFailAlloc_3542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3542_, 0, v___x_3539_);
v___x_3541_ = v_reuseFailAlloc_3542_;
goto v_reusejp_3540_;
}
v_reusejp_3540_:
{
v___y_3514_ = v___x_3541_;
goto v___jp_3513_;
}
}
}
case 2:
{
lean_object* v___x_3544_; 
v___x_3544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3544_, 0, v_x_3498_);
lean_ctor_set(v___x_3544_, 1, v_x_3499_);
v___y_3514_ = v___x_3544_;
goto v___jp_3513_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3513_:
{
lean_object* v___x_3515_; lean_object* v___x_3517_; 
v___x_3515_ = lean_array_fset(v_xs_x27_3512_, v_j_3503_, v___y_3514_);
lean_dec(v_j_3503_);
if (v_isShared_3508_ == 0)
{
lean_ctor_set(v___x_3507_, 0, v___x_3515_);
v___x_3517_ = v___x_3507_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3518_; 
v_reuseFailAlloc_3518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3518_, 0, v___x_3515_);
v___x_3517_ = v_reuseFailAlloc_3518_;
goto v_reusejp_3516_;
}
v_reusejp_3516_:
{
return v___x_3517_;
}
}
}
}
}
else
{
lean_object* v_ks_3547_; lean_object* v_vs_3548_; lean_object* v___x_3550_; uint8_t v_isShared_3551_; uint8_t v_isSharedCheck_3566_; 
v_ks_3547_ = lean_ctor_get(v_x_3495_, 0);
v_vs_3548_ = lean_ctor_get(v_x_3495_, 1);
v_isSharedCheck_3566_ = !lean_is_exclusive(v_x_3495_);
if (v_isSharedCheck_3566_ == 0)
{
v___x_3550_ = v_x_3495_;
v_isShared_3551_ = v_isSharedCheck_3566_;
goto v_resetjp_3549_;
}
else
{
lean_inc(v_vs_3548_);
lean_inc(v_ks_3547_);
lean_dec(v_x_3495_);
v___x_3550_ = lean_box(0);
v_isShared_3551_ = v_isSharedCheck_3566_;
goto v_resetjp_3549_;
}
v_resetjp_3549_:
{
lean_object* v___x_3553_; 
if (v_isShared_3551_ == 0)
{
v___x_3553_ = v___x_3550_;
goto v_reusejp_3552_;
}
else
{
lean_object* v_reuseFailAlloc_3565_; 
v_reuseFailAlloc_3565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3565_, 0, v_ks_3547_);
lean_ctor_set(v_reuseFailAlloc_3565_, 1, v_vs_3548_);
v___x_3553_ = v_reuseFailAlloc_3565_;
goto v_reusejp_3552_;
}
v_reusejp_3552_:
{
lean_object* v_newNode_3554_; size_t v___x_3555_; uint8_t v___x_3556_; 
v_newNode_3554_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11___redArg(v___x_3553_, v_x_3498_, v_x_3499_);
v___x_3555_ = ((size_t)7ULL);
v___x_3556_ = lean_usize_dec_le(v___x_3555_, v_x_3497_);
if (v___x_3556_ == 0)
{
lean_object* v___x_3557_; lean_object* v___x_3558_; uint8_t v___x_3559_; 
v___x_3557_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3554_);
v___x_3558_ = lean_unsigned_to_nat(4u);
v___x_3559_ = lean_nat_dec_lt(v___x_3557_, v___x_3558_);
lean_dec(v___x_3557_);
if (v___x_3559_ == 0)
{
lean_object* v_ks_3560_; lean_object* v_vs_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; 
v_ks_3560_ = lean_ctor_get(v_newNode_3554_, 0);
lean_inc_ref(v_ks_3560_);
v_vs_3561_ = lean_ctor_get(v_newNode_3554_, 1);
lean_inc_ref(v_vs_3561_);
lean_dec_ref(v_newNode_3554_);
v___x_3562_ = lean_unsigned_to_nat(0u);
v___x_3563_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___closed__0);
v___x_3564_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___redArg(v_x_3497_, v_ks_3560_, v_vs_3561_, v___x_3562_, v___x_3563_);
lean_dec_ref(v_vs_3561_);
lean_dec_ref(v_ks_3560_);
return v___x_3564_;
}
else
{
return v_newNode_3554_;
}
}
else
{
return v_newNode_3554_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___redArg(size_t v_depth_3567_, lean_object* v_keys_3568_, lean_object* v_vals_3569_, lean_object* v_i_3570_, lean_object* v_entries_3571_){
_start:
{
lean_object* v___x_3572_; uint8_t v___x_3573_; 
v___x_3572_ = lean_array_get_size(v_keys_3568_);
v___x_3573_ = lean_nat_dec_lt(v_i_3570_, v___x_3572_);
if (v___x_3573_ == 0)
{
lean_dec(v_i_3570_);
return v_entries_3571_;
}
else
{
lean_object* v_k_3574_; lean_object* v_v_3575_; uint64_t v___x_3576_; size_t v_h_3577_; size_t v___x_3578_; lean_object* v___x_3579_; size_t v___x_3580_; size_t v___x_3581_; size_t v___x_3582_; size_t v_h_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v_k_3574_ = lean_array_fget_borrowed(v_keys_3568_, v_i_3570_);
v_v_3575_ = lean_array_fget_borrowed(v_vals_3569_, v_i_3570_);
v___x_3576_ = l_Lean_instHashableMVarId_hash(v_k_3574_);
v_h_3577_ = lean_uint64_to_usize(v___x_3576_);
v___x_3578_ = ((size_t)5ULL);
v___x_3579_ = lean_unsigned_to_nat(1u);
v___x_3580_ = ((size_t)1ULL);
v___x_3581_ = lean_usize_sub(v_depth_3567_, v___x_3580_);
v___x_3582_ = lean_usize_mul(v___x_3578_, v___x_3581_);
v_h_3583_ = lean_usize_shift_right(v_h_3577_, v___x_3582_);
v___x_3584_ = lean_nat_add(v_i_3570_, v___x_3579_);
lean_dec(v_i_3570_);
lean_inc(v_v_3575_);
lean_inc(v_k_3574_);
v___x_3585_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg(v_entries_3571_, v_h_3583_, v_depth_3567_, v_k_3574_, v_v_3575_);
v_i_3570_ = v___x_3584_;
v_entries_3571_ = v___x_3585_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___redArg___boxed(lean_object* v_depth_3587_, lean_object* v_keys_3588_, lean_object* v_vals_3589_, lean_object* v_i_3590_, lean_object* v_entries_3591_){
_start:
{
size_t v_depth_boxed_3592_; lean_object* v_res_3593_; 
v_depth_boxed_3592_ = lean_unbox_usize(v_depth_3587_);
lean_dec(v_depth_3587_);
v_res_3593_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___redArg(v_depth_boxed_3592_, v_keys_3588_, v_vals_3589_, v_i_3590_, v_entries_3591_);
lean_dec_ref(v_vals_3589_);
lean_dec_ref(v_keys_3588_);
return v_res_3593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg___boxed(lean_object* v_x_3594_, lean_object* v_x_3595_, lean_object* v_x_3596_, lean_object* v_x_3597_, lean_object* v_x_3598_){
_start:
{
size_t v_x_6368__boxed_3599_; size_t v_x_6369__boxed_3600_; lean_object* v_res_3601_; 
v_x_6368__boxed_3599_ = lean_unbox_usize(v_x_3595_);
lean_dec(v_x_3595_);
v_x_6369__boxed_3600_ = lean_unbox_usize(v_x_3596_);
lean_dec(v_x_3596_);
v_res_3601_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg(v_x_3594_, v_x_6368__boxed_3599_, v_x_6369__boxed_3600_, v_x_3597_, v_x_3598_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3___redArg(lean_object* v_x_3602_, lean_object* v_x_3603_, lean_object* v_x_3604_){
_start:
{
uint64_t v___x_3605_; size_t v___x_3606_; size_t v___x_3607_; lean_object* v___x_3608_; 
v___x_3605_ = l_Lean_instHashableMVarId_hash(v_x_3603_);
v___x_3606_ = lean_uint64_to_usize(v___x_3605_);
v___x_3607_ = ((size_t)1ULL);
v___x_3608_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg(v_x_3602_, v___x_3606_, v___x_3607_, v_x_3603_, v_x_3604_);
return v___x_3608_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___redArg(lean_object* v_mvarId_3609_, lean_object* v_val_3610_, lean_object* v___y_3611_){
_start:
{
lean_object* v___x_3613_; lean_object* v_mctx_3614_; lean_object* v_cache_3615_; lean_object* v_zetaDeltaFVarIds_3616_; lean_object* v_postponed_3617_; lean_object* v_diag_3618_; lean_object* v___x_3620_; uint8_t v_isShared_3621_; uint8_t v_isSharedCheck_3647_; 
v___x_3613_ = lean_st_ref_take(v___y_3611_);
v_mctx_3614_ = lean_ctor_get(v___x_3613_, 0);
v_cache_3615_ = lean_ctor_get(v___x_3613_, 1);
v_zetaDeltaFVarIds_3616_ = lean_ctor_get(v___x_3613_, 2);
v_postponed_3617_ = lean_ctor_get(v___x_3613_, 3);
v_diag_3618_ = lean_ctor_get(v___x_3613_, 4);
v_isSharedCheck_3647_ = !lean_is_exclusive(v___x_3613_);
if (v_isSharedCheck_3647_ == 0)
{
v___x_3620_ = v___x_3613_;
v_isShared_3621_ = v_isSharedCheck_3647_;
goto v_resetjp_3619_;
}
else
{
lean_inc(v_diag_3618_);
lean_inc(v_postponed_3617_);
lean_inc(v_zetaDeltaFVarIds_3616_);
lean_inc(v_cache_3615_);
lean_inc(v_mctx_3614_);
lean_dec(v___x_3613_);
v___x_3620_ = lean_box(0);
v_isShared_3621_ = v_isSharedCheck_3647_;
goto v_resetjp_3619_;
}
v_resetjp_3619_:
{
lean_object* v_depth_3622_; lean_object* v_levelAssignDepth_3623_; lean_object* v_lmvarCounter_3624_; lean_object* v_mvarCounter_3625_; lean_object* v_lDecls_3626_; lean_object* v_decls_3627_; lean_object* v_userNames_3628_; lean_object* v_lAssignment_3629_; lean_object* v_eAssignment_3630_; lean_object* v_dAssignment_3631_; lean_object* v_instanceTypedMVars_3632_; lean_object* v___x_3634_; uint8_t v_isShared_3635_; uint8_t v_isSharedCheck_3646_; 
v_depth_3622_ = lean_ctor_get(v_mctx_3614_, 0);
v_levelAssignDepth_3623_ = lean_ctor_get(v_mctx_3614_, 1);
v_lmvarCounter_3624_ = lean_ctor_get(v_mctx_3614_, 2);
v_mvarCounter_3625_ = lean_ctor_get(v_mctx_3614_, 3);
v_lDecls_3626_ = lean_ctor_get(v_mctx_3614_, 4);
v_decls_3627_ = lean_ctor_get(v_mctx_3614_, 5);
v_userNames_3628_ = lean_ctor_get(v_mctx_3614_, 6);
v_lAssignment_3629_ = lean_ctor_get(v_mctx_3614_, 7);
v_eAssignment_3630_ = lean_ctor_get(v_mctx_3614_, 8);
v_dAssignment_3631_ = lean_ctor_get(v_mctx_3614_, 9);
v_instanceTypedMVars_3632_ = lean_ctor_get(v_mctx_3614_, 10);
v_isSharedCheck_3646_ = !lean_is_exclusive(v_mctx_3614_);
if (v_isSharedCheck_3646_ == 0)
{
v___x_3634_ = v_mctx_3614_;
v_isShared_3635_ = v_isSharedCheck_3646_;
goto v_resetjp_3633_;
}
else
{
lean_inc(v_instanceTypedMVars_3632_);
lean_inc(v_dAssignment_3631_);
lean_inc(v_eAssignment_3630_);
lean_inc(v_lAssignment_3629_);
lean_inc(v_userNames_3628_);
lean_inc(v_decls_3627_);
lean_inc(v_lDecls_3626_);
lean_inc(v_mvarCounter_3625_);
lean_inc(v_lmvarCounter_3624_);
lean_inc(v_levelAssignDepth_3623_);
lean_inc(v_depth_3622_);
lean_dec(v_mctx_3614_);
v___x_3634_ = lean_box(0);
v_isShared_3635_ = v_isSharedCheck_3646_;
goto v_resetjp_3633_;
}
v_resetjp_3633_:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3639_; 
v___x_3636_ = lean_box(0);
v___x_3637_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3___redArg(v_eAssignment_3630_, v_mvarId_3609_, v_val_3610_);
if (v_isShared_3635_ == 0)
{
lean_ctor_set(v___x_3634_, 8, v___x_3637_);
v___x_3639_ = v___x_3634_;
goto v_reusejp_3638_;
}
else
{
lean_object* v_reuseFailAlloc_3645_; 
v_reuseFailAlloc_3645_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3645_, 0, v_depth_3622_);
lean_ctor_set(v_reuseFailAlloc_3645_, 1, v_levelAssignDepth_3623_);
lean_ctor_set(v_reuseFailAlloc_3645_, 2, v_lmvarCounter_3624_);
lean_ctor_set(v_reuseFailAlloc_3645_, 3, v_mvarCounter_3625_);
lean_ctor_set(v_reuseFailAlloc_3645_, 4, v_lDecls_3626_);
lean_ctor_set(v_reuseFailAlloc_3645_, 5, v_decls_3627_);
lean_ctor_set(v_reuseFailAlloc_3645_, 6, v_userNames_3628_);
lean_ctor_set(v_reuseFailAlloc_3645_, 7, v_lAssignment_3629_);
lean_ctor_set(v_reuseFailAlloc_3645_, 8, v___x_3637_);
lean_ctor_set(v_reuseFailAlloc_3645_, 9, v_dAssignment_3631_);
lean_ctor_set(v_reuseFailAlloc_3645_, 10, v_instanceTypedMVars_3632_);
v___x_3639_ = v_reuseFailAlloc_3645_;
goto v_reusejp_3638_;
}
v_reusejp_3638_:
{
lean_object* v___x_3641_; 
if (v_isShared_3621_ == 0)
{
lean_ctor_set(v___x_3620_, 0, v___x_3639_);
v___x_3641_ = v___x_3620_;
goto v_reusejp_3640_;
}
else
{
lean_object* v_reuseFailAlloc_3644_; 
v_reuseFailAlloc_3644_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3644_, 0, v___x_3639_);
lean_ctor_set(v_reuseFailAlloc_3644_, 1, v_cache_3615_);
lean_ctor_set(v_reuseFailAlloc_3644_, 2, v_zetaDeltaFVarIds_3616_);
lean_ctor_set(v_reuseFailAlloc_3644_, 3, v_postponed_3617_);
lean_ctor_set(v_reuseFailAlloc_3644_, 4, v_diag_3618_);
v___x_3641_ = v_reuseFailAlloc_3644_;
goto v_reusejp_3640_;
}
v_reusejp_3640_:
{
lean_object* v___x_3642_; uint8_t v_tag_3643_; 
v___x_3642_ = lean_st_ref_put(v___y_3611_, v___x_3641_);
v_tag_3643_ = 0;
struct lean_results_1 _res = {v___x_3636_, v_tag_3643_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___redArg___boxed(lean_object* v_mvarId_3648_, lean_object* v_val_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_){
_start:
{
lean_object* v_res_3652_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___redArg(v_mvarId_3648_, v_val_3649_, v___y_3650_);
v_res_3652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3652_, 0, _res.v0);
}
lean_dec(v___y_3650_);
return v_res_3652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLets___lam__0(lean_object* v_mvar_3655_, uint8_t v_elimTrivial_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_){
_start:
{
lean_object* v_lctx_3662_; lean_object* v___y_3663_; uint8_t v___y_3664_; 
v_lctx_3662_ = lean_ctor_get(v___y_3657_, 2);
lean_inc(v_mvar_3655_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvar_3655_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3663_ = _res.v0;
v___y_3664_ = _res.v1;
}
if (v___y_3664_ == 0)
{
lean_object* v___x_3665_; lean_object* v___y_3666_; uint8_t v___y_3667_; 
v___x_3665_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_Elab_Tactic_Do_countUsesLCtx_spec__0_spec__0_spec__2___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUses(v___y_3663_, v___x_3665_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3666_ = _res.v0;
v___y_3667_ = _res.v1;
}
if (v___y_3667_ == 0)
{
lean_object* v_fst_3668_; lean_object* v_snd_3669_; lean_object* v___y_3670_; uint8_t v___y_3671_; 
v_fst_3668_ = lean_ctor_get(v___y_3666_, 0);
lean_inc(v_fst_3668_);
v_snd_3669_ = lean_ctor_get(v___y_3666_, 1);
lean_inc(v_snd_3669_);
lean_dec(v___y_3666_);
lean_inc_ref(v_lctx_3662_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_countUsesLCtx(v_lctx_3662_, v_snd_3669_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3670_ = _res.v0;
v___y_3671_ = _res.v1;
}
if (v___y_3671_ == 0)
{
lean_object* v___x_3672_; lean_object* v_decls_3673_; lean_object* v___y_3674_; uint8_t v___y_3675_; 
v___x_3672_ = ((lean_object*)(l_Lean_Elab_Tactic_Do_elimLets___lam__0___closed__0));
v_decls_3673_ = lean_ctor_get(v___y_3670_, 1);
lean_inc_ref(v_decls_3673_);
lean_dec(v___y_3670_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0(v_elimTrivial_3656_, v_decls_3673_, v___x_3672_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
lean_dec_ref(v_decls_3673_);
if (v___y_3675_ == 0)
{
lean_object* v_fst_3676_; lean_object* v_snd_3677_; lean_object* v___x_3678_; lean_object* v___y_3679_; uint8_t v___y_3680_; 
v_fst_3676_ = lean_ctor_get(v___y_3674_, 0);
lean_inc(v_fst_3676_);
v_snd_3677_ = lean_ctor_get(v___y_3674_, 1);
lean_inc(v_snd_3677_);
lean_dec(v___y_3674_);
v___x_3678_ = l_Lean_Expr_replaceFVars(v_fst_3668_, v_fst_3676_, v_snd_3677_);
lean_dec(v_snd_3677_);
lean_dec(v_fst_3668_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_elimLetsCore(v___x_3678_, v_elimTrivial_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3679_ = _res.v0;
v___y_3680_ = _res.v1;
}
if (v___y_3680_ == 0)
{
lean_object* v___y_3681_; uint8_t v___y_3682_; 
lean_inc(v_mvar_3655_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvar_3655_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3681_ = _res.v0;
v___y_3682_ = _res.v1;
}
if (v___y_3682_ == 0)
{
lean_object* v___y_3683_; uint8_t v___y_3684_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_3679_, v___y_3681_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3683_ = _res.v0;
v___y_3684_ = _res.v1;
}
if (v___y_3684_ == 0)
{
lean_object* v___y_3685_; uint8_t v___y_3686_; lean_object* v___x_3687_; size_t v_sz_3688_; size_t v___x_3689_; lean_object* v___y_3690_; uint8_t v___y_3691_; 
lean_inc(v___y_3683_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___redArg(v_mvar_3655_, v___y_3683_, v___y_3658_);
v___y_3685_ = _res.v0;
v___y_3686_ = _res.v1;
}
lean_dec(v___y_3685_);
v___x_3687_ = l_Lean_Expr_mvarId_x21(v___y_3683_);
lean_dec(v___y_3683_);
v_sz_3688_ = lean_array_size(v_fst_3676_);
v___x_3689_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Do_elimLets_spec__2(v_fst_3676_, v_sz_3688_, v___x_3689_, v___x_3687_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_);
v___y_3690_ = _res.v0;
v___y_3691_ = _res.v1;
}
lean_dec_ref(v___y_3657_);
lean_dec(v_fst_3676_);
struct lean_results_1 _res = {v___y_3690_, v___y_3691_};
return _res;
}
else
{
uint8_t v_tag_3692_; 
lean_dec(v_fst_3676_);
lean_dec_ref(v___y_3657_);
lean_dec(v_mvar_3655_);
v_tag_3692_ = 1;
struct lean_results_1 _res = {v___y_3683_, v_tag_3692_};
return _res;
}
}
else
{
uint8_t v_tag_3693_; 
lean_dec(v___y_3679_);
lean_dec(v_fst_3676_);
lean_dec_ref(v___y_3657_);
lean_dec(v_mvar_3655_);
v_tag_3693_ = 1;
struct lean_results_1 _res = {v___y_3681_, v_tag_3693_};
return _res;
}
}
else
{
uint8_t v_tag_3694_; 
lean_dec(v_fst_3676_);
lean_dec_ref(v___y_3657_);
lean_dec(v_mvar_3655_);
v_tag_3694_ = 1;
struct lean_results_1 _res = {v___y_3679_, v_tag_3694_};
return _res;
}
}
else
{
uint8_t v_tag_3695_; 
lean_dec(v_fst_3668_);
lean_dec_ref(v___y_3657_);
lean_dec(v_mvar_3655_);
v_tag_3695_ = 1;
struct lean_results_1 _res = {v___y_3674_, v_tag_3695_};
return _res;
}
}
else
{
uint8_t v_tag_3696_; 
lean_dec(v_fst_3668_);
lean_dec_ref(v___y_3657_);
lean_dec(v_mvar_3655_);
v_tag_3696_ = 1;
struct lean_results_1 _res = {v___y_3670_, v_tag_3696_};
return _res;
}
}
else
{
uint8_t v_tag_3697_; 
lean_dec_ref(v___y_3657_);
lean_dec(v_mvar_3655_);
v_tag_3697_ = 1;
struct lean_results_1 _res = {v___y_3666_, v_tag_3697_};
return _res;
}
}
else
{
uint8_t v_tag_3698_; 
lean_dec_ref(v___y_3657_);
lean_dec(v_mvar_3655_);
v_tag_3698_ = 1;
struct lean_results_1 _res = {v___y_3663_, v_tag_3698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLets___lam__0___boxed(lean_object* v_mvar_3699_, lean_object* v_elimTrivial_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_){
_start:
{
uint8_t v_elimTrivial_boxed_3706_; lean_object* v_res_3707_; 
v_elimTrivial_boxed_3706_ = lean_unbox(v_elimTrivial_3700_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_elimLets___lam__0(v_mvar_3699_, v_elimTrivial_boxed_3706_, v___y_3701_, v___y_3702_, v___y_3703_, v___y_3704_);
v_res_3707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3707_, 0, _res.v0);
}
lean_dec(v___y_3704_);
lean_dec_ref(v___y_3703_);
lean_dec(v___y_3702_);
return v_res_3707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Do_elimLets(lean_object* v_mvar_3708_, uint8_t v_elimTrivial_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_){
_start:
{
lean_object* v___x_3715_; lean_object* v___f_3716_; 
v___x_3715_ = lean_box(v_elimTrivial_3709_);
lean_inc(v_mvar_3708_);
v___f_3716_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Do_elimLets___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3716_, 0, v_mvar_3708_);
lean_closure_set(v___f_3716_, 1, v___x_3715_);
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Do_elimLets_spec__3___redArg(v_mvar_3708_, v___f_3716_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Do_elimLets___boxed(lean_object* v_mvar_3719_, lean_object* v_elimTrivial_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_){
_start:
{
uint8_t v_elimTrivial_boxed_3726_; lean_object* v_res_3727_; 
v_elimTrivial_boxed_3726_ = lean_unbox(v_elimTrivial_3720_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Do_elimLets(v_mvar_3719_, v_elimTrivial_boxed_3726_, v_a_3721_, v_a_3722_, v_a_3723_, v_a_3724_);
v_res_3727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3727_, 0, _res.v0);
}
lean_dec(v_a_3724_);
lean_dec_ref(v_a_3723_);
lean_dec(v_a_3722_);
lean_dec_ref(v_a_3721_);
return v_res_3727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1(lean_object* v_mvarId_3728_, lean_object* v_val_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___redArg(v_mvarId_3728_, v_val_3729_, v___y_3731_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1___boxed(lean_object* v_mvarId_3737_, lean_object* v_val_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_){
_start:
{
lean_object* v_res_3744_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1(v_mvarId_3737_, v_val_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_);
v_res_3744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3744_, 0, _res.v0);
}
lean_dec(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec(v___y_3740_);
lean_dec_ref(v___y_3739_);
return v_res_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3(lean_object* v_00_u03b2_3745_, lean_object* v_x_3746_, lean_object* v_x_3747_, lean_object* v_x_3748_){
_start:
{
lean_object* v___x_3749_; 
v___x_3749_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3___redArg(v_x_3746_, v_x_3747_, v_x_3748_);
return v___x_3749_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5(uint8_t v_elimTrivial_3750_, lean_object* v_as_3751_, size_t v_sz_3752_, size_t v_i_3753_, lean_object* v_b_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___redArg(v_elimTrivial_3750_, v_as_3751_, v_sz_3752_, v_i_3753_, v_b_3754_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5___boxed(lean_object* v_elimTrivial_3762_, lean_object* v_as_3763_, lean_object* v_sz_3764_, lean_object* v_i_3765_, lean_object* v_b_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_){
_start:
{
uint8_t v_elimTrivial_boxed_3772_; size_t v_sz_boxed_3773_; size_t v_i_boxed_3774_; lean_object* v_res_3775_; 
v_elimTrivial_boxed_3772_ = lean_unbox(v_elimTrivial_3762_);
v_sz_boxed_3773_ = lean_unbox_usize(v_sz_3764_);
lean_dec(v_sz_3764_);
v_i_boxed_3774_ = lean_unbox_usize(v_i_3765_);
lean_dec(v_i_3765_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__1_spec__5(v_elimTrivial_boxed_3772_, v_as_3763_, v_sz_boxed_3773_, v_i_boxed_3774_, v_b_3766_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_);
v_res_3775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3775_, 0, _res.v0);
}
lean_dec(v___y_3770_);
lean_dec_ref(v___y_3769_);
lean_dec(v___y_3768_);
lean_dec_ref(v___y_3767_);
lean_dec_ref(v_as_3763_);
return v_res_3775_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_3776_, lean_object* v_x_3777_, size_t v_x_3778_, size_t v_x_3779_, lean_object* v_x_3780_, lean_object* v_x_3781_){
_start:
{
lean_object* v___x_3782_; 
v___x_3782_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___redArg(v_x_3777_, v_x_3778_, v_x_3779_, v_x_3780_, v_x_3781_);
return v___x_3782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8___boxed(lean_object* v_00_u03b2_3783_, lean_object* v_x_3784_, lean_object* v_x_3785_, lean_object* v_x_3786_, lean_object* v_x_3787_, lean_object* v_x_3788_){
_start:
{
size_t v_x_6758__boxed_3789_; size_t v_x_6759__boxed_3790_; lean_object* v_res_3791_; 
v_x_6758__boxed_3789_ = lean_unbox_usize(v_x_3785_);
lean_dec(v_x_3785_);
v_x_6759__boxed_3790_ = lean_unbox_usize(v_x_3786_);
lean_dec(v_x_3786_);
v_res_3791_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8(v_00_u03b2_3783_, v_x_3784_, v_x_6758__boxed_3789_, v_x_6759__boxed_3790_, v_x_3787_, v_x_3788_);
return v_res_3791_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6(uint8_t v_elimTrivial_3792_, lean_object* v_as_3793_, size_t v_sz_3794_, size_t v_i_3795_, lean_object* v_b_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___redArg(v_elimTrivial_3792_, v_as_3793_, v_sz_3794_, v_i_3795_, v_b_3796_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6___boxed(lean_object* v_elimTrivial_3804_, lean_object* v_as_3805_, lean_object* v_sz_3806_, lean_object* v_i_3807_, lean_object* v_b_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_){
_start:
{
uint8_t v_elimTrivial_boxed_3814_; size_t v_sz_boxed_3815_; size_t v_i_boxed_3816_; lean_object* v_res_3817_; 
v_elimTrivial_boxed_3814_ = lean_unbox(v_elimTrivial_3804_);
v_sz_boxed_3815_ = lean_unbox_usize(v_sz_3806_);
lean_dec(v_sz_3806_);
v_i_boxed_3816_ = lean_unbox_usize(v_i_3807_);
lean_dec(v_i_3807_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Do_elimLets_spec__0_spec__0_spec__3_spec__6(v_elimTrivial_boxed_3814_, v_as_3805_, v_sz_boxed_3815_, v_i_boxed_3816_, v_b_3808_, v___y_3809_, v___y_3810_, v___y_3811_, v___y_3812_);
v_res_3817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3817_, 0, _res.v0);
}
lean_dec(v___y_3812_);
lean_dec_ref(v___y_3811_);
lean_dec(v___y_3810_);
lean_dec_ref(v___y_3809_);
lean_dec_ref(v_as_3805_);
return v_res_3817_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11(lean_object* v_00_u03b2_3818_, lean_object* v_n_3819_, lean_object* v_k_3820_, lean_object* v_v_3821_){
_start:
{
lean_object* v___x_3822_; 
v___x_3822_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11___redArg(v_n_3819_, v_k_3820_, v_v_3821_);
return v___x_3822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12(lean_object* v_00_u03b2_3823_, size_t v_depth_3824_, lean_object* v_keys_3825_, lean_object* v_vals_3826_, lean_object* v_heq_3827_, lean_object* v_i_3828_, lean_object* v_entries_3829_){
_start:
{
lean_object* v___x_3830_; 
v___x_3830_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___redArg(v_depth_3824_, v_keys_3825_, v_vals_3826_, v_i_3828_, v_entries_3829_);
return v___x_3830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12___boxed(lean_object* v_00_u03b2_3831_, lean_object* v_depth_3832_, lean_object* v_keys_3833_, lean_object* v_vals_3834_, lean_object* v_heq_3835_, lean_object* v_i_3836_, lean_object* v_entries_3837_){
_start:
{
size_t v_depth_boxed_3838_; lean_object* v_res_3839_; 
v_depth_boxed_3838_ = lean_unbox_usize(v_depth_3832_);
lean_dec(v_depth_3832_);
v_res_3839_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__12(v_00_u03b2_3831_, v_depth_boxed_3838_, v_keys_3833_, v_vals_3834_, v_heq_3835_, v_i_3836_, v_entries_3837_);
lean_dec_ref(v_vals_3834_);
lean_dec_ref(v_keys_3833_);
return v_res_3839_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11_spec__12(lean_object* v_00_u03b2_3840_, lean_object* v_x_3841_, lean_object* v_x_3842_, lean_object* v_x_3843_, lean_object* v_x_3844_){
_start:
{
lean_object* v___x_3845_; 
v___x_3845_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Do_elimLets_spec__1_spec__3_spec__8_spec__11_spec__12___redArg(v_x_3841_, v_x_3842_, v_x_3843_, v_x_3844_);
return v___x_3845_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Do_LetElim(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Tactic_Do_instInhabitedUses_default = _init_l_Lean_Elab_Tactic_Do_instInhabitedUses_default();
l_Lean_Elab_Tactic_Do_instInhabitedUses = _init_l_Lean_Elab_Tactic_Do_instInhabitedUses();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Do_LetElim(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1 = _init_l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1();
lean_mark_persistent(l_Lean_Elab_Tactic_Do_BVarUses_single___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Do_LetElim(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Do_LetElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Do_LetElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Do_LetElim(builtin);
}
#ifdef __cplusplus
}
#endif
