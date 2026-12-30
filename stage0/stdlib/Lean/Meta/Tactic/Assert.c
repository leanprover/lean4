// Lean compiler output
// Module: Lean.Meta.Tactic.Assert
// Imports: public import Lean.Meta.Tactic.FVarSubst public import Lean.Meta.Tactic.Intro public import Lean.Meta.Tactic.Revert public import Lean.Elab.InfoTree.Main public import Lean.Util.ForEachExpr import Lean.Meta.AppBuilder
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
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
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
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_get_x21(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_setKind(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MetavarContext_modifyExprMVarLCtx(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_MVarId_revertAfter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assert___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assert___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_assert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l_Lean_MVarId_assert___closed__0 = (const lean_object*)&l_Lean_MVarId_assert___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_assert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_assert___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 243, 163, 93, 35, 220, 207, 86)}};
static const lean_object* l_Lean_MVarId_assert___closed__1 = (const lean_object*)&l_Lean_MVarId_assert___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_note(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_note___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_define___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_define___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_define___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "define"};
static const lean_object* l_Lean_MVarId_define___closed__0 = (const lean_object*)&l_Lean_MVarId_define___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_define___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_define___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 225, 179, 252, 13, 73, 16, 168)}};
static const lean_object* l_Lean_MVarId_define___closed__1 = (const lean_object*)&l_Lean_MVarId_define___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_define(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_define___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_assertExt___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_MVarId_assertExt___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_assertExt___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_assertExt___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_assertExt___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_MVarId_assertExt___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_assertExt___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_MVarId_assertExt___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_assertExt___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertExt___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertExt___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__0;
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_assertAfter_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_assertAfter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_assertAfter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "assertAfter"};
static const lean_object* l_Lean_MVarId_assertAfter___closed__0 = (const lean_object*)&l_Lean_MVarId_assertAfter___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_assertAfter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_assertAfter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 174, 1, 90, 222, 201, 211, 92)}};
static const lean_object* l_Lean_MVarId_assertAfter___closed__1 = (const lean_object*)&l_Lean_MVarId_assertAfter___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertAfter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertAfter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertAfter_x27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertAfter_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertAfter_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertAfter_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertHypotheses___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_assertHypotheses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "assertHypotheses"};
static const lean_object* l_Lean_MVarId_assertHypotheses___closed__0 = (const lean_object*)&l_Lean_MVarId_assertHypotheses___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_assertHypotheses___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_assertHypotheses___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 34, 150, 130, 103, 166, 191, 222)}};
static const lean_object* l_Lean_MVarId_assertHypotheses___closed__1 = (const lean_object*)&l_Lean_MVarId_assertHypotheses___closed__1_value;
static const lean_array_object l_Lean_MVarId_assertHypotheses___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MVarId_assertHypotheses___closed__2 = (const lean_object*)&l_Lean_MVarId_assertHypotheses___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(lean_object* v_mvarId_1_, lean_object* v_x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1_, v_x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___y_8_, v_tag_10_};
return _res;
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg___boxed(lean_object* v_mvarId_12_, lean_object* v_x_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(v_mvarId_12_, v_x_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1(lean_object* v_00_u03b1_20_, lean_object* v_mvarId_21_, lean_object* v_x_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(v_mvarId_21_, v_x_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___boxed(lean_object* v_00_u03b1_30_, lean_object* v_mvarId_31_, lean_object* v_x_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1(v_00_u03b1_30_, v_mvarId_31_, v_x_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_x_39_, lean_object* v_x_40_, lean_object* v_x_41_, lean_object* v_x_42_){
_start:
{
lean_object* v_ks_43_; lean_object* v_vs_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_68_; 
v_ks_43_ = lean_ctor_get(v_x_39_, 0);
v_vs_44_ = lean_ctor_get(v_x_39_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v_x_39_);
if (v_isSharedCheck_68_ == 0)
{
v___x_46_ = v_x_39_;
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_vs_44_);
lean_inc(v_ks_43_);
lean_dec(v_x_39_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_48_ = lean_array_get_size(v_ks_43_);
v___x_49_ = lean_nat_dec_lt(v_x_40_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_53_; 
lean_dec(v_x_40_);
v___x_50_ = lean_array_push(v_ks_43_, v_x_41_);
v___x_51_ = lean_array_push(v_vs_44_, v_x_42_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_51_);
lean_ctor_set(v___x_46_, 0, v___x_50_);
v___x_53_ = v___x_46_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v___x_51_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
else
{
lean_object* v_k_x27_55_; uint8_t v___x_56_; 
v_k_x27_55_ = lean_array_fget_borrowed(v_ks_43_, v_x_40_);
v___x_56_ = l_Lean_instBEqMVarId_beq(v_x_41_, v_k_x27_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_58_; 
if (v_isShared_47_ == 0)
{
v___x_58_ = v___x_46_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_ks_43_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_vs_44_);
v___x_58_ = v_reuseFailAlloc_62_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_unsigned_to_nat(1u);
v___x_60_ = lean_nat_add(v_x_40_, v___x_59_);
lean_dec(v_x_40_);
v_x_39_ = v___x_58_;
v_x_40_ = v___x_60_;
goto _start;
}
}
else
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_63_ = lean_array_fset(v_ks_43_, v_x_40_, v_x_41_);
v___x_64_ = lean_array_fset(v_vs_44_, v_x_40_, v_x_42_);
lean_dec(v_x_40_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_64_);
lean_ctor_set(v___x_46_, 0, v___x_63_);
v___x_66_ = v___x_46_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v___x_63_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v___x_64_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
return v___x_66_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_n_69_, lean_object* v_k_70_, lean_object* v_v_71_){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_n_69_, v___x_72_, v_k_70_, v_v_71_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg(lean_object* v_x_75_, size_t v_x_76_, size_t v_x_77_, lean_object* v_x_78_, lean_object* v_x_79_){
_start:
{
if (lean_ptr_tag(v_x_75_) == 0)
{
lean_object* v_es_80_; size_t v___x_81_; size_t v___x_82_; lean_object* v_j_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v_es_80_ = lean_ctor_get(v_x_75_, 0);
v___x_81_ = ((size_t)31ULL);
v___x_82_ = lean_usize_land(v_x_76_, v___x_81_);
v_j_83_ = lean_usize_to_nat(v___x_82_);
v___x_84_ = lean_array_get_size(v_es_80_);
v___x_85_ = lean_nat_dec_lt(v_j_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_dec(v_j_83_);
lean_dec(v_x_79_);
lean_dec(v_x_78_);
return v_x_75_;
}
else
{
lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_125_; 
lean_inc_ref(v_es_80_);
v_isSharedCheck_125_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_125_ == 0)
{
lean_object* v_unused_126_; 
v_unused_126_ = lean_ctor_get(v_x_75_, 0);
lean_dec(v_unused_126_);
v___x_87_ = v_x_75_;
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
else
{
lean_dec(v_x_75_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v_xs_89_; lean_object* v_v_90_; lean_object* v___x_91_; lean_object* v_xs_x27_92_; lean_object* v___y_94_; 
v_xs_89_ = lean_ensure_exclusive_array(v_es_80_);
v_v_90_ = lean_array_fget_borrowed(v_xs_89_, v_j_83_);
v___x_91_ = lean_box(0);
v_xs_x27_92_ = lean_array_fset_exclusive_no_dec(v_xs_89_, v_j_83_, v___x_91_);
switch(lean_obj_tag(v_v_90_))
{
case 0:
{
lean_object* v_key_99_; lean_object* v_val_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_110_; 
v_key_99_ = lean_ctor_get(v_v_90_, 0);
v_val_100_ = lean_ctor_get(v_v_90_, 1);
v_isSharedCheck_110_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_110_ == 0)
{
v___x_102_ = v_v_90_;
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_val_100_);
lean_inc(v_key_99_);
lean_dec(v_v_90_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
uint8_t v___x_104_; 
v___x_104_ = l_Lean_instBEqMVarId_beq(v_x_78_, v_key_99_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_del_object(v___x_102_);
v___x_105_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_99_, v_val_100_, v_x_78_, v_x_79_);
v___x_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v___y_94_ = v___x_106_;
goto v___jp_93_;
}
else
{
lean_object* v___x_108_; 
lean_dec(v_val_100_);
lean_dec(v_key_99_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v_x_79_);
lean_ctor_set(v___x_102_, 0, v_x_78_);
v___x_108_ = v___x_102_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_x_78_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_x_79_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
v___y_94_ = v___x_108_;
goto v___jp_93_;
}
}
}
}
case 1:
{
lean_object* v_node_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_123_; 
v_node_111_ = lean_ctor_get(v_v_90_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_123_ == 0)
{
v___x_113_ = v_v_90_;
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_node_111_);
lean_dec(v_v_90_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
size_t v___x_115_; size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_115_ = ((size_t)5ULL);
v___x_116_ = lean_usize_shift_right(v_x_76_, v___x_115_);
v___x_117_ = ((size_t)1ULL);
v___x_118_ = lean_usize_add(v_x_77_, v___x_117_);
v___x_119_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg(v_node_111_, v___x_116_, v___x_118_, v_x_78_, v_x_79_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 0, v___x_119_);
v___x_121_ = v___x_113_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_119_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
v___y_94_ = v___x_121_;
goto v___jp_93_;
}
}
}
case 2:
{
lean_object* v___x_124_; 
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v_x_78_);
lean_ctor_set(v___x_124_, 1, v_x_79_);
v___y_94_ = v___x_124_;
goto v___jp_93_;
}
default: LEAN_UNREACHABLE();
}
v___jp_93_:
{
lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_95_ = lean_array_fset(v_xs_x27_92_, v_j_83_, v___y_94_);
lean_dec(v_j_83_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_95_);
v___x_97_ = v___x_87_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_95_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
}
else
{
lean_object* v_ks_127_; lean_object* v_vs_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_146_; 
v_ks_127_ = lean_ctor_get(v_x_75_, 0);
v_vs_128_ = lean_ctor_get(v_x_75_, 1);
v_isSharedCheck_146_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_146_ == 0)
{
v___x_130_ = v_x_75_;
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_vs_128_);
lean_inc(v_ks_127_);
lean_dec(v_x_75_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_133_; 
if (v_isShared_131_ == 0)
{
v___x_133_ = v___x_130_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_ks_127_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_vs_128_);
v___x_133_ = v_reuseFailAlloc_145_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
lean_object* v_newNode_134_; size_t v___x_135_; uint8_t v___x_136_; 
v_newNode_134_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3___redArg(v___x_133_, v_x_78_, v_x_79_);
v___x_135_ = ((size_t)7ULL);
v___x_136_ = lean_usize_dec_le(v___x_135_, v_x_77_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_137_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_134_);
v___x_138_ = lean_unsigned_to_nat(4u);
v___x_139_ = lean_nat_dec_lt(v___x_137_, v___x_138_);
lean_dec(v___x_137_);
if (v___x_139_ == 0)
{
lean_object* v_ks_140_; lean_object* v_vs_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_ks_140_ = lean_ctor_get(v_newNode_134_, 0);
lean_inc_ref(v_ks_140_);
v_vs_141_ = lean_ctor_get(v_newNode_134_, 1);
lean_inc_ref(v_vs_141_);
lean_dec_ref(v_newNode_134_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_144_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___redArg(v_x_77_, v_ks_140_, v_vs_141_, v___x_142_, v___x_143_);
lean_dec_ref(v_vs_141_);
lean_dec_ref(v_ks_140_);
return v___x_144_;
}
else
{
return v_newNode_134_;
}
}
else
{
return v_newNode_134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___redArg(size_t v_depth_147_, lean_object* v_keys_148_, lean_object* v_vals_149_, lean_object* v_i_150_, lean_object* v_entries_151_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_array_get_size(v_keys_148_);
v___x_153_ = lean_nat_dec_lt(v_i_150_, v___x_152_);
if (v___x_153_ == 0)
{
lean_dec(v_i_150_);
return v_entries_151_;
}
else
{
lean_object* v_k_154_; lean_object* v_v_155_; uint64_t v___x_156_; size_t v_h_157_; size_t v___x_158_; lean_object* v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; size_t v_h_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_k_154_ = lean_array_fget_borrowed(v_keys_148_, v_i_150_);
v_v_155_ = lean_array_fget_borrowed(v_vals_149_, v_i_150_);
v___x_156_ = l_Lean_instHashableMVarId_hash(v_k_154_);
v_h_157_ = lean_uint64_to_usize(v___x_156_);
v___x_158_ = ((size_t)5ULL);
v___x_159_ = lean_unsigned_to_nat(1u);
v___x_160_ = ((size_t)1ULL);
v___x_161_ = lean_usize_sub(v_depth_147_, v___x_160_);
v___x_162_ = lean_usize_mul(v___x_158_, v___x_161_);
v_h_163_ = lean_usize_shift_right(v_h_157_, v___x_162_);
v___x_164_ = lean_nat_add(v_i_150_, v___x_159_);
lean_dec(v_i_150_);
lean_inc(v_v_155_);
lean_inc(v_k_154_);
v___x_165_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg(v_entries_151_, v_h_163_, v_depth_147_, v_k_154_, v_v_155_);
v_i_150_ = v___x_164_;
v_entries_151_ = v___x_165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_depth_167_, lean_object* v_keys_168_, lean_object* v_vals_169_, lean_object* v_i_170_, lean_object* v_entries_171_){
_start:
{
size_t v_depth_boxed_172_; lean_object* v_res_173_; 
v_depth_boxed_172_ = lean_unbox_usize(v_depth_167_);
lean_dec(v_depth_167_);
v_res_173_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_boxed_172_, v_keys_168_, v_vals_169_, v_i_170_, v_entries_171_);
lean_dec_ref(v_vals_169_);
lean_dec_ref(v_keys_168_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_174_, lean_object* v_x_175_, lean_object* v_x_176_, lean_object* v_x_177_, lean_object* v_x_178_){
_start:
{
size_t v_x_1102__boxed_179_; size_t v_x_1103__boxed_180_; lean_object* v_res_181_; 
v_x_1102__boxed_179_ = lean_unbox_usize(v_x_175_);
lean_dec(v_x_175_);
v_x_1103__boxed_180_ = lean_unbox_usize(v_x_176_);
lean_dec(v_x_176_);
v_res_181_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg(v_x_174_, v_x_1102__boxed_179_, v_x_1103__boxed_180_, v_x_177_, v_x_178_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0___redArg(lean_object* v_x_182_, lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
uint64_t v___x_185_; size_t v___x_186_; size_t v___x_187_; lean_object* v___x_188_; 
v___x_185_ = l_Lean_instHashableMVarId_hash(v_x_183_);
v___x_186_ = lean_uint64_to_usize(v___x_185_);
v___x_187_ = ((size_t)1ULL);
v___x_188_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg(v_x_182_, v___x_186_, v___x_187_, v_x_183_, v_x_184_);
return v___x_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(lean_object* v_mvarId_189_, lean_object* v_val_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___x_193_; lean_object* v_mctx_194_; lean_object* v_cache_195_; lean_object* v_zetaDeltaFVarIds_196_; lean_object* v_postponed_197_; lean_object* v_diag_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_227_; 
v___x_193_ = lean_st_ref_take(v___y_191_);
v_mctx_194_ = lean_ctor_get(v___x_193_, 0);
v_cache_195_ = lean_ctor_get(v___x_193_, 1);
v_zetaDeltaFVarIds_196_ = lean_ctor_get(v___x_193_, 2);
v_postponed_197_ = lean_ctor_get(v___x_193_, 3);
v_diag_198_ = lean_ctor_get(v___x_193_, 4);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_227_ == 0)
{
v___x_200_ = v___x_193_;
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_diag_198_);
lean_inc(v_postponed_197_);
lean_inc(v_zetaDeltaFVarIds_196_);
lean_inc(v_cache_195_);
lean_inc(v_mctx_194_);
lean_dec(v___x_193_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v_depth_202_; lean_object* v_levelAssignDepth_203_; lean_object* v_lmvarCounter_204_; lean_object* v_mvarCounter_205_; lean_object* v_lDecls_206_; lean_object* v_decls_207_; lean_object* v_userNames_208_; lean_object* v_lAssignment_209_; lean_object* v_eAssignment_210_; lean_object* v_dAssignment_211_; lean_object* v_instanceTypedMVars_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_226_; 
v_depth_202_ = lean_ctor_get(v_mctx_194_, 0);
v_levelAssignDepth_203_ = lean_ctor_get(v_mctx_194_, 1);
v_lmvarCounter_204_ = lean_ctor_get(v_mctx_194_, 2);
v_mvarCounter_205_ = lean_ctor_get(v_mctx_194_, 3);
v_lDecls_206_ = lean_ctor_get(v_mctx_194_, 4);
v_decls_207_ = lean_ctor_get(v_mctx_194_, 5);
v_userNames_208_ = lean_ctor_get(v_mctx_194_, 6);
v_lAssignment_209_ = lean_ctor_get(v_mctx_194_, 7);
v_eAssignment_210_ = lean_ctor_get(v_mctx_194_, 8);
v_dAssignment_211_ = lean_ctor_get(v_mctx_194_, 9);
v_instanceTypedMVars_212_ = lean_ctor_get(v_mctx_194_, 10);
v_isSharedCheck_226_ = !lean_is_exclusive(v_mctx_194_);
if (v_isSharedCheck_226_ == 0)
{
v___x_214_ = v_mctx_194_;
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_instanceTypedMVars_212_);
lean_inc(v_dAssignment_211_);
lean_inc(v_eAssignment_210_);
lean_inc(v_lAssignment_209_);
lean_inc(v_userNames_208_);
lean_inc(v_decls_207_);
lean_inc(v_lDecls_206_);
lean_inc(v_mvarCounter_205_);
lean_inc(v_lmvarCounter_204_);
lean_inc(v_levelAssignDepth_203_);
lean_inc(v_depth_202_);
lean_dec(v_mctx_194_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_216_ = lean_box(0);
v___x_217_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0___redArg(v_eAssignment_210_, v_mvarId_189_, v_val_190_);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 8, v___x_217_);
v___x_219_ = v___x_214_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_depth_202_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_levelAssignDepth_203_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_lmvarCounter_204_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v_mvarCounter_205_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v_lDecls_206_);
lean_ctor_set(v_reuseFailAlloc_225_, 5, v_decls_207_);
lean_ctor_set(v_reuseFailAlloc_225_, 6, v_userNames_208_);
lean_ctor_set(v_reuseFailAlloc_225_, 7, v_lAssignment_209_);
lean_ctor_set(v_reuseFailAlloc_225_, 8, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_225_, 9, v_dAssignment_211_);
lean_ctor_set(v_reuseFailAlloc_225_, 10, v_instanceTypedMVars_212_);
v___x_219_ = v_reuseFailAlloc_225_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 0, v___x_219_);
v___x_221_ = v___x_200_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_cache_195_);
lean_ctor_set(v_reuseFailAlloc_224_, 2, v_zetaDeltaFVarIds_196_);
lean_ctor_set(v_reuseFailAlloc_224_, 3, v_postponed_197_);
lean_ctor_set(v_reuseFailAlloc_224_, 4, v_diag_198_);
v___x_221_ = v_reuseFailAlloc_224_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_222_; uint8_t v_tag_223_; 
v___x_222_ = lean_st_ref_put(v___y_191_, v___x_221_);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_223_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg___boxed(lean_object* v_mvarId_228_, lean_object* v_val_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(v_mvarId_228_, v_val_229_, v___y_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v___y_230_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assert___lam__0(lean_object* v_mvarId_233_, lean_object* v___x_234_, lean_object* v_name_235_, lean_object* v_type_236_, lean_object* v_val_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
lean_object* v___y_243_; uint8_t v___y_244_; 
lean_inc(v_mvarId_233_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_233_, v___x_234_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_243_ = _res.v0;
v___y_244_ = _res.v1;
}
if (v___y_244_ == 0)
{
lean_object* v___y_245_; uint8_t v___y_246_; 
lean_dec(v___y_243_);
lean_inc(v_mvarId_233_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_233_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_245_ = _res.v0;
v___y_246_ = _res.v1;
}
if (v___y_246_ == 0)
{
lean_object* v___y_247_; uint8_t v___y_248_; 
lean_inc(v_mvarId_233_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_233_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
if (v___y_248_ == 0)
{
uint8_t v___x_249_; lean_object* v___x_250_; lean_object* v___y_251_; uint8_t v___y_252_; 
v___x_249_ = 0;
v___x_250_ = l_Lean_mkForall(v_name_235_, v___x_249_, v_type_236_, v___y_247_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_250_, v___y_245_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
lean_object* v___x_253_; lean_object* v___y_254_; uint8_t v___y_255_; lean_object* v___x_256_; uint8_t v_tag_257_; 
lean_inc(v___y_251_);
v___x_253_ = l_Lean_Expr_app___override(v___y_251_, v_val_237_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(v_mvarId_233_, v___x_253_, v___y_239_);
v___y_254_ = _res.v0;
v___y_255_ = _res.v1;
}
lean_dec(v___y_254_);
v___x_256_ = l_Lean_Expr_mvarId_x21(v___y_251_);
lean_dec(v___y_251_);
v_tag_257_ = 0;
struct lean_results_1 _res = {v___x_256_, v_tag_257_};
return _res;
}
else
{
uint8_t v_tag_258_; 
lean_dec_ref(v_val_237_);
lean_dec(v_mvarId_233_);
v_tag_258_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_258_};
return _res;
}
}
else
{
uint8_t v_tag_259_; 
lean_dec(v___y_245_);
lean_dec_ref(v_val_237_);
lean_dec_ref(v_type_236_);
lean_dec(v_name_235_);
lean_dec(v_mvarId_233_);
v_tag_259_ = 1;
struct lean_results_1 _res = {v___y_247_, v_tag_259_};
return _res;
}
}
else
{
uint8_t v_tag_260_; 
lean_dec_ref(v_val_237_);
lean_dec_ref(v_type_236_);
lean_dec(v_name_235_);
lean_dec(v_mvarId_233_);
v_tag_260_ = 1;
struct lean_results_1 _res = {v___y_245_, v_tag_260_};
return _res;
}
}
else
{
uint8_t v_tag_261_; 
lean_dec_ref(v_val_237_);
lean_dec_ref(v_type_236_);
lean_dec(v_name_235_);
lean_dec(v_mvarId_233_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_243_, v_tag_261_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assert___lam__0___boxed(lean_object* v_mvarId_262_, lean_object* v___x_263_, lean_object* v_name_264_, lean_object* v_type_265_, lean_object* v_val_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_){
_start:
{
lean_object* v_res_272_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assert___lam__0(v_mvarId_262_, v___x_263_, v_name_264_, v_type_265_, v_val_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
return v_res_272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assert(lean_object* v_mvarId_276_, lean_object* v_name_277_, lean_object* v_type_278_, lean_object* v_val_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v___x_285_; lean_object* v___f_286_; 
v___x_285_ = ((lean_object*)(l_Lean_MVarId_assert___closed__1));
lean_inc(v_mvarId_276_);
v___f_286_ = lean_alloc_closure((void*)(l_Lean_MVarId_assert___lam__0___boxed), 10, 5);
lean_closure_set(v___f_286_, 0, v_mvarId_276_);
lean_closure_set(v___f_286_, 1, v___x_285_);
lean_closure_set(v___f_286_, 2, v_name_277_);
lean_closure_set(v___f_286_, 3, v_type_278_);
lean_closure_set(v___f_286_, 4, v_val_279_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(v_mvarId_276_, v___f_286_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assert___boxed(lean_object* v_mvarId_289_, lean_object* v_name_290_, lean_object* v_type_291_, lean_object* v_val_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v_res_298_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_289_, v_name_290_, v_type_291_, v_val_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v_res_298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_298_, 0, _res.v0);
}
lean_dec(v_a_296_);
lean_dec_ref(v_a_295_);
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
return v_res_298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0(lean_object* v_mvarId_299_, lean_object* v_val_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(v_mvarId_299_, v_val_300_, v___y_302_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___boxed(lean_object* v_mvarId_308_, lean_object* v_val_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0(v_mvarId_308_, v_val_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0(lean_object* v_00_u03b2_316_, lean_object* v_x_317_, lean_object* v_x_318_, lean_object* v_x_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0___redArg(v_x_317_, v_x_318_, v_x_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_321_, lean_object* v_x_322_, size_t v_x_323_, size_t v_x_324_, lean_object* v_x_325_, lean_object* v_x_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___redArg(v_x_322_, v_x_323_, v_x_324_, v_x_325_, v_x_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_328_, lean_object* v_x_329_, lean_object* v_x_330_, lean_object* v_x_331_, lean_object* v_x_332_, lean_object* v_x_333_){
_start:
{
size_t v_x_1437__boxed_334_; size_t v_x_1438__boxed_335_; lean_object* v_res_336_; 
v_x_1437__boxed_334_ = lean_unbox_usize(v_x_330_);
lean_dec(v_x_330_);
v_x_1438__boxed_335_ = lean_unbox_usize(v_x_331_);
lean_dec(v_x_331_);
v_res_336_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2(v_00_u03b2_328_, v_x_329_, v_x_1437__boxed_334_, v_x_1438__boxed_335_, v_x_332_, v_x_333_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_337_, lean_object* v_n_338_, lean_object* v_k_339_, lean_object* v_v_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3___redArg(v_n_338_, v_k_339_, v_v_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_342_, size_t v_depth_343_, lean_object* v_keys_344_, lean_object* v_vals_345_, lean_object* v_heq_346_, lean_object* v_i_347_, lean_object* v_entries_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_343_, v_keys_344_, v_vals_345_, v_i_347_, v_entries_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_350_, lean_object* v_depth_351_, lean_object* v_keys_352_, lean_object* v_vals_353_, lean_object* v_heq_354_, lean_object* v_i_355_, lean_object* v_entries_356_){
_start:
{
size_t v_depth_boxed_357_; lean_object* v_res_358_; 
v_depth_boxed_357_ = lean_unbox_usize(v_depth_351_);
lean_dec(v_depth_351_);
v_res_358_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_350_, v_depth_boxed_357_, v_keys_352_, v_vals_353_, v_heq_354_, v_i_355_, v_entries_356_);
lean_dec_ref(v_vals_353_);
lean_dec_ref(v_keys_352_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_359_, lean_object* v_x_360_, lean_object* v_x_361_, lean_object* v_x_362_, lean_object* v_x_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_x_360_, v_x_361_, v_x_362_, v_x_363_);
return v___x_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_note(lean_object* v_g_365_, lean_object* v_h_366_, lean_object* v_v_367_, lean_object* v_t_x3f_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_____do__lift_375_; lean_object* v___y_376_; lean_object* v___y_377_; lean_object* v___y_378_; lean_object* v___y_379_; 
if (!lean_is_scalar(v_t_x3f_368_))
{
lean_object* v_val_390_; 
v_val_390_ = lean_ctor_get(v_t_x3f_368_, 0);
lean_inc(v_val_390_);
lean_dec_ref_known(v_t_x3f_368_, 1);
v_____do__lift_375_ = v_val_390_;
v___y_376_ = v_a_369_;
v___y_377_ = v_a_370_;
v___y_378_ = v_a_371_;
v___y_379_ = v_a_372_;
goto v___jp_374_;
}
else
{
lean_object* v___x_386_; 
lean_inc_ref(v_v_367_);
v___x_386_ = lean_infer_type(v_v_367_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
if (lean_ptr_tag(v___x_386_) == 0)
{
lean_object* v_a_387_; 
v_a_387_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_a_387_);
lean_dec_ref_known(v___x_386_, 1);
v_____do__lift_375_ = v_a_387_;
v___y_376_ = v_a_369_;
v___y_377_ = v_a_370_;
v___y_378_ = v_a_371_;
v___y_379_ = v_a_372_;
goto v___jp_374_;
}
else
{
lean_object* v_a_388_; uint8_t v_tag_389_; 
lean_dec_ref(v_v_367_);
lean_dec(v_h_366_);
lean_dec(v_g_365_);
v_a_388_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_a_388_);
lean_dec_ref_known(v___x_386_, 1);
v_tag_389_ = 1;
struct lean_results_1 _res = {v_a_388_, v_tag_389_};
return _res;
}
}
v___jp_374_:
{
lean_object* v___y_380_; uint8_t v___y_381_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_g_365_, v_h_366_, v_____do__lift_375_, v_v_367_, v___y_376_, v___y_377_, v___y_378_, v___y_379_);
v___y_380_ = _res.v0;
v___y_381_ = _res.v1;
}
if (v___y_381_ == 0)
{
uint8_t v___x_382_; 
v___x_382_ = 1;
return l_Lean_Meta_intro1Core(v___y_380_, v___x_382_, v___y_376_, v___y_377_, v___y_378_, v___y_379_);
}
else
{
uint8_t v_tag_385_; 
v_tag_385_ = 1;
struct lean_results_1 _res = {v___y_380_, v_tag_385_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_note___boxed(lean_object* v_g_391_, lean_object* v_h_392_, lean_object* v_v_393_, lean_object* v_t_x3f_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l_Lean_MVarId_note(v_g_391_, v_h_392_, v_v_393_, v_t_x3f_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
lean_dec(v_a_398_);
lean_dec_ref(v_a_397_);
lean_dec(v_a_396_);
lean_dec_ref(v_a_395_);
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_define___lam__0(lean_object* v_mvarId_401_, lean_object* v___x_402_, lean_object* v_name_403_, lean_object* v_type_404_, lean_object* v_val_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
lean_object* v___y_411_; uint8_t v___y_412_; 
lean_inc(v_mvarId_401_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_401_, v___x_402_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
lean_object* v___y_413_; uint8_t v___y_414_; 
lean_dec(v___y_411_);
lean_inc(v_mvarId_401_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_401_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v___y_413_ = _res.v0;
v___y_414_ = _res.v1;
}
if (v___y_414_ == 0)
{
lean_object* v___y_415_; uint8_t v___y_416_; 
lean_inc(v_mvarId_401_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_401_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
uint8_t v___x_417_; lean_object* v___x_418_; lean_object* v___y_419_; uint8_t v___y_420_; 
v___x_417_ = 0;
v___x_418_ = l_Lean_Expr_letE___override(v_name_403_, v_type_404_, v_val_405_, v___y_415_, v___x_417_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_418_, v___y_413_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
if (v___y_420_ == 0)
{
lean_object* v___y_421_; uint8_t v___y_422_; lean_object* v___x_423_; uint8_t v_tag_424_; 
lean_inc(v___y_419_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(v_mvarId_401_, v___y_419_, v___y_407_);
v___y_421_ = _res.v0;
v___y_422_ = _res.v1;
}
lean_dec(v___y_421_);
v___x_423_ = l_Lean_Expr_mvarId_x21(v___y_419_);
lean_dec(v___y_419_);
v_tag_424_ = 0;
struct lean_results_1 _res = {v___x_423_, v_tag_424_};
return _res;
}
else
{
uint8_t v_tag_425_; 
lean_dec(v_mvarId_401_);
v_tag_425_ = 1;
struct lean_results_1 _res = {v___y_419_, v_tag_425_};
return _res;
}
}
else
{
uint8_t v_tag_426_; 
lean_dec(v___y_413_);
lean_dec_ref(v_val_405_);
lean_dec_ref(v_type_404_);
lean_dec(v_name_403_);
lean_dec(v_mvarId_401_);
v_tag_426_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_426_};
return _res;
}
}
else
{
uint8_t v_tag_427_; 
lean_dec_ref(v_val_405_);
lean_dec_ref(v_type_404_);
lean_dec(v_name_403_);
lean_dec(v_mvarId_401_);
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_413_, v_tag_427_};
return _res;
}
}
else
{
uint8_t v_tag_428_; 
lean_dec_ref(v_val_405_);
lean_dec_ref(v_type_404_);
lean_dec(v_name_403_);
lean_dec(v_mvarId_401_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v___y_411_, v_tag_428_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_define___lam__0___boxed(lean_object* v_mvarId_429_, lean_object* v___x_430_, lean_object* v_name_431_, lean_object* v_type_432_, lean_object* v_val_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v_res_439_; 
{
struct lean_results_1 _res = l_Lean_MVarId_define___lam__0(v_mvarId_429_, v___x_430_, v_name_431_, v_type_432_, v_val_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
return v_res_439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_define(lean_object* v_mvarId_443_, lean_object* v_name_444_, lean_object* v_type_445_, lean_object* v_val_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v___x_452_; lean_object* v___f_453_; 
v___x_452_ = ((lean_object*)(l_Lean_MVarId_define___closed__1));
lean_inc(v_mvarId_443_);
v___f_453_ = lean_alloc_closure((void*)(l_Lean_MVarId_define___lam__0___boxed), 10, 5);
lean_closure_set(v___f_453_, 0, v_mvarId_443_);
lean_closure_set(v___f_453_, 1, v___x_452_);
lean_closure_set(v___f_453_, 2, v_name_444_);
lean_closure_set(v___f_453_, 3, v_type_445_);
lean_closure_set(v___f_453_, 4, v_val_446_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(v_mvarId_443_, v___f_453_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_define___boxed(lean_object* v_mvarId_456_, lean_object* v_name_457_, lean_object* v_type_458_, lean_object* v_val_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l_Lean_MVarId_define(v_mvarId_456_, v_name_457_, v_type_458_, v_val_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
return v_res_465_;
}
}
static lean_object* _init_l_Lean_MVarId_assertExt___lam__0___closed__2(void){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = lean_unsigned_to_nat(0u);
v___x_470_ = l_Lean_mkBVar(v___x_469_);
return v___x_470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertExt___lam__0(lean_object* v_mvarId_471_, lean_object* v___x_472_, lean_object* v_type_473_, lean_object* v_val_474_, lean_object* v_hName_475_, lean_object* v_name_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v___y_482_; uint8_t v___y_483_; 
lean_inc(v_mvarId_471_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_471_, v___x_472_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
lean_object* v___y_484_; uint8_t v___y_485_; 
lean_dec(v___y_482_);
lean_inc(v_mvarId_471_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_471_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
if (v___y_485_ == 0)
{
lean_object* v___y_486_; uint8_t v___y_487_; 
lean_inc(v_mvarId_471_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_471_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
lean_object* v___y_488_; uint8_t v___y_489_; 
lean_inc_ref(v_type_473_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_type_473_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
if (v___y_489_ == 0)
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___y_499_; uint8_t v___y_500_; 
v___x_490_ = ((lean_object*)(l_Lean_MVarId_assertExt___lam__0___closed__1));
v___x_491_ = lean_box(0);
v___x_492_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_492_, 0, v___y_488_);
lean_ctor_set(v___x_492_, 1, v___x_491_);
v___x_493_ = l_Lean_mkConst(v___x_490_, v___x_492_);
v___x_494_ = lean_obj_once(&l_Lean_MVarId_assertExt___lam__0___closed__2, &l_Lean_MVarId_assertExt___lam__0___closed__2_once, _init_l_Lean_MVarId_assertExt___lam__0___closed__2);
lean_inc_ref(v_val_474_);
lean_inc_ref(v_type_473_);
v___x_495_ = l_Lean_mkApp3(v___x_493_, v_type_473_, v___x_494_, v_val_474_);
v___x_496_ = 0;
v___x_497_ = l_Lean_mkForall(v_hName_475_, v___x_496_, v___x_495_, v___y_486_);
v___x_498_ = l_Lean_mkForall(v_name_476_, v___x_496_, v_type_473_, v___x_497_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_498_, v___y_484_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_499_ = _res.v0;
v___y_500_ = _res.v1;
}
if (v___y_500_ == 0)
{
lean_object* v___y_501_; uint8_t v___y_502_; 
lean_inc_ref(v_val_474_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_val_474_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_501_ = _res.v0;
v___y_502_ = _res.v1;
}
if (v___y_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___y_504_; uint8_t v___y_505_; lean_object* v___x_506_; uint8_t v_tag_507_; 
lean_inc(v___y_499_);
v___x_503_ = l_Lean_mkAppB(v___y_499_, v_val_474_, v___y_501_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(v_mvarId_471_, v___x_503_, v___y_478_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
lean_dec(v___y_504_);
v___x_506_ = l_Lean_Expr_mvarId_x21(v___y_499_);
lean_dec(v___y_499_);
v_tag_507_ = 0;
struct lean_results_1 _res = {v___x_506_, v_tag_507_};
return _res;
}
else
{
uint8_t v_tag_508_; 
lean_dec(v___y_499_);
lean_dec_ref(v_val_474_);
lean_dec(v_mvarId_471_);
v_tag_508_ = 1;
struct lean_results_1 _res = {v___y_501_, v_tag_508_};
return _res;
}
}
else
{
uint8_t v_tag_509_; 
lean_dec_ref(v_val_474_);
lean_dec(v_mvarId_471_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_499_, v_tag_509_};
return _res;
}
}
else
{
uint8_t v_tag_510_; 
lean_dec(v___y_486_);
lean_dec(v___y_484_);
lean_dec(v_name_476_);
lean_dec(v_hName_475_);
lean_dec_ref(v_val_474_);
lean_dec_ref(v_type_473_);
lean_dec(v_mvarId_471_);
v_tag_510_ = 1;
struct lean_results_1 _res = {v___y_488_, v_tag_510_};
return _res;
}
}
else
{
uint8_t v_tag_511_; 
lean_dec(v___y_484_);
lean_dec(v_name_476_);
lean_dec(v_hName_475_);
lean_dec_ref(v_val_474_);
lean_dec_ref(v_type_473_);
lean_dec(v_mvarId_471_);
v_tag_511_ = 1;
struct lean_results_1 _res = {v___y_486_, v_tag_511_};
return _res;
}
}
else
{
uint8_t v_tag_512_; 
lean_dec(v_name_476_);
lean_dec(v_hName_475_);
lean_dec_ref(v_val_474_);
lean_dec_ref(v_type_473_);
lean_dec(v_mvarId_471_);
v_tag_512_ = 1;
struct lean_results_1 _res = {v___y_484_, v_tag_512_};
return _res;
}
}
else
{
uint8_t v_tag_513_; 
lean_dec(v_name_476_);
lean_dec(v_hName_475_);
lean_dec_ref(v_val_474_);
lean_dec_ref(v_type_473_);
lean_dec(v_mvarId_471_);
v_tag_513_ = 1;
struct lean_results_1 _res = {v___y_482_, v_tag_513_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertExt___lam__0___boxed(lean_object* v_mvarId_514_, lean_object* v___x_515_, lean_object* v_type_516_, lean_object* v_val_517_, lean_object* v_hName_518_, lean_object* v_name_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_){
_start:
{
lean_object* v_res_525_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assertExt___lam__0(v_mvarId_514_, v___x_515_, v_type_516_, v_val_517_, v_hName_518_, v_name_519_, v___y_520_, v___y_521_, v___y_522_, v___y_523_);
v_res_525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_525_, 0, _res.v0);
}
lean_dec(v___y_523_);
lean_dec_ref(v___y_522_);
lean_dec(v___y_521_);
lean_dec_ref(v___y_520_);
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertExt(lean_object* v_mvarId_526_, lean_object* v_name_527_, lean_object* v_type_528_, lean_object* v_val_529_, lean_object* v_hName_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_){
_start:
{
lean_object* v___x_536_; lean_object* v___f_537_; 
v___x_536_ = ((lean_object*)(l_Lean_MVarId_assert___closed__1));
lean_inc(v_mvarId_526_);
v___f_537_ = lean_alloc_closure((void*)(l_Lean_MVarId_assertExt___lam__0___boxed), 11, 6);
lean_closure_set(v___f_537_, 0, v_mvarId_526_);
lean_closure_set(v___f_537_, 1, v___x_536_);
lean_closure_set(v___f_537_, 2, v_type_528_);
lean_closure_set(v___f_537_, 3, v_val_529_);
lean_closure_set(v___f_537_, 4, v_hName_530_);
lean_closure_set(v___f_537_, 5, v_name_527_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(v_mvarId_526_, v___f_537_, v_a_531_, v_a_532_, v_a_533_, v_a_534_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertExt___boxed(lean_object* v_mvarId_540_, lean_object* v_name_541_, lean_object* v_type_542_, lean_object* v_val_543_, lean_object* v_hName_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_){
_start:
{
lean_object* v_res_550_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assertExt(v_mvarId_540_, v_name_541_, v_type_542_, v_val_543_, v_hName_544_, v_a_545_, v_a_546_, v_a_547_, v_a_548_);
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
lean_dec(v_a_548_);
lean_dec_ref(v_a_547_);
lean_dec(v_a_546_);
lean_dec_ref(v_a_545_);
return v_res_550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___redArg(lean_object* v_t_551_, lean_object* v___y_552_){
_start:
{
lean_object* v___x_554_; lean_object* v_infoState_555_; uint8_t v_enabled_556_; 
v___x_554_ = lean_st_ref_get(v___y_552_);
v_infoState_555_ = lean_ctor_get(v___x_554_, 8);
lean_inc_ref(v_infoState_555_);
lean_dec(v___x_554_);
v_enabled_556_ = lean_ctor_get_uint8(v_infoState_555_, sizeof(void*)*3);
lean_dec_ref(v_infoState_555_);
if (v_enabled_556_ == 0)
{
lean_object* v___x_557_; uint8_t v_tag_558_; 
lean_dec_ref(v_t_551_);
v___x_557_ = lean_box(0);
v_tag_558_ = 0;
struct lean_results_1 _res = {v___x_557_, v_tag_558_};
return _res;
}
else
{
lean_object* v___x_559_; lean_object* v_infoState_560_; lean_object* v_env_561_; lean_object* v_nextMacroScope_562_; lean_object* v_ngen_563_; lean_object* v_auxDeclNGen_564_; lean_object* v_traceState_565_; lean_object* v_cache_566_; lean_object* v_recordedDeps_567_; lean_object* v_messages_568_; lean_object* v_snapshotTasks_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_591_; 
v___x_559_ = lean_st_ref_take(v___y_552_);
v_infoState_560_ = lean_ctor_get(v___x_559_, 8);
v_env_561_ = lean_ctor_get(v___x_559_, 0);
v_nextMacroScope_562_ = lean_ctor_get(v___x_559_, 1);
v_ngen_563_ = lean_ctor_get(v___x_559_, 2);
v_auxDeclNGen_564_ = lean_ctor_get(v___x_559_, 3);
v_traceState_565_ = lean_ctor_get(v___x_559_, 4);
v_cache_566_ = lean_ctor_get(v___x_559_, 5);
v_recordedDeps_567_ = lean_ctor_get(v___x_559_, 6);
v_messages_568_ = lean_ctor_get(v___x_559_, 7);
v_snapshotTasks_569_ = lean_ctor_get(v___x_559_, 9);
v_isSharedCheck_591_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_591_ == 0)
{
v___x_571_ = v___x_559_;
v_isShared_572_ = v_isSharedCheck_591_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_snapshotTasks_569_);
lean_inc(v_infoState_560_);
lean_inc(v_messages_568_);
lean_inc(v_recordedDeps_567_);
lean_inc(v_cache_566_);
lean_inc(v_traceState_565_);
lean_inc(v_auxDeclNGen_564_);
lean_inc(v_ngen_563_);
lean_inc(v_nextMacroScope_562_);
lean_inc(v_env_561_);
lean_dec(v___x_559_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_591_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
uint8_t v_enabled_573_; lean_object* v_assignment_574_; lean_object* v_lazyAssignment_575_; lean_object* v_trees_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_590_; 
v_enabled_573_ = lean_ctor_get_uint8(v_infoState_560_, sizeof(void*)*3);
v_assignment_574_ = lean_ctor_get(v_infoState_560_, 0);
v_lazyAssignment_575_ = lean_ctor_get(v_infoState_560_, 1);
v_trees_576_ = lean_ctor_get(v_infoState_560_, 2);
v_isSharedCheck_590_ = !lean_is_exclusive(v_infoState_560_);
if (v_isSharedCheck_590_ == 0)
{
v___x_578_ = v_infoState_560_;
v_isShared_579_ = v_isSharedCheck_590_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_trees_576_);
lean_inc(v_lazyAssignment_575_);
lean_inc(v_assignment_574_);
lean_dec(v_infoState_560_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_590_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_583_; 
v___x_580_ = lean_box(0);
v___x_581_ = l_Lean_PersistentArray_push___redArg(v_trees_576_, v_t_551_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 2, v___x_581_);
v___x_583_ = v___x_578_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_assignment_574_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_lazyAssignment_575_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v___x_581_);
lean_ctor_set_uint8(v_reuseFailAlloc_589_, sizeof(void*)*3, v_enabled_573_);
v___x_583_ = v_reuseFailAlloc_589_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_585_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 8, v___x_583_);
v___x_585_ = v___x_571_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_env_561_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_nextMacroScope_562_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v_ngen_563_);
lean_ctor_set(v_reuseFailAlloc_588_, 3, v_auxDeclNGen_564_);
lean_ctor_set(v_reuseFailAlloc_588_, 4, v_traceState_565_);
lean_ctor_set(v_reuseFailAlloc_588_, 5, v_cache_566_);
lean_ctor_set(v_reuseFailAlloc_588_, 6, v_recordedDeps_567_);
lean_ctor_set(v_reuseFailAlloc_588_, 7, v_messages_568_);
lean_ctor_set(v_reuseFailAlloc_588_, 8, v___x_583_);
lean_ctor_set(v_reuseFailAlloc_588_, 9, v_snapshotTasks_569_);
v___x_585_ = v_reuseFailAlloc_588_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_586_; uint8_t v_tag_587_; 
v___x_586_ = lean_st_ref_put(v___y_552_, v___x_585_);
v_tag_587_ = 0;
struct lean_results_1 _res = {v___x_580_, v_tag_587_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___redArg___boxed(lean_object* v_t_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
lean_object* v_res_595_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___redArg(v_t_592_, v___y_593_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec(v___y_593_);
return v_res_595_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__0(void){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_596_ = lean_unsigned_to_nat(32u);
v___x_597_ = lean_mk_empty_array_with_capacity(v___x_596_);
v___x_598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_598_, 0, v___x_597_);
return v___x_598_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__1(void){
_start:
{
size_t v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v___x_599_ = ((size_t)5ULL);
v___x_600_ = lean_unsigned_to_nat(0u);
v___x_601_ = lean_unsigned_to_nat(32u);
v___x_602_ = lean_mk_empty_array_with_capacity(v___x_601_);
v___x_603_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__0);
v___x_604_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_604_, 0, v___x_603_);
lean_ctor_set(v___x_604_, 1, v___x_602_);
lean_ctor_set(v___x_604_, 2, v___x_600_);
lean_ctor_set(v___x_604_, 3, v___x_600_);
lean_ctor_set_usize(v___x_604_, 4, v___x_599_);
return v___x_604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0(lean_object* v_t_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_){
_start:
{
lean_object* v___x_611_; lean_object* v_infoState_612_; uint8_t v_enabled_613_; 
v___x_611_ = lean_st_ref_get(v___y_609_);
v_infoState_612_ = lean_ctor_get(v___x_611_, 8);
lean_inc_ref(v_infoState_612_);
lean_dec(v___x_611_);
v_enabled_613_ = lean_ctor_get_uint8(v_infoState_612_, sizeof(void*)*3);
lean_dec_ref(v_infoState_612_);
if (v_enabled_613_ == 0)
{
lean_object* v___x_614_; uint8_t v_tag_615_; 
lean_dec_ref(v_t_605_);
v___x_614_ = lean_box(0);
v_tag_615_ = 0;
struct lean_results_1 _res = {v___x_614_, v_tag_615_};
return _res;
}
else
{
lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_616_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___closed__1);
v___x_617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_617_, 0, v_t_605_);
lean_ctor_set(v___x_617_, 1, v___x_616_);
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___redArg(v___x_617_, v___y_609_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0___boxed(lean_object* v_t_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0(v_t_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
return v_res_626_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_assertAfter_spec__1(lean_object* v___x_627_, lean_object* v_as_628_, size_t v_sz_629_, size_t v_i_630_, lean_object* v_b_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
uint8_t v___x_637_; 
v___x_637_ = lean_usize_dec_lt(v_i_630_, v_sz_629_);
if (v___x_637_ == 0)
{
uint8_t v_tag_638_; 
v_tag_638_ = 0;
struct lean_results_1 _res = {v_b_631_, v_tag_638_};
return _res;
}
else
{
lean_object* v_snd_639_; lean_object* v_fst_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_682_; 
v_snd_639_ = lean_ctor_get(v_b_631_, 1);
v_fst_640_ = lean_ctor_get(v_b_631_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v_b_631_);
if (v_isSharedCheck_682_ == 0)
{
v___x_642_ = v_b_631_;
v_isShared_643_ = v_isSharedCheck_682_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_snd_639_);
lean_inc(v_fst_640_);
lean_dec(v_b_631_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_682_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v_array_644_; lean_object* v_start_645_; lean_object* v_stop_646_; uint8_t v___x_647_; 
v_array_644_ = lean_ctor_get(v_snd_639_, 0);
v_start_645_ = lean_ctor_get(v_snd_639_, 1);
v_stop_646_ = lean_ctor_get(v_snd_639_, 2);
v___x_647_ = lean_nat_dec_lt(v_start_645_, v_stop_646_);
if (v___x_647_ == 0)
{
lean_object* v___x_649_; 
if (v_isShared_643_ == 0)
{
v___x_649_ = v___x_642_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_fst_640_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_snd_639_);
v___x_649_ = v_reuseFailAlloc_651_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
uint8_t v_tag_650_; 
v_tag_650_ = 0;
struct lean_results_1 _res = {v___x_649_, v_tag_650_};
return _res;
}
}
else
{
lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_678_; 
lean_inc(v_stop_646_);
lean_inc(v_start_645_);
lean_inc_ref(v_array_644_);
v_isSharedCheck_678_ = !lean_is_exclusive(v_snd_639_);
if (v_isSharedCheck_678_ == 0)
{
lean_object* v_unused_679_; lean_object* v_unused_680_; lean_object* v_unused_681_; 
v_unused_679_ = lean_ctor_get(v_snd_639_, 2);
lean_dec(v_unused_679_);
v_unused_680_ = lean_ctor_get(v_snd_639_, 1);
lean_dec(v_unused_680_);
v_unused_681_ = lean_ctor_get(v_snd_639_, 0);
lean_dec(v_unused_681_);
v___x_653_ = v_snd_639_;
v_isShared_654_ = v_isSharedCheck_678_;
goto v_resetjp_652_;
}
else
{
lean_dec(v_snd_639_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_678_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v_a_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_660_; 
v_a_655_ = lean_array_uget_borrowed(v_as_628_, v_i_630_);
v___x_656_ = lean_array_fget(v_array_644_, v_start_645_);
v___x_657_ = lean_unsigned_to_nat(1u);
v___x_658_ = lean_nat_add(v_start_645_, v___x_657_);
lean_dec(v_start_645_);
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 1, v___x_658_);
v___x_660_ = v___x_653_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_array_644_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_677_, 2, v_stop_646_);
v___x_660_ = v_reuseFailAlloc_677_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___y_667_; uint8_t v___y_668_; 
lean_inc(v___x_656_);
v___x_661_ = l_Lean_mkFVar(v___x_656_);
lean_inc_n(v_a_655_, 2);
v___x_662_ = l_Lean_Meta_FVarSubst_insert(v_fst_640_, v_a_655_, v___x_661_);
v___x_663_ = l_Lean_LocalContext_get_x21(v___x_627_, v___x_656_);
v___x_664_ = l_Lean_LocalDecl_userName(v___x_663_);
lean_dec_ref(v___x_663_);
v___x_665_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_665_, 0, v___x_664_);
lean_ctor_set(v___x_665_, 1, v___x_656_);
lean_ctor_set(v___x_665_, 2, v_a_655_);
v___x_666_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_666_, 0, v___x_665_);
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0(v___x_666_, v___y_632_, v___y_633_, v___y_634_, v___y_635_);
v___y_667_ = _res.v0;
v___y_668_ = _res.v1;
}
if (v___y_668_ == 0)
{
lean_object* v___x_670_; 
lean_dec(v___y_667_);
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 1, v___x_660_);
lean_ctor_set(v___x_642_, 0, v___x_662_);
v___x_670_ = v___x_642_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_662_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v___x_660_);
v___x_670_ = v_reuseFailAlloc_675_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
size_t v___x_671_; size_t v___x_672_; 
v___x_671_ = ((size_t)1ULL);
v___x_672_ = lean_usize_add(v_i_630_, v___x_671_);
v_i_630_ = v___x_672_;
v_b_631_ = v___x_670_;
goto _start;
}
}
else
{
uint8_t v_tag_676_; 
lean_dec(v___x_662_);
lean_dec_ref(v___x_660_);
lean_del_object(v___x_642_);
v_tag_676_ = 1;
struct lean_results_1 _res = {v___y_667_, v_tag_676_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_assertAfter_spec__1___boxed(lean_object* v___x_683_, lean_object* v_as_684_, lean_object* v_sz_685_, lean_object* v_i_686_, lean_object* v_b_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_){
_start:
{
size_t v_sz_boxed_693_; size_t v_i_boxed_694_; lean_object* v_res_695_; 
v_sz_boxed_693_ = lean_unbox_usize(v_sz_685_);
lean_dec(v_sz_685_);
v_i_boxed_694_ = lean_unbox_usize(v_i_686_);
lean_dec(v_i_686_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_assertAfter_spec__1(v___x_683_, v_as_684_, v_sz_boxed_693_, v_i_boxed_694_, v_b_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v_as_684_);
lean_dec_ref(v___x_683_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertAfter(lean_object* v_mvarId_699_, lean_object* v_fvarId_700_, lean_object* v_userName_701_, lean_object* v_type_702_, lean_object* v_val_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_){
_start:
{
lean_object* v___x_709_; lean_object* v___y_710_; uint8_t v___y_711_; 
v___x_709_ = ((lean_object*)(l_Lean_MVarId_assertAfter___closed__1));
lean_inc(v_mvarId_699_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_699_, v___x_709_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_object* v___y_712_; uint8_t v___y_713_; 
lean_dec(v___y_710_);
{
struct lean_results_1 _res = l_Lean_MVarId_revertAfter(v_mvarId_699_, v_fvarId_700_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_712_ = _res.v0;
v___y_713_ = _res.v1;
}
if (v___y_713_ == 0)
{
lean_object* v_fst_714_; lean_object* v_snd_715_; lean_object* v___y_716_; uint8_t v___y_717_; 
v_fst_714_ = lean_ctor_get(v___y_712_, 0);
lean_inc(v_fst_714_);
v_snd_715_ = lean_ctor_get(v___y_712_, 1);
lean_inc(v_snd_715_);
lean_dec(v___y_712_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_snd_715_, v_userName_701_, v_type_702_, v_val_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_716_ = _res.v0;
v___y_717_ = _res.v1;
}
if (v___y_717_ == 0)
{
uint8_t v___x_718_; lean_object* v___y_719_; uint8_t v___y_720_; 
v___x_718_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___y_716_, v___x_718_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
if (v___y_720_ == 0)
{
lean_object* v_fst_721_; lean_object* v_snd_722_; lean_object* v___x_723_; lean_object* v___x_724_; uint8_t v___x_725_; lean_object* v___y_726_; uint8_t v___y_727_; 
v_fst_721_ = lean_ctor_get(v___y_719_, 0);
lean_inc(v_fst_721_);
v_snd_722_ = lean_ctor_get(v___y_719_, 1);
lean_inc(v_snd_722_);
lean_dec(v___y_719_);
v___x_723_ = lean_array_get_size(v_fst_714_);
v___x_724_ = lean_box(0);
v___x_725_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v_snd_722_, v___x_723_, v___x_724_, v___x_725_, v___x_718_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_726_ = _res.v0;
v___y_727_ = _res.v1;
}
if (v___y_727_ == 0)
{
lean_object* v_fst_728_; lean_object* v_snd_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_752_; 
v_fst_728_ = lean_ctor_get(v___y_726_, 0);
v_snd_729_ = lean_ctor_get(v___y_726_, 1);
v_isSharedCheck_752_ = !lean_is_exclusive(v___y_726_);
if (v_isSharedCheck_752_ == 0)
{
v___x_731_ = v___y_726_;
v_isShared_732_ = v_isSharedCheck_752_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_snd_729_);
lean_inc(v_fst_728_);
lean_dec(v___y_726_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_752_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___y_733_; uint8_t v___y_734_; 
lean_inc(v_snd_729_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_snd_729_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
if (v___y_734_ == 0)
{
lean_object* v_lctx_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_741_; 
v_lctx_735_ = lean_ctor_get(v___y_733_, 1);
lean_inc_ref(v_lctx_735_);
lean_dec(v___y_733_);
v___x_736_ = lean_box(0);
v___x_737_ = lean_unsigned_to_nat(0u);
v___x_738_ = lean_array_get_size(v_fst_728_);
v___x_739_ = l_Array_toSubarray___redArg(v_fst_728_, v___x_737_, v___x_738_);
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 1, v___x_739_);
lean_ctor_set(v___x_731_, 0, v___x_736_);
v___x_741_ = v___x_731_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v___x_739_);
v___x_741_ = v_reuseFailAlloc_750_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
size_t v_sz_742_; size_t v___x_743_; lean_object* v___y_744_; uint8_t v___y_745_; 
v_sz_742_ = lean_array_size(v_fst_714_);
v___x_743_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_assertAfter_spec__1(v_lctx_735_, v_fst_714_, v_sz_742_, v___x_743_, v___x_741_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
lean_dec(v_fst_714_);
lean_dec_ref(v_lctx_735_);
if (v___y_745_ == 0)
{
lean_object* v_fst_746_; lean_object* v___x_747_; uint8_t v_tag_748_; 
v_fst_746_ = lean_ctor_get(v___y_744_, 0);
lean_inc(v_fst_746_);
lean_dec(v___y_744_);
v___x_747_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_747_, 0, v_fst_721_);
lean_ctor_set(v___x_747_, 1, v_snd_729_);
lean_ctor_set(v___x_747_, 2, v_fst_746_);
v_tag_748_ = 0;
struct lean_results_1 _res = {v___x_747_, v_tag_748_};
return _res;
}
else
{
uint8_t v_tag_749_; 
lean_dec(v_snd_729_);
lean_dec(v_fst_721_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_744_, v_tag_749_};
return _res;
}
}
}
else
{
uint8_t v_tag_751_; 
lean_del_object(v___x_731_);
lean_dec(v_snd_729_);
lean_dec(v_fst_728_);
lean_dec(v_fst_721_);
lean_dec(v_fst_714_);
v_tag_751_ = 1;
struct lean_results_1 _res = {v___y_733_, v_tag_751_};
return _res;
}
}
}
else
{
uint8_t v_tag_753_; 
lean_dec(v_fst_721_);
lean_dec(v_fst_714_);
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_726_, v_tag_753_};
return _res;
}
}
else
{
uint8_t v_tag_754_; 
lean_dec(v_fst_714_);
v_tag_754_ = 1;
struct lean_results_1 _res = {v___y_719_, v_tag_754_};
return _res;
}
}
else
{
uint8_t v_tag_755_; 
lean_dec(v_fst_714_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___y_716_, v_tag_755_};
return _res;
}
}
else
{
uint8_t v_tag_756_; 
lean_dec_ref(v_val_703_);
lean_dec_ref(v_type_702_);
lean_dec(v_userName_701_);
v_tag_756_ = 1;
struct lean_results_1 _res = {v___y_712_, v_tag_756_};
return _res;
}
}
else
{
uint8_t v_tag_757_; 
lean_dec_ref(v_val_703_);
lean_dec_ref(v_type_702_);
lean_dec(v_userName_701_);
lean_dec(v_fvarId_700_);
lean_dec(v_mvarId_699_);
v_tag_757_ = 1;
struct lean_results_1 _res = {v___y_710_, v_tag_757_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertAfter___boxed(lean_object* v_mvarId_758_, lean_object* v_fvarId_759_, lean_object* v_userName_760_, lean_object* v_type_761_, lean_object* v_val_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assertAfter(v_mvarId_758_, v_fvarId_759_, v_userName_760_, v_type_761_, v_val_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
return v_res_768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0(lean_object* v_t_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___redArg(v_t_769_, v___y_773_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0___boxed(lean_object* v_t_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_){
_start:
{
lean_object* v_res_783_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_MVarId_assertAfter_spec__0_spec__0(v_t_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
lean_dec_ref(v___y_778_);
return v_res_783_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg(lean_object* v_ldecl_x27_784_, lean_object* v_a_785_){
_start:
{
lean_object* v___x_787_; lean_object* v_fst_789_; lean_object* v_snd_790_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_787_ = lean_st_ref_take(v_a_785_);
v___x_793_ = lean_box(0);
v___x_794_ = l_Lean_LocalDecl_index(v___x_787_);
v___x_795_ = l_Lean_LocalDecl_index(v_ldecl_x27_784_);
v___x_796_ = lean_nat_dec_lt(v___x_794_, v___x_795_);
lean_dec(v___x_795_);
lean_dec(v___x_794_);
if (v___x_796_ == 0)
{
lean_dec_ref(v_ldecl_x27_784_);
v_fst_789_ = v___x_793_;
v_snd_790_ = v___x_787_;
goto v___jp_788_;
}
else
{
lean_dec(v___x_787_);
v_fst_789_ = v___x_793_;
v_snd_790_ = v_ldecl_x27_784_;
goto v___jp_788_;
}
v___jp_788_:
{
lean_object* v___x_791_; uint8_t v_tag_792_; 
v___x_791_ = lean_st_ref_put(v_a_785_, v_snd_790_);
v_tag_792_ = 0;
struct lean_results_1 _res = {v_fst_789_, v_tag_792_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg___boxed(lean_object* v_ldecl_x27_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v_res_800_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg(v_ldecl_x27_797_, v_a_798_);
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
lean_dec(v_a_798_);
return v_res_800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl(lean_object* v_ldecl_x27_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
return l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg(v_ldecl_x27_801_, v_a_802_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___boxed(lean_object* v_ldecl_x27_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl(v_ldecl_x27_810_, v_a_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v_a_815_);
lean_dec_ref(v_a_814_);
lean_dec(v_a_813_);
lean_dec_ref(v_a_812_);
lean_dec(v_a_811_);
return v_res_817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___redArg(lean_object* v_as_818_, size_t v_i_819_, size_t v_stop_820_, lean_object* v_b_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v_a_828_; uint8_t v___x_833_; 
v___x_833_ = lean_usize_dec_eq(v_i_819_, v_stop_820_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; 
v___x_834_ = lean_array_uget_borrowed(v_as_818_, v_i_819_);
if (!lean_is_scalar(v___x_834_))
{
lean_object* v_val_836_; lean_object* v___x_837_; lean_object* v___y_838_; uint8_t v___y_839_; 
v_val_836_ = lean_ctor_get(v___x_834_, 0);
v___x_837_ = l_Lean_LocalDecl_fvarId(v_val_836_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_837_, v___y_823_, v___y_824_, v___y_825_);
v___y_838_ = _res.v0;
v___y_839_ = _res.v1;
}
if (v___y_839_ == 0)
{
lean_object* v___y_840_; uint8_t v___y_841_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg(v___y_838_, v___y_822_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v___y_841_ == 0)
{
v_a_828_ = v___y_840_;
goto v___jp_827_;
}
else
{
struct lean_results_1 _res = {v___y_840_, v___y_841_};
return _res;
}
}
else
{
uint8_t v_tag_842_; 
v_tag_842_ = 1;
struct lean_results_1 _res = {v___y_838_, v_tag_842_};
return _res;
}
}
else
{
lean_object* v___x_835_; 
v___x_835_ = lean_box(0);
v_a_828_ = v___x_835_;
goto v___jp_827_;
}
}
else
{
uint8_t v_tag_843_; 
v_tag_843_ = 0;
struct lean_results_1 _res = {v_b_821_, v_tag_843_};
return _res;
}
v___jp_827_:
{
size_t v___x_829_; size_t v___x_830_; 
v___x_829_ = ((size_t)1ULL);
v___x_830_ = lean_usize_add(v_i_819_, v___x_829_);
v_i_819_ = v___x_830_;
v_b_821_ = v_a_828_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object* v_as_844_, lean_object* v_i_845_, lean_object* v_stop_846_, lean_object* v_b_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
size_t v_i_boxed_853_; size_t v_stop_boxed_854_; lean_object* v_res_855_; 
v_i_boxed_853_ = lean_unbox_usize(v_i_845_);
lean_dec(v_i_845_);
v_stop_boxed_854_ = lean_unbox_usize(v_stop_846_);
lean_dec(v_stop_846_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___redArg(v_as_844_, v_i_boxed_853_, v_stop_boxed_854_, v_b_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_);
v_res_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_855_, 0, _res.v0);
}
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v___y_848_);
lean_dec_ref(v_as_844_);
return v_res_855_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(lean_object* v_as_856_, size_t v_i_857_, size_t v_stop_858_, lean_object* v_b_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_){
_start:
{
lean_object* v_a_867_; uint8_t v___x_872_; 
v___x_872_ = lean_usize_dec_eq(v_i_857_, v_stop_858_);
if (v___x_872_ == 0)
{
lean_object* v___x_873_; 
v___x_873_ = lean_array_uget_borrowed(v_as_856_, v_i_857_);
if (!lean_is_scalar(v___x_873_))
{
lean_object* v_val_875_; lean_object* v___x_876_; lean_object* v___y_877_; uint8_t v___y_878_; 
v_val_875_ = lean_ctor_get(v___x_873_, 0);
v___x_876_ = l_Lean_LocalDecl_fvarId(v_val_875_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_876_, v___y_861_, v___y_863_, v___y_864_);
v___y_877_ = _res.v0;
v___y_878_ = _res.v1;
}
if (v___y_878_ == 0)
{
lean_object* v___y_879_; uint8_t v___y_880_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg(v___y_877_, v___y_860_);
v___y_879_ = _res.v0;
v___y_880_ = _res.v1;
}
if (v___y_880_ == 0)
{
v_a_867_ = v___y_879_;
goto v___jp_866_;
}
else
{
struct lean_results_1 _res = {v___y_879_, v___y_880_};
return _res;
}
}
else
{
uint8_t v_tag_881_; 
v_tag_881_ = 1;
struct lean_results_1 _res = {v___y_877_, v_tag_881_};
return _res;
}
}
else
{
lean_object* v___x_874_; 
v___x_874_ = lean_box(0);
v_a_867_ = v___x_874_;
goto v___jp_866_;
}
}
else
{
uint8_t v_tag_882_; 
v_tag_882_ = 0;
struct lean_results_1 _res = {v_b_859_, v_tag_882_};
return _res;
}
v___jp_866_:
{
size_t v___x_868_; size_t v___x_869_; 
v___x_868_ = ((size_t)1ULL);
v___x_869_ = lean_usize_add(v_i_857_, v___x_868_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___redArg(v_as_856_, v___x_869_, v_stop_858_, v_a_867_, v___y_860_, v___y_861_, v___y_863_, v___y_864_);
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2___boxed(lean_object* v_as_883_, lean_object* v_i_884_, lean_object* v_stop_885_, lean_object* v_b_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_){
_start:
{
size_t v_i_boxed_893_; size_t v_stop_boxed_894_; lean_object* v_res_895_; 
v_i_boxed_893_ = lean_unbox_usize(v_i_884_);
lean_dec(v_i_884_);
v_stop_boxed_894_ = lean_unbox_usize(v_stop_885_);
lean_dec(v_stop_885_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(v_as_883_, v_i_boxed_893_, v_stop_boxed_894_, v_b_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec(v___y_889_);
lean_dec_ref(v___y_888_);
lean_dec(v___y_887_);
lean_dec_ref(v_as_883_);
return v_res_895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__3(lean_object* v_x_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
if (lean_ptr_tag(v_x_896_) == 0)
{
lean_object* v_cs_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v_cs_903_ = lean_ctor_get(v_x_896_, 0);
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = lean_array_get_size(v_cs_903_);
v___x_906_ = lean_box(0);
v___x_907_ = lean_nat_dec_lt(v___x_904_, v___x_905_);
if (v___x_907_ == 0)
{
uint8_t v_tag_908_; 
v_tag_908_ = 0;
struct lean_results_1 _res = {v___x_906_, v_tag_908_};
return _res;
}
else
{
size_t v___x_909_; size_t v___x_910_; 
v___x_909_ = ((size_t)0ULL);
v___x_910_ = lean_usize_of_nat(v___x_905_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__4(v_cs_903_, v___x_909_, v___x_910_, v___x_906_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
}
}
else
{
lean_object* v_vs_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; uint8_t v___x_917_; 
v_vs_913_ = lean_ctor_get(v_x_896_, 0);
v___x_914_ = lean_unsigned_to_nat(0u);
v___x_915_ = lean_array_get_size(v_vs_913_);
v___x_916_ = lean_box(0);
v___x_917_ = lean_nat_dec_lt(v___x_914_, v___x_915_);
if (v___x_917_ == 0)
{
uint8_t v_tag_918_; 
v_tag_918_ = 0;
struct lean_results_1 _res = {v___x_916_, v_tag_918_};
return _res;
}
else
{
size_t v___x_919_; size_t v___x_920_; 
v___x_919_ = ((size_t)0ULL);
v___x_920_ = lean_usize_of_nat(v___x_915_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(v_vs_913_, v___x_919_, v___x_920_, v___x_916_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__4(lean_object* v_as_923_, size_t v_i_924_, size_t v_stop_925_, lean_object* v_b_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
uint8_t v___x_933_; 
v___x_933_ = lean_usize_dec_eq(v_i_924_, v_stop_925_);
if (v___x_933_ == 0)
{
lean_object* v___x_934_; lean_object* v___y_935_; uint8_t v___y_936_; 
v___x_934_ = lean_array_uget_borrowed(v_as_923_, v_i_924_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__3(v___x_934_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
size_t v___x_937_; size_t v___x_938_; 
v___x_937_ = ((size_t)1ULL);
v___x_938_ = lean_usize_add(v_i_924_, v___x_937_);
v_i_924_ = v___x_938_;
v_b_926_ = v___y_935_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_935_, v___y_936_};
return _res;
}
}
else
{
uint8_t v_tag_941_; 
v_tag_941_ = 0;
struct lean_results_1 _res = {v_b_926_, v_tag_941_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_as_942_, lean_object* v_i_943_, lean_object* v_stop_944_, lean_object* v_b_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
size_t v_i_boxed_952_; size_t v_stop_boxed_953_; lean_object* v_res_954_; 
v_i_boxed_952_ = lean_unbox_usize(v_i_943_);
lean_dec(v_i_943_);
v_stop_boxed_953_ = lean_unbox_usize(v_stop_944_);
lean_dec(v_stop_944_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__4(v_as_942_, v_i_boxed_952_, v_stop_boxed_953_, v_b_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v_res_954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_954_, 0, _res.v0);
}
lean_dec(v___y_950_);
lean_dec_ref(v___y_949_);
lean_dec(v___y_948_);
lean_dec_ref(v___y_947_);
lean_dec(v___y_946_);
lean_dec_ref(v_as_942_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_x_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
lean_object* v_res_962_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__3(v_x_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
v_res_962_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_962_, 0, _res.v0);
}
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v_x_955_);
return v_res_962_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__3(lean_object* v_t_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
lean_object* v_root_970_; lean_object* v_tail_971_; lean_object* v___y_972_; uint8_t v___y_973_; 
v_root_970_ = lean_ctor_get(v_t_963_, 0);
v_tail_971_ = lean_ctor_get(v_t_963_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__3(v_root_970_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v___y_972_ = _res.v0;
v___y_973_ = _res.v1;
}
if (v___y_973_ == 0)
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v___x_977_; 
lean_dec(v___y_972_);
v___x_974_ = lean_unsigned_to_nat(0u);
v___x_975_ = lean_array_get_size(v_tail_971_);
v___x_976_ = lean_box(0);
v___x_977_ = lean_nat_dec_lt(v___x_974_, v___x_975_);
if (v___x_977_ == 0)
{
uint8_t v_tag_978_; 
v_tag_978_ = 0;
struct lean_results_1 _res = {v___x_976_, v_tag_978_};
return _res;
}
else
{
size_t v___x_979_; size_t v___x_980_; 
v___x_979_ = ((size_t)0ULL);
v___x_980_ = lean_usize_of_nat(v___x_975_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(v_tail_971_, v___x_979_, v___x_980_, v___x_976_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
}
}
else
{
struct lean_results_1 _res = {v___y_972_, v___y_973_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__3___boxed(lean_object* v_t_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v_res_990_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__3(v_t_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v_res_990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_990_, 0, _res.v0);
}
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v_t_983_);
return v_res_990_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1(lean_object* v_x_992_, size_t v_x_993_, size_t v_x_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
if (lean_ptr_tag(v_x_992_) == 0)
{
lean_object* v_cs_1001_; lean_object* v___x_1002_; size_t v___x_1003_; lean_object* v_j_1004_; lean_object* v___x_1005_; size_t v___x_1006_; size_t v___x_1007_; size_t v___x_1008_; size_t v___x_1009_; size_t v___x_1010_; size_t v___x_1011_; lean_object* v___y_1012_; uint8_t v___y_1013_; 
v_cs_1001_ = lean_ctor_get(v_x_992_, 0);
v___x_1002_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___closed__0);
v___x_1003_ = lean_usize_shift_right(v_x_993_, v_x_994_);
v_j_1004_ = lean_usize_to_nat(v___x_1003_);
v___x_1005_ = lean_array_get_borrowed(v___x_1002_, v_cs_1001_, v_j_1004_);
v___x_1006_ = ((size_t)1ULL);
v___x_1007_ = lean_usize_shift_left(v___x_1006_, v_x_994_);
v___x_1008_ = lean_usize_sub(v___x_1007_, v___x_1006_);
v___x_1009_ = lean_usize_land(v_x_993_, v___x_1008_);
v___x_1010_ = ((size_t)5ULL);
v___x_1011_ = lean_usize_sub(v_x_994_, v___x_1010_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1(v___x_1005_, v___x_1009_, v___x_1011_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_);
v___y_1012_ = _res.v0;
v___y_1013_ = _res.v1;
}
if (v___y_1013_ == 0)
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
lean_dec(v___y_1012_);
v___x_1014_ = lean_unsigned_to_nat(1u);
v___x_1015_ = lean_nat_add(v_j_1004_, v___x_1014_);
lean_dec(v_j_1004_);
v___x_1016_ = lean_array_get_size(v_cs_1001_);
v___x_1017_ = lean_box(0);
v___x_1018_ = lean_nat_dec_lt(v___x_1015_, v___x_1016_);
if (v___x_1018_ == 0)
{
uint8_t v_tag_1019_; 
lean_dec(v___x_1015_);
v_tag_1019_ = 0;
struct lean_results_1 _res = {v___x_1017_, v_tag_1019_};
return _res;
}
else
{
size_t v___x_1020_; size_t v___x_1021_; 
v___x_1020_ = lean_usize_of_nat(v___x_1015_);
lean_dec(v___x_1015_);
v___x_1021_ = lean_usize_of_nat(v___x_1016_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1_spec__4(v_cs_1001_, v___x_1020_, v___x_1021_, v___x_1017_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_);
}
}
else
{
lean_dec(v_j_1004_);
struct lean_results_1 _res = {v___y_1012_, v___y_1013_};
return _res;
}
}
else
{
lean_object* v_vs_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; 
v_vs_1024_ = lean_ctor_get(v_x_992_, 0);
v___x_1025_ = lean_usize_to_nat(v_x_993_);
v___x_1026_ = lean_array_get_size(v_vs_1024_);
v___x_1027_ = lean_box(0);
v___x_1028_ = lean_nat_dec_lt(v___x_1025_, v___x_1026_);
if (v___x_1028_ == 0)
{
uint8_t v_tag_1029_; 
lean_dec(v___x_1025_);
v_tag_1029_ = 0;
struct lean_results_1 _res = {v___x_1027_, v_tag_1029_};
return _res;
}
else
{
size_t v___x_1030_; size_t v___x_1031_; 
v___x_1030_ = lean_usize_of_nat(v___x_1025_);
lean_dec(v___x_1025_);
v___x_1031_ = lean_usize_of_nat(v___x_1026_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(v_vs_1024_, v___x_1030_, v___x_1031_, v___x_1027_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1___boxed(lean_object* v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
size_t v_x_7058__boxed_1043_; size_t v_x_7059__boxed_1044_; lean_object* v_res_1045_; 
v_x_7058__boxed_1043_ = lean_unbox_usize(v_x_1035_);
lean_dec(v_x_1035_);
v_x_7059__boxed_1044_ = lean_unbox_usize(v_x_1036_);
lean_dec(v_x_1036_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1(v_x_1034_, v_x_7058__boxed_1043_, v_x_7059__boxed_1044_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v_x_1034_);
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0(lean_object* v_t_1046_, lean_object* v_start_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_){
_start:
{
lean_object* v___x_1054_; uint8_t v___x_1055_; 
v___x_1054_ = lean_unsigned_to_nat(0u);
v___x_1055_ = lean_nat_dec_eq(v_start_1047_, v___x_1054_);
if (v___x_1055_ == 0)
{
lean_object* v_root_1056_; lean_object* v_tail_1057_; size_t v_shift_1058_; lean_object* v_tailOff_1059_; uint8_t v___x_1060_; 
v_root_1056_ = lean_ctor_get(v_t_1046_, 0);
v_tail_1057_ = lean_ctor_get(v_t_1046_, 1);
v_shift_1058_ = lean_ctor_get_usize(v_t_1046_, 4);
v_tailOff_1059_ = lean_ctor_get(v_t_1046_, 3);
v___x_1060_ = lean_nat_dec_le(v_tailOff_1059_, v_start_1047_);
if (v___x_1060_ == 0)
{
size_t v___x_1061_; lean_object* v___y_1062_; uint8_t v___y_1063_; 
v___x_1061_ = lean_usize_of_nat(v_start_1047_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__1(v_root_1056_, v___x_1061_, v_shift_1058_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
lean_dec(v___y_1062_);
v___x_1064_ = lean_array_get_size(v_tail_1057_);
v___x_1065_ = lean_box(0);
v___x_1066_ = lean_nat_dec_lt(v___x_1054_, v___x_1064_);
if (v___x_1066_ == 0)
{
uint8_t v_tag_1067_; 
v_tag_1067_ = 0;
struct lean_results_1 _res = {v___x_1065_, v_tag_1067_};
return _res;
}
else
{
size_t v___x_1068_; size_t v___x_1069_; 
v___x_1068_ = ((size_t)0ULL);
v___x_1069_ = lean_usize_of_nat(v___x_1064_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(v_tail_1057_, v___x_1068_, v___x_1069_, v___x_1065_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_);
}
}
else
{
struct lean_results_1 _res = {v___y_1062_, v___y_1063_};
return _res;
}
}
else
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; uint8_t v___x_1075_; 
v___x_1072_ = lean_nat_sub(v_start_1047_, v_tailOff_1059_);
v___x_1073_ = lean_array_get_size(v_tail_1057_);
v___x_1074_ = lean_box(0);
v___x_1075_ = lean_nat_dec_lt(v___x_1072_, v___x_1073_);
if (v___x_1075_ == 0)
{
uint8_t v_tag_1076_; 
lean_dec(v___x_1072_);
v_tag_1076_ = 0;
struct lean_results_1 _res = {v___x_1074_, v_tag_1076_};
return _res;
}
else
{
size_t v___x_1077_; size_t v___x_1078_; 
v___x_1077_ = lean_usize_of_nat(v___x_1072_);
lean_dec(v___x_1072_);
v___x_1078_ = lean_usize_of_nat(v___x_1073_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2(v_tail_1057_, v___x_1077_, v___x_1078_, v___x_1074_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__3(v_t_1046_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0___boxed(lean_object* v_t_1083_, lean_object* v_start_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v_res_1091_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0(v_t_1083_, v_start_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v_res_1091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1091_, 0, _res.v0);
}
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec(v_start_1084_);
lean_dec_ref(v_t_1083_);
return v_res_1091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0(lean_object* v_lctx_1092_, lean_object* v_start_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v_decls_1100_; 
v_decls_1100_ = lean_ctor_get(v_lctx_1092_, 1);
return l_Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0(v_decls_1100_, v_start_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0___boxed(lean_object* v_lctx_1103_, lean_object* v_start_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_res_1111_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0(v_lctx_1103_, v_start_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
v_res_1111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1111_, 0, _res.v0);
}
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec(v_start_1104_);
lean_dec_ref(v_lctx_1103_);
return v_res_1111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___lam__0(lean_object* v_e_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
if (lean_ptr_tag(v_e_1112_) == 1)
{
lean_object* v_fvarId_1119_; lean_object* v___y_1120_; uint8_t v___y_1121_; 
v_fvarId_1119_ = lean_ctor_get(v_e_1112_, 0);
lean_inc(v_fvarId_1119_);
lean_dec_ref_known(v_e_1112_, 1);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_1119_, v___y_1114_, v___y_1116_, v___y_1117_);
v___y_1120_ = _res.v0;
v___y_1121_ = _res.v1;
}
if (v___y_1121_ == 0)
{
lean_object* v___y_1122_; uint8_t v___y_1123_; uint8_t v___x_1124_; uint8_t v_tag_1125_; lean_object* v___x_1126_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_visitLocalDecl___redArg(v___y_1120_, v___y_1113_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
lean_dec(v___y_1122_);
v___x_1124_ = 0;
v_tag_1125_ = 0;
v___x_1126_ = lean_box(v___x_1124_);
struct lean_results_1 _res = {v___x_1126_, v_tag_1125_};
return _res;
}
else
{
uint8_t v_tag_1127_; 
v_tag_1127_ = 1;
struct lean_results_1 _res = {v___y_1120_, v_tag_1127_};
return _res;
}
}
else
{
if (lean_ptr_tag(v_e_1112_) == 2)
{
lean_object* v_mvarId_1128_; lean_object* v___y_1129_; uint8_t v___y_1130_; 
v_mvarId_1128_ = lean_ctor_get(v_e_1112_, 0);
lean_inc(v_mvarId_1128_);
lean_dec_ref_known(v_e_1112_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1128_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v___y_1129_ = _res.v0;
v___y_1130_ = _res.v1;
}
if (v___y_1130_ == 0)
{
lean_object* v_lctx_1131_; lean_object* v___x_1132_; lean_object* v___y_1133_; uint8_t v___y_1134_; 
v_lctx_1131_ = lean_ctor_get(v___y_1129_, 1);
lean_inc_ref(v_lctx_1131_);
lean_dec(v___y_1129_);
v___x_1132_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0(v_lctx_1131_, v___x_1132_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
lean_dec_ref(v_lctx_1131_);
if (v___y_1134_ == 0)
{
uint8_t v___x_1135_; uint8_t v_tag_1136_; lean_object* v___x_1137_; 
lean_dec(v___y_1133_);
v___x_1135_ = 0;
v_tag_1136_ = 0;
v___x_1137_ = lean_box(v___x_1135_);
struct lean_results_1 _res = {v___x_1137_, v_tag_1136_};
return _res;
}
else
{
uint8_t v_tag_1138_; 
v_tag_1138_ = 1;
struct lean_results_1 _res = {v___y_1133_, v_tag_1138_};
return _res;
}
}
else
{
uint8_t v_tag_1139_; 
v_tag_1139_ = 1;
struct lean_results_1 _res = {v___y_1129_, v_tag_1139_};
return _res;
}
}
else
{
uint8_t v___x_1140_; 
v___x_1140_ = l_Lean_Expr_hasFVar(v_e_1112_);
if (v___x_1140_ == 0)
{
uint8_t v___x_1141_; uint8_t v_tag_1142_; lean_object* v___x_1143_; 
v___x_1141_ = l_Lean_Expr_hasExprMVar(v_e_1112_);
lean_dec_ref(v_e_1112_);
v_tag_1142_ = 0;
v___x_1143_ = lean_box(v___x_1141_);
struct lean_results_1 _res = {v___x_1143_, v_tag_1142_};
return _res;
}
else
{
uint8_t v_tag_1144_; lean_object* v___x_1145_; 
lean_dec_ref(v_e_1112_);
v_tag_1144_ = 0;
v___x_1145_ = lean_box(v___x_1140_);
struct lean_results_1 _res = {v___x_1145_, v_tag_1144_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___lam__0___boxed(lean_object* v_e_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___lam__0(v_e_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
return v_res_1153_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___redArg(lean_object* v_a_1154_, lean_object* v_x_1155_){
_start:
{
if (!lean_is_scalar(v_x_1155_))
{
lean_object* v_key_1157_; lean_object* v_tail_1158_; uint8_t v___x_1159_; 
v_key_1157_ = lean_ctor_get(v_x_1155_, 0);
v_tail_1158_ = lean_ctor_get(v_x_1155_, 2);
v___x_1159_ = lean_expr_eqv(v_key_1157_, v_a_1154_);
if (v___x_1159_ == 0)
{
v_x_1155_ = v_tail_1158_;
goto _start;
}
else
{
return v___x_1159_;
}
}
else
{
uint8_t v___x_1156_; 
v___x_1156_ = 0;
return v___x_1156_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___redArg___boxed(lean_object* v_a_1161_, lean_object* v_x_1162_){
_start:
{
uint8_t v_res_1163_; lean_object* v_r_1164_; 
v_res_1163_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___redArg(v_a_1161_, v_x_1162_);
lean_dec(v_x_1162_);
lean_dec_ref(v_a_1161_);
v_r_1164_ = lean_box(v_res_1163_);
return v_r_1164_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13_spec__14___redArg(lean_object* v_x_1165_, lean_object* v_x_1166_){
_start:
{
if (!lean_is_scalar(v_x_1166_))
{
lean_object* v_key_1167_; lean_object* v_value_1168_; lean_object* v_tail_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1192_; 
v_key_1167_ = lean_ctor_get(v_x_1166_, 0);
v_value_1168_ = lean_ctor_get(v_x_1166_, 1);
v_tail_1169_ = lean_ctor_get(v_x_1166_, 2);
v_isSharedCheck_1192_ = !lean_is_exclusive(v_x_1166_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1171_ = v_x_1166_;
v_isShared_1172_ = v_isSharedCheck_1192_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_tail_1169_);
lean_inc(v_value_1168_);
lean_inc(v_key_1167_);
lean_dec(v_x_1166_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1192_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1173_; uint64_t v___x_1174_; uint64_t v___x_1175_; uint64_t v___x_1176_; uint64_t v_fold_1177_; uint64_t v___x_1178_; uint64_t v___x_1179_; uint64_t v___x_1180_; size_t v___x_1181_; size_t v___x_1182_; size_t v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1188_; 
v___x_1173_ = lean_array_get_size(v_x_1165_);
v___x_1174_ = l_Lean_Expr_hash(v_key_1167_);
v___x_1175_ = 32ULL;
v___x_1176_ = lean_uint64_shift_right(v___x_1174_, v___x_1175_);
v_fold_1177_ = lean_uint64_xor(v___x_1174_, v___x_1176_);
v___x_1178_ = 16ULL;
v___x_1179_ = lean_uint64_shift_right(v_fold_1177_, v___x_1178_);
v___x_1180_ = lean_uint64_xor(v_fold_1177_, v___x_1179_);
v___x_1181_ = lean_uint64_to_usize(v___x_1180_);
v___x_1182_ = lean_usize_of_nat(v___x_1173_);
v___x_1183_ = ((size_t)1ULL);
v___x_1184_ = lean_usize_sub(v___x_1182_, v___x_1183_);
v___x_1185_ = lean_usize_land(v___x_1181_, v___x_1184_);
v___x_1186_ = lean_array_uget_borrowed(v_x_1165_, v___x_1185_);
lean_inc(v___x_1186_);
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 2, v___x_1186_);
v___x_1188_ = v___x_1171_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_key_1167_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_value_1168_);
lean_ctor_set(v_reuseFailAlloc_1191_, 2, v___x_1186_);
v___x_1188_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
lean_object* v___x_1189_; 
v___x_1189_ = lean_array_uset(v_x_1165_, v___x_1185_, v___x_1188_);
v_x_1165_ = v___x_1189_;
v_x_1166_ = v_tail_1169_;
goto _start;
}
}
}
else
{
return v_x_1165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13___redArg(lean_object* v_i_1193_, lean_object* v_source_1194_, lean_object* v_target_1195_){
_start:
{
lean_object* v___x_1196_; uint8_t v___x_1197_; 
v___x_1196_ = lean_array_get_size(v_source_1194_);
v___x_1197_ = lean_nat_dec_lt(v_i_1193_, v___x_1196_);
if (v___x_1197_ == 0)
{
lean_dec_ref(v_source_1194_);
lean_dec(v_i_1193_);
return v_target_1195_;
}
else
{
lean_object* v_xs_1198_; lean_object* v_es_1199_; lean_object* v___x_1200_; lean_object* v_source_1201_; lean_object* v_target_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v_xs_1198_ = lean_ensure_exclusive_array(v_source_1194_);
v_es_1199_ = lean_array_fget_borrowed(v_xs_1198_, v_i_1193_);
v___x_1200_ = lean_box(0);
v_source_1201_ = lean_array_fset_exclusive_no_dec(v_xs_1198_, v_i_1193_, v___x_1200_);
v_target_1202_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13_spec__14___redArg(v_target_1195_, v_es_1199_);
v___x_1203_ = lean_unsigned_to_nat(1u);
v___x_1204_ = lean_nat_add(v_i_1193_, v___x_1203_);
lean_dec(v_i_1193_);
v_i_1193_ = v___x_1204_;
v_source_1194_ = v_source_1201_;
v_target_1195_ = v_target_1202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9___redArg(lean_object* v_data_1206_){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v_nbuckets_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v___x_1207_ = lean_array_get_size(v_data_1206_);
v___x_1208_ = lean_unsigned_to_nat(2u);
v_nbuckets_1209_ = lean_nat_mul(v___x_1207_, v___x_1208_);
v___x_1210_ = lean_unsigned_to_nat(0u);
v___x_1211_ = lean_box(0);
v___x_1212_ = lean_mk_array(v_nbuckets_1209_, v___x_1211_);
v___x_1213_ = lean_array_propagate_mark(v_data_1206_, v___x_1212_);
v___x_1214_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13___redArg(v___x_1210_, v_data_1206_, v___x_1213_);
return v___x_1214_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__10___redArg(lean_object* v_a_1215_, lean_object* v_b_1216_, lean_object* v_x_1217_){
_start:
{
if (!lean_is_scalar(v_x_1217_))
{
lean_object* v_key_1218_; lean_object* v_value_1219_; lean_object* v_tail_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1232_; 
v_key_1218_ = lean_ctor_get(v_x_1217_, 0);
v_value_1219_ = lean_ctor_get(v_x_1217_, 1);
v_tail_1220_ = lean_ctor_get(v_x_1217_, 2);
v_isSharedCheck_1232_ = !lean_is_exclusive(v_x_1217_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1222_ = v_x_1217_;
v_isShared_1223_ = v_isSharedCheck_1232_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_tail_1220_);
lean_inc(v_value_1219_);
lean_inc(v_key_1218_);
lean_dec(v_x_1217_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1232_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
uint8_t v___x_1224_; 
v___x_1224_ = lean_expr_eqv(v_key_1218_, v_a_1215_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; lean_object* v___x_1227_; 
v___x_1225_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__10___redArg(v_a_1215_, v_b_1216_, v_tail_1220_);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 2, v___x_1225_);
v___x_1227_ = v___x_1222_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_key_1218_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v_value_1219_);
lean_ctor_set(v_reuseFailAlloc_1228_, 2, v___x_1225_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
else
{
lean_object* v___x_1230_; 
lean_dec(v_value_1219_);
lean_dec(v_key_1218_);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 1, v_b_1216_);
lean_ctor_set(v___x_1222_, 0, v_a_1215_);
v___x_1230_ = v___x_1222_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_a_1215_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v_b_1216_);
lean_ctor_set(v_reuseFailAlloc_1231_, 2, v_tail_1220_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
}
}
else
{
lean_dec(v_b_1216_);
lean_dec_ref(v_a_1215_);
return v_x_1217_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3___redArg(lean_object* v_m_1233_, lean_object* v_a_1234_, lean_object* v_b_1235_){
_start:
{
lean_object* v_size_1236_; lean_object* v_buckets_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1280_; 
v_size_1236_ = lean_ctor_get(v_m_1233_, 0);
v_buckets_1237_ = lean_ctor_get(v_m_1233_, 1);
v_isSharedCheck_1280_ = !lean_is_exclusive(v_m_1233_);
if (v_isSharedCheck_1280_ == 0)
{
v___x_1239_ = v_m_1233_;
v_isShared_1240_ = v_isSharedCheck_1280_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_buckets_1237_);
lean_inc(v_size_1236_);
lean_dec(v_m_1233_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1280_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1241_; uint64_t v___x_1242_; uint64_t v___x_1243_; uint64_t v___x_1244_; uint64_t v_fold_1245_; uint64_t v___x_1246_; uint64_t v___x_1247_; uint64_t v___x_1248_; size_t v___x_1249_; size_t v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; lean_object* v_bkt_1254_; uint8_t v___x_1255_; 
v___x_1241_ = lean_array_get_size(v_buckets_1237_);
v___x_1242_ = l_Lean_Expr_hash(v_a_1234_);
v___x_1243_ = 32ULL;
v___x_1244_ = lean_uint64_shift_right(v___x_1242_, v___x_1243_);
v_fold_1245_ = lean_uint64_xor(v___x_1242_, v___x_1244_);
v___x_1246_ = 16ULL;
v___x_1247_ = lean_uint64_shift_right(v_fold_1245_, v___x_1246_);
v___x_1248_ = lean_uint64_xor(v_fold_1245_, v___x_1247_);
v___x_1249_ = lean_uint64_to_usize(v___x_1248_);
v___x_1250_ = lean_usize_of_nat(v___x_1241_);
v___x_1251_ = ((size_t)1ULL);
v___x_1252_ = lean_usize_sub(v___x_1250_, v___x_1251_);
v___x_1253_ = lean_usize_land(v___x_1249_, v___x_1252_);
v_bkt_1254_ = lean_array_uget_borrowed(v_buckets_1237_, v___x_1253_);
v___x_1255_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___redArg(v_a_1234_, v_bkt_1254_);
if (v___x_1255_ == 0)
{
lean_object* v___x_1256_; lean_object* v_size_x27_1257_; lean_object* v___x_1258_; lean_object* v_buckets_x27_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; 
v___x_1256_ = lean_unsigned_to_nat(1u);
v_size_x27_1257_ = lean_nat_add(v_size_1236_, v___x_1256_);
lean_dec(v_size_1236_);
lean_inc(v_bkt_1254_);
v___x_1258_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1258_, 0, v_a_1234_);
lean_ctor_set(v___x_1258_, 1, v_b_1235_);
lean_ctor_set(v___x_1258_, 2, v_bkt_1254_);
v_buckets_x27_1259_ = lean_array_uset(v_buckets_1237_, v___x_1253_, v___x_1258_);
v___x_1260_ = lean_unsigned_to_nat(4u);
v___x_1261_ = lean_nat_mul(v_size_x27_1257_, v___x_1260_);
v___x_1262_ = lean_unsigned_to_nat(3u);
v___x_1263_ = lean_nat_div(v___x_1261_, v___x_1262_);
lean_dec(v___x_1261_);
v___x_1264_ = lean_array_get_size(v_buckets_x27_1259_);
v___x_1265_ = lean_nat_dec_le(v___x_1263_, v___x_1264_);
lean_dec(v___x_1263_);
if (v___x_1265_ == 0)
{
lean_object* v_val_1266_; lean_object* v___x_1268_; 
v_val_1266_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9___redArg(v_buckets_x27_1259_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 1, v_val_1266_);
lean_ctor_set(v___x_1239_, 0, v_size_x27_1257_);
v___x_1268_ = v___x_1239_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v_size_x27_1257_);
lean_ctor_set(v_reuseFailAlloc_1269_, 1, v_val_1266_);
v___x_1268_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
return v___x_1268_;
}
}
else
{
lean_object* v___x_1271_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 1, v_buckets_x27_1259_);
lean_ctor_set(v___x_1239_, 0, v_size_x27_1257_);
v___x_1271_ = v___x_1239_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_size_x27_1257_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v_buckets_x27_1259_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
}
else
{
lean_object* v___x_1273_; lean_object* v_buckets_x27_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1278_; 
lean_inc(v_bkt_1254_);
v___x_1273_ = lean_box(0);
v_buckets_x27_1274_ = lean_array_uset(v_buckets_1237_, v___x_1253_, v___x_1273_);
v___x_1275_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__10___redArg(v_a_1234_, v_b_1235_, v_bkt_1254_);
v___x_1276_ = lean_array_uset(v_buckets_x27_1274_, v___x_1253_, v___x_1275_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 1, v___x_1276_);
v___x_1278_ = v___x_1239_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v_size_1236_);
lean_ctor_set(v_reuseFailAlloc_1279_, 1, v___x_1276_);
v___x_1278_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
return v___x_1278_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___redArg(lean_object* v_a_1281_, lean_object* v_x_1282_){
_start:
{
if (!lean_is_scalar(v_x_1282_))
{
lean_object* v_key_1284_; lean_object* v_value_1285_; lean_object* v_tail_1286_; uint8_t v___x_1287_; 
v_key_1284_ = lean_ctor_get(v_x_1282_, 0);
v_value_1285_ = lean_ctor_get(v_x_1282_, 1);
v_tail_1286_ = lean_ctor_get(v_x_1282_, 2);
v___x_1287_ = lean_expr_eqv(v_key_1284_, v_a_1281_);
if (v___x_1287_ == 0)
{
v_x_1282_ = v_tail_1286_;
goto _start;
}
else
{
lean_object* v___x_1289_; 
lean_inc(v_value_1285_);
v___x_1289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1289_, 0, v_value_1285_);
return v___x_1289_;
}
}
else
{
lean_object* v___x_1283_; 
v___x_1283_ = lean_box(0);
return v___x_1283_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_a_1290_, lean_object* v_x_1291_){
_start:
{
lean_object* v_res_1292_; 
v_res_1292_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___redArg(v_a_1290_, v_x_1291_);
lean_dec(v_x_1291_);
lean_dec_ref(v_a_1290_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___redArg(lean_object* v_m_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_buckets_1295_; lean_object* v___x_1296_; uint64_t v___x_1297_; uint64_t v___x_1298_; uint64_t v___x_1299_; uint64_t v_fold_1300_; uint64_t v___x_1301_; uint64_t v___x_1302_; uint64_t v___x_1303_; size_t v___x_1304_; size_t v___x_1305_; size_t v___x_1306_; size_t v___x_1307_; size_t v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v_buckets_1295_ = lean_ctor_get(v_m_1293_, 1);
v___x_1296_ = lean_array_get_size(v_buckets_1295_);
v___x_1297_ = l_Lean_Expr_hash(v_a_1294_);
v___x_1298_ = 32ULL;
v___x_1299_ = lean_uint64_shift_right(v___x_1297_, v___x_1298_);
v_fold_1300_ = lean_uint64_xor(v___x_1297_, v___x_1299_);
v___x_1301_ = 16ULL;
v___x_1302_ = lean_uint64_shift_right(v_fold_1300_, v___x_1301_);
v___x_1303_ = lean_uint64_xor(v_fold_1300_, v___x_1302_);
v___x_1304_ = lean_uint64_to_usize(v___x_1303_);
v___x_1305_ = lean_usize_of_nat(v___x_1296_);
v___x_1306_ = ((size_t)1ULL);
v___x_1307_ = lean_usize_sub(v___x_1305_, v___x_1306_);
v___x_1308_ = lean_usize_land(v___x_1304_, v___x_1307_);
v___x_1309_ = lean_array_uget_borrowed(v_buckets_1295_, v___x_1308_);
v___x_1310_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___redArg(v_a_1294_, v___x_1309_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___redArg___boxed(lean_object* v_m_1311_, lean_object* v_a_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___redArg(v_m_1311_, v_a_1312_);
lean_dec_ref(v_a_1312_);
lean_dec_ref(v_m_1311_);
return v_res_1313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(lean_object* v_g_1314_, lean_object* v_e_1315_, lean_object* v_a_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v_a_1324_; lean_object* v___y_1330_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = lean_st_ref_get(v_a_1316_);
v___x_1333_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___redArg(v___x_1332_, v_e_1315_);
lean_dec(v___x_1332_);
if (!lean_is_scalar(v___x_1333_))
{
lean_object* v_val_1369_; uint8_t v_tag_1370_; 
lean_dec_ref(v_e_1315_);
lean_dec_ref(v_g_1314_);
v_val_1369_ = lean_ctor_get(v___x_1333_, 0);
lean_inc(v_val_1369_);
lean_dec_ref_known(v___x_1333_, 1);
v_tag_1370_ = 0;
struct lean_results_1 _res = {v_val_1369_, v_tag_1370_};
return _res;
}
else
{
lean_object* v___x_1334_; 
lean_inc_ref(v_g_1314_);
lean_inc(v___y_1321_);
lean_inc_ref(v___y_1320_);
lean_inc(v___y_1319_);
lean_inc_ref(v___y_1318_);
lean_inc(v___y_1317_);
lean_inc_ref(v_e_1315_);
v___x_1334_ = lean_apply_7(v_g_1314_, v_e_1315_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, lean_box(0));
if (lean_ptr_tag(v___x_1334_) == 0)
{
lean_object* v_a_1335_; lean_object* v_d_1337_; lean_object* v_b_1338_; lean_object* v___y_1339_; uint8_t v___x_1343_; 
v_a_1335_ = lean_ctor_get(v___x_1334_, 0);
lean_inc(v_a_1335_);
lean_dec_ref_known(v___x_1334_, 1);
v___x_1343_ = lean_unbox(v_a_1335_);
lean_dec(v_a_1335_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; 
lean_dec_ref(v_g_1314_);
v___x_1344_ = lean_box(0);
v_a_1324_ = v___x_1344_;
goto v___jp_1323_;
}
else
{
switch(lean_ptr_tag(v_e_1315_))
{
case 7:
{
lean_object* v_binderType_1345_; lean_object* v_body_1346_; 
v_binderType_1345_ = lean_ctor_get(v_e_1315_, 1);
v_body_1346_ = lean_ctor_get(v_e_1315_, 2);
lean_inc_ref(v_body_1346_);
lean_inc_ref(v_binderType_1345_);
v_d_1337_ = v_binderType_1345_;
v_b_1338_ = v_body_1346_;
v___y_1339_ = v_a_1316_;
goto v___jp_1336_;
}
case 6:
{
lean_object* v_binderType_1347_; lean_object* v_body_1348_; 
v_binderType_1347_ = lean_ctor_get(v_e_1315_, 1);
v_body_1348_ = lean_ctor_get(v_e_1315_, 2);
lean_inc_ref(v_body_1348_);
lean_inc_ref(v_binderType_1347_);
v_d_1337_ = v_binderType_1347_;
v_b_1338_ = v_body_1348_;
v___y_1339_ = v_a_1316_;
goto v___jp_1336_;
}
case 8:
{
lean_object* v_type_1349_; lean_object* v_value_1350_; lean_object* v_body_1351_; lean_object* v___y_1352_; uint8_t v___y_1353_; 
v_type_1349_ = lean_ctor_get(v_e_1315_, 1);
v_value_1350_ = lean_ctor_get(v_e_1315_, 2);
v_body_1351_ = lean_ctor_get(v_e_1315_, 3);
lean_inc_ref(v_type_1349_);
lean_inc_ref(v_g_1314_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_type_1349_, v_a_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___y_1352_ = _res.v0;
v___y_1353_ = _res.v1;
}
if (v___y_1353_ == 0)
{
lean_object* v___y_1354_; uint8_t v___y_1355_; 
lean_dec(v___y_1352_);
lean_inc_ref(v_value_1350_);
lean_inc_ref(v_g_1314_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_value_1350_, v_a_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
lean_object* v___x_1356_; 
lean_dec(v___y_1354_);
lean_inc_ref(v_body_1351_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_body_1351_, v_a_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___x_1356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1356_, 0, _res.v0);
}
v___y_1330_ = v___x_1356_;
goto v___jp_1329_;
}
else
{
lean_dec_ref_known(v_e_1315_, 4);
lean_dec_ref(v_g_1314_);
struct lean_results_1 _res = {v___y_1354_, v___y_1355_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1315_, 4);
lean_dec_ref(v_g_1314_);
struct lean_results_1 _res = {v___y_1352_, v___y_1353_};
return _res;
}
}
case 5:
{
lean_object* v_fn_1357_; lean_object* v_arg_1358_; lean_object* v___y_1359_; uint8_t v___y_1360_; 
v_fn_1357_ = lean_ctor_get(v_e_1315_, 0);
v_arg_1358_ = lean_ctor_get(v_e_1315_, 1);
lean_inc_ref(v_fn_1357_);
lean_inc_ref(v_g_1314_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_fn_1357_, v_a_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___y_1359_ = _res.v0;
v___y_1360_ = _res.v1;
}
if (v___y_1360_ == 0)
{
lean_object* v___x_1361_; 
lean_dec(v___y_1359_);
lean_inc_ref(v_arg_1358_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_arg_1358_, v_a_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___x_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1361_, 0, _res.v0);
}
v___y_1330_ = v___x_1361_;
goto v___jp_1329_;
}
else
{
lean_dec_ref_known(v_e_1315_, 2);
lean_dec_ref(v_g_1314_);
struct lean_results_1 _res = {v___y_1359_, v___y_1360_};
return _res;
}
}
case 10:
{
lean_object* v_expr_1362_; lean_object* v___x_1363_; 
v_expr_1362_ = lean_ctor_get(v_e_1315_, 1);
lean_inc_ref(v_expr_1362_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_expr_1362_, v_a_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___x_1363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1363_, 0, _res.v0);
}
v___y_1330_ = v___x_1363_;
goto v___jp_1329_;
}
case 11:
{
lean_object* v_struct_1364_; lean_object* v___x_1365_; 
v_struct_1364_ = lean_ctor_get(v_e_1315_, 2);
lean_inc_ref(v_struct_1364_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_struct_1364_, v_a_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___x_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1365_, 0, _res.v0);
}
v___y_1330_ = v___x_1365_;
goto v___jp_1329_;
}
default: 
{
lean_object* v___x_1366_; 
lean_dec_ref(v_g_1314_);
v___x_1366_ = lean_box(0);
v_a_1324_ = v___x_1366_;
goto v___jp_1323_;
}
}
}
v___jp_1336_:
{
lean_object* v___y_1340_; uint8_t v___y_1341_; 
lean_inc_ref(v_g_1314_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_d_1337_, v___y_1339_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___y_1340_ = _res.v0;
v___y_1341_ = _res.v1;
}
if (v___y_1341_ == 0)
{
lean_object* v___x_1342_; 
lean_dec(v___y_1340_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1314_, v_b_1338_, v___y_1339_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___x_1342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1342_, 0, _res.v0);
}
v___y_1330_ = v___x_1342_;
goto v___jp_1329_;
}
else
{
lean_dec_ref(v_b_1338_);
lean_dec_ref(v_e_1315_);
lean_dec_ref(v_g_1314_);
struct lean_results_1 _res = {v___y_1340_, v___y_1341_};
return _res;
}
}
}
else
{
lean_object* v_a_1367_; uint8_t v_tag_1368_; 
lean_dec_ref(v_e_1315_);
lean_dec_ref(v_g_1314_);
v_a_1367_ = lean_ctor_get(v___x_1334_, 0);
lean_inc(v_a_1367_);
lean_dec_ref_known(v___x_1334_, 1);
v_tag_1368_ = 1;
struct lean_results_1 _res = {v_a_1367_, v_tag_1368_};
return _res;
}
}
v___jp_1323_:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; uint8_t v_tag_1328_; 
v___x_1325_ = lean_st_ref_take(v_a_1316_);
v___x_1326_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3___redArg(v___x_1325_, v_e_1315_, v_a_1324_);
v___x_1327_ = lean_st_ref_put(v_a_1316_, v___x_1326_);
v_tag_1328_ = 0;
struct lean_results_1 _res = {v_a_1324_, v_tag_1328_};
return _res;
}
v___jp_1329_:
{
if (lean_ptr_tag(v___y_1330_) == 0)
{
lean_object* v_a_1331_; 
v_a_1331_ = lean_ctor_get(v___y_1330_, 0);
lean_inc(v_a_1331_);
lean_dec_ref_known(v___y_1330_, 1);
v_a_1324_ = v_a_1331_;
goto v___jp_1323_;
}
else
{
lean_dec_ref(v_e_1315_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1330_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1330_);
lean_dec_ref(v___y_1330_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1___boxed(lean_object* v_g_1371_, lean_object* v_e_1372_, lean_object* v_a_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
lean_object* v_res_1380_; 
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v_g_1371_, v_e_1372_, v_a_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
v_res_1380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1380_, 0, _res.v0);
}
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
lean_dec(v___y_1374_);
lean_dec(v_a_1373_);
return v_res_1380_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__1(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1382_ = lean_box(0);
v___x_1383_ = lean_unsigned_to_nat(16u);
v___x_1384_ = lean_mk_array(v___x_1383_, v___x_1382_);
return v___x_1384_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__2(void){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1385_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__1, &l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__1_once, _init_l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__1);
v___x_1386_ = lean_unsigned_to_nat(0u);
v___x_1387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1386_);
lean_ctor_set(v___x_1387_, 1, v___x_1385_);
return v___x_1387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar(lean_object* v_e_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_){
_start:
{
lean_object* v___f_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___y_1398_; uint8_t v___y_1399_; 
v___f_1395_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__0));
v___x_1396_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__2, &l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__2_once, _init_l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___closed__2);
v___x_1397_ = lean_st_mk_ref(v___x_1396_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1(v___f_1395_, v_e_1388_, v___x_1397_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_);
v___y_1398_ = _res.v0;
v___y_1399_ = _res.v1;
}
if (v___y_1399_ == 0)
{
lean_object* v___x_1400_; uint8_t v_tag_1401_; 
v___x_1400_ = lean_st_ref_get(v___x_1397_);
lean_dec(v___x_1397_);
lean_dec(v___x_1400_);
v_tag_1401_ = 0;
struct lean_results_1 _res = {v___y_1398_, v_tag_1401_};
return _res;
}
else
{
lean_dec(v___x_1397_);
struct lean_results_1 _res = {v___y_1398_, v___y_1399_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar___boxed(lean_object* v_e_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_){
_start:
{
lean_object* v_res_1409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar(v_e_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_);
v_res_1409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1409_, 0, _res.v0);
}
lean_dec(v_a_1407_);
lean_dec_ref(v_a_1406_);
lean_dec(v_a_1405_);
lean_dec_ref(v_a_1404_);
lean_dec(v_a_1403_);
return v_res_1409_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2(lean_object* v_00_u03b2_1410_, lean_object* v_m_1411_, lean_object* v_a_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___redArg(v_m_1411_, v_a_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1414_, lean_object* v_m_1415_, lean_object* v_a_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2(v_00_u03b2_1414_, v_m_1415_, v_a_1416_);
lean_dec_ref(v_a_1416_);
lean_dec_ref(v_m_1415_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3(lean_object* v_00_u03b2_1418_, lean_object* v_m_1419_, lean_object* v_a_1420_, lean_object* v_b_1421_){
_start:
{
lean_object* v___x_1422_; 
v___x_1422_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3___redArg(v_m_1419_, v_a_1420_, v_b_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_1423_, lean_object* v_a_1424_, lean_object* v_x_1425_){
_start:
{
lean_object* v___x_1426_; 
v___x_1426_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___redArg(v_a_1424_, v_x_1425_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b2_1427_, lean_object* v_a_1428_, lean_object* v_x_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__2_spec__6(v_00_u03b2_1427_, v_a_1428_, v_x_1429_);
lean_dec(v_x_1429_);
lean_dec_ref(v_a_1428_);
return v_res_1430_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_1431_, lean_object* v_a_1432_, lean_object* v_x_1433_){
_start:
{
uint8_t v___x_1434_; 
v___x_1434_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___redArg(v_a_1432_, v_x_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8___boxed(lean_object* v_00_u03b2_1435_, lean_object* v_a_1436_, lean_object* v_x_1437_){
_start:
{
uint8_t v_res_1438_; lean_object* v_r_1439_; 
v_res_1438_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__8(v_00_u03b2_1435_, v_a_1436_, v_x_1437_);
lean_dec(v_x_1437_);
lean_dec_ref(v_a_1436_);
v_r_1439_ = lean_box(v_res_1438_);
return v_r_1439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9(lean_object* v_00_u03b2_1440_, lean_object* v_data_1441_){
_start:
{
lean_object* v___x_1442_; 
v___x_1442_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9___redArg(v_data_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__10(lean_object* v_00_u03b2_1443_, lean_object* v_a_1444_, lean_object* v_b_1445_, lean_object* v_x_1446_){
_start:
{
lean_object* v___x_1447_; 
v___x_1447_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__10___redArg(v_a_1444_, v_b_1445_, v_x_1446_);
return v___x_1447_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6(lean_object* v_as_1448_, size_t v_i_1449_, size_t v_stop_1450_, lean_object* v_b_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___redArg(v_as_1448_, v_i_1449_, v_stop_1450_, v_b_1451_, v___y_1452_, v___y_1453_, v___y_1455_, v___y_1456_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_as_1460_, lean_object* v_i_1461_, lean_object* v_stop_1462_, lean_object* v_b_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_){
_start:
{
size_t v_i_boxed_1470_; size_t v_stop_boxed_1471_; lean_object* v_res_1472_; 
v_i_boxed_1470_ = lean_unbox_usize(v_i_1461_);
lean_dec(v_i_1461_);
v_stop_boxed_1471_ = lean_unbox_usize(v_stop_1462_);
lean_dec(v_stop_1462_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_LocalContext_forM___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__0_spec__0_spec__2_spec__6(v_as_1460_, v_i_boxed_1470_, v_stop_boxed_1471_, v_b_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v_res_1472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1472_, 0, _res.v0);
}
lean_dec(v___y_1468_);
lean_dec_ref(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v___y_1464_);
lean_dec_ref(v_as_1460_);
return v_res_1472_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13(lean_object* v_00_u03b2_1473_, lean_object* v_i_1474_, lean_object* v_source_1475_, lean_object* v_target_1476_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13___redArg(v_i_1474_, v_source_1475_, v_target_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13_spec__14(lean_object* v_00_u03b2_1478_, lean_object* v_x_1479_, lean_object* v_x_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar_spec__1_spec__3_spec__9_spec__13_spec__14___redArg(v_x_1479_, v_x_1480_);
return v___x_1481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___redArg(lean_object* v_e_1482_, lean_object* v___y_1483_){
_start:
{
uint8_t v___x_1485_; 
v___x_1485_ = l_Lean_Expr_hasMVar(v_e_1482_);
if (v___x_1485_ == 0)
{
uint8_t v_tag_1486_; 
v_tag_1486_ = 0;
struct lean_results_1 _res = {v_e_1482_, v_tag_1486_};
return _res;
}
else
{
lean_object* v___x_1487_; lean_object* v_mctx_1488_; lean_object* v___x_1489_; lean_object* v_fst_1490_; lean_object* v_snd_1491_; lean_object* v___x_1492_; lean_object* v_cache_1493_; lean_object* v_zetaDeltaFVarIds_1494_; lean_object* v_postponed_1495_; lean_object* v_diag_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1505_; 
v___x_1487_ = lean_st_ref_get(v___y_1483_);
v_mctx_1488_ = lean_ctor_get(v___x_1487_, 0);
lean_inc_ref(v_mctx_1488_);
lean_dec(v___x_1487_);
v___x_1489_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1482_, v_mctx_1488_);
v_fst_1490_ = lean_ctor_get(v___x_1489_, 0);
lean_inc(v_fst_1490_);
v_snd_1491_ = lean_ctor_get(v___x_1489_, 1);
lean_inc(v_snd_1491_);
lean_dec_ref(v___x_1489_);
v___x_1492_ = lean_st_ref_take(v___y_1483_);
v_cache_1493_ = lean_ctor_get(v___x_1492_, 1);
v_zetaDeltaFVarIds_1494_ = lean_ctor_get(v___x_1492_, 2);
v_postponed_1495_ = lean_ctor_get(v___x_1492_, 3);
v_diag_1496_ = lean_ctor_get(v___x_1492_, 4);
v_isSharedCheck_1505_ = !lean_is_exclusive(v___x_1492_);
if (v_isSharedCheck_1505_ == 0)
{
lean_object* v_unused_1506_; 
v_unused_1506_ = lean_ctor_get(v___x_1492_, 0);
lean_dec(v_unused_1506_);
v___x_1498_ = v___x_1492_;
v_isShared_1499_ = v_isSharedCheck_1505_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_diag_1496_);
lean_inc(v_postponed_1495_);
lean_inc(v_zetaDeltaFVarIds_1494_);
lean_inc(v_cache_1493_);
lean_dec(v___x_1492_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1505_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1501_; 
if (v_isShared_1499_ == 0)
{
lean_ctor_set(v___x_1498_, 0, v_snd_1491_);
v___x_1501_ = v___x_1498_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_snd_1491_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_cache_1493_);
lean_ctor_set(v_reuseFailAlloc_1504_, 2, v_zetaDeltaFVarIds_1494_);
lean_ctor_set(v_reuseFailAlloc_1504_, 3, v_postponed_1495_);
lean_ctor_set(v_reuseFailAlloc_1504_, 4, v_diag_1496_);
v___x_1501_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
lean_object* v___x_1502_; uint8_t v_tag_1503_; 
v___x_1502_ = lean_st_ref_put(v___y_1483_, v___x_1501_);
v_tag_1503_ = 0;
struct lean_results_1 _res = {v_fst_1490_, v_tag_1503_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___redArg___boxed(lean_object* v_e_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___redArg(v_e_1507_, v___y_1508_);
v_res_1510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1510_, 0, _res.v0);
}
lean_dec(v___y_1508_);
return v_res_1510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0(lean_object* v_e_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___redArg(v_e_1511_, v___y_1513_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___boxed(lean_object* v_e_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_res_1525_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0(v_e_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
v_res_1525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1525_, 0, _res.v0);
}
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
return v_res_1525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertAfter_x27___lam__0(lean_object* v_type_1526_, lean_object* v_fvarId_1527_, lean_object* v_mvarId_1528_, lean_object* v_userName_1529_, lean_object* v_val_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_){
_start:
{
lean_object* v___y_1536_; uint8_t v___y_1537_; lean_object* v___y_1538_; uint8_t v___y_1539_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_assertAfter_x27_spec__0___redArg(v_type_1526_, v___y_1532_);
v___y_1536_ = _res.v0;
v___y_1537_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_1527_, v___y_1531_, v___y_1533_, v___y_1534_);
v___y_1538_ = _res.v0;
v___y_1539_ = _res.v1;
}
if (v___y_1539_ == 0)
{
lean_object* v___x_1540_; lean_object* v___y_1541_; uint8_t v___y_1542_; 
v___x_1540_ = lean_st_mk_ref(v___y_1538_);
lean_inc(v___y_1536_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Assert_0__Lean_MVarId_assertAfter_x27_findMaxFVar(v___y_1536_, v___x_1540_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
v___y_1541_ = _res.v0;
v___y_1542_ = _res.v1;
}
if (v___y_1542_ == 0)
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
lean_dec(v___y_1541_);
v___x_1543_ = lean_st_ref_get(v___x_1540_);
lean_dec(v___x_1540_);
v___x_1544_ = l_Lean_LocalDecl_fvarId(v___x_1543_);
lean_dec(v___x_1543_);
return l_Lean_MVarId_assertAfter(v_mvarId_1528_, v___x_1544_, v_userName_1529_, v___y_1536_, v_val_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
}
else
{
uint8_t v_tag_1547_; 
lean_dec(v___x_1540_);
lean_dec(v___y_1536_);
lean_dec_ref(v_val_1530_);
lean_dec(v_userName_1529_);
lean_dec(v_mvarId_1528_);
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1541_, v_tag_1547_};
return _res;
}
}
else
{
uint8_t v_tag_1548_; 
lean_dec(v___y_1536_);
lean_dec_ref(v_val_1530_);
lean_dec(v_userName_1529_);
lean_dec(v_mvarId_1528_);
v_tag_1548_ = 1;
struct lean_results_1 _res = {v___y_1538_, v_tag_1548_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertAfter_x27___lam__0___boxed(lean_object* v_type_1549_, lean_object* v_fvarId_1550_, lean_object* v_mvarId_1551_, lean_object* v_userName_1552_, lean_object* v_val_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_){
_start:
{
lean_object* v_res_1559_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assertAfter_x27___lam__0(v_type_1549_, v_fvarId_1550_, v_mvarId_1551_, v_userName_1552_, v_val_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_);
v_res_1559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1559_, 0, _res.v0);
}
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
return v_res_1559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertAfter_x27(lean_object* v_mvarId_1560_, lean_object* v_fvarId_1561_, lean_object* v_userName_1562_, lean_object* v_type_1563_, lean_object* v_val_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_){
_start:
{
lean_object* v___f_1570_; 
lean_inc(v_mvarId_1560_);
v___f_1570_ = lean_alloc_closure((void*)(l_Lean_MVarId_assertAfter_x27___lam__0___boxed), 10, 5);
lean_closure_set(v___f_1570_, 0, v_type_1563_);
lean_closure_set(v___f_1570_, 1, v_fvarId_1561_);
lean_closure_set(v___f_1570_, 2, v_mvarId_1560_);
lean_closure_set(v___f_1570_, 3, v_userName_1562_);
lean_closure_set(v___f_1570_, 4, v_val_1564_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(v_mvarId_1560_, v___f_1570_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertAfter_x27___boxed(lean_object* v_mvarId_1573_, lean_object* v_fvarId_1574_, lean_object* v_userName_1575_, lean_object* v_type_1576_, lean_object* v_val_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_){
_start:
{
lean_object* v_res_1583_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assertAfter_x27(v_mvarId_1573_, v_fvarId_1574_, v_userName_1575_, v_type_1576_, v_val_1577_, v_a_1578_, v_a_1579_, v_a_1580_, v_a_1581_);
v_res_1583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1583_, 0, _res.v0);
}
lean_dec(v_a_1581_);
lean_dec_ref(v_a_1580_);
lean_dec(v_a_1579_);
lean_dec_ref(v_a_1578_);
return v_res_1583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___redArg(lean_object* v_mvarId_1584_, lean_object* v_f_1585_, lean_object* v___y_1586_){
_start:
{
lean_object* v___x_1588_; lean_object* v_mctx_1589_; lean_object* v_cache_1590_; lean_object* v_zetaDeltaFVarIds_1591_; lean_object* v_postponed_1592_; lean_object* v_diag_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1604_; 
v___x_1588_ = lean_st_ref_take(v___y_1586_);
v_mctx_1589_ = lean_ctor_get(v___x_1588_, 0);
v_cache_1590_ = lean_ctor_get(v___x_1588_, 1);
v_zetaDeltaFVarIds_1591_ = lean_ctor_get(v___x_1588_, 2);
v_postponed_1592_ = lean_ctor_get(v___x_1588_, 3);
v_diag_1593_ = lean_ctor_get(v___x_1588_, 4);
v_isSharedCheck_1604_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1604_ == 0)
{
v___x_1595_ = v___x_1588_;
v_isShared_1596_ = v_isSharedCheck_1604_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_diag_1593_);
lean_inc(v_postponed_1592_);
lean_inc(v_zetaDeltaFVarIds_1591_);
lean_inc(v_cache_1590_);
lean_inc(v_mctx_1589_);
lean_dec(v___x_1588_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1604_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1600_; 
v___x_1597_ = lean_box(0);
v___x_1598_ = l_Lean_MetavarContext_modifyExprMVarLCtx(v_mctx_1589_, v_mvarId_1584_, v_f_1585_);
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 0, v___x_1598_);
v___x_1600_ = v___x_1595_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v___x_1598_);
lean_ctor_set(v_reuseFailAlloc_1603_, 1, v_cache_1590_);
lean_ctor_set(v_reuseFailAlloc_1603_, 2, v_zetaDeltaFVarIds_1591_);
lean_ctor_set(v_reuseFailAlloc_1603_, 3, v_postponed_1592_);
lean_ctor_set(v_reuseFailAlloc_1603_, 4, v_diag_1593_);
v___x_1600_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
lean_object* v___x_1601_; uint8_t v_tag_1602_; 
v___x_1601_ = lean_st_ref_put(v___y_1586_, v___x_1600_);
v_tag_1602_ = 0;
struct lean_results_1 _res = {v___x_1597_, v_tag_1602_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___redArg___boxed(lean_object* v_mvarId_1605_, lean_object* v_f_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v_res_1609_; 
{
struct lean_results_1 _res = l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___redArg(v_mvarId_1605_, v_f_1606_, v___y_1607_);
v_res_1609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1609_, 0, _res.v0);
}
lean_dec(v___y_1607_);
return v_res_1609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1(lean_object* v_mvarId_1610_, lean_object* v_f_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
return l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___redArg(v_mvarId_1610_, v_f_1611_, v___y_1613_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___boxed(lean_object* v_mvarId_1619_, lean_object* v_f_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
{
struct lean_results_1 _res = l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1(v_mvarId_1619_, v_f_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___redArg(lean_object* v_upperBound_1627_, lean_object* v_hs_1628_, lean_object* v_fst_1629_, lean_object* v_a_1630_, lean_object* v_b_1631_){
_start:
{
lean_object* v_a_1633_; uint8_t v___x_1637_; 
v___x_1637_ = lean_nat_dec_lt(v_a_1630_, v_upperBound_1627_);
if (v___x_1637_ == 0)
{
lean_dec(v_a_1630_);
return v_b_1631_;
}
else
{
lean_object* v___x_1638_; uint8_t v_kind_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1638_ = lean_array_fget_borrowed(v_hs_1628_, v_a_1630_);
v_kind_1639_ = lean_ctor_get_uint8(v___x_1638_, sizeof(void*)*3 + 1);
v___x_1640_ = lean_box(v_kind_1639_);
v___x_1641_ = lean_obj_tag_nat(v___x_1640_);
lean_dec(v___x_1640_);
v___x_1642_ = lean_unsigned_to_nat(0u);
v___x_1643_ = lean_nat_dec_eq(v___x_1641_, v___x_1642_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1644_ = lean_box(0);
v___x_1645_ = lean_array_get_borrowed(v___x_1644_, v_fst_1629_, v_a_1630_);
v___x_1646_ = l_Lean_LocalContext_setKind(v_b_1631_, v___x_1645_, v_kind_1639_);
v_a_1633_ = v___x_1646_;
goto v___jp_1632_;
}
else
{
v_a_1633_ = v_b_1631_;
goto v___jp_1632_;
}
}
v___jp_1632_:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1634_ = lean_unsigned_to_nat(1u);
v___x_1635_ = lean_nat_add(v_a_1630_, v___x_1634_);
lean_dec(v_a_1630_);
v_a_1630_ = v___x_1635_;
v_b_1631_ = v_a_1633_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___redArg___boxed(lean_object* v_upperBound_1647_, lean_object* v_hs_1648_, lean_object* v_fst_1649_, lean_object* v_a_1650_, lean_object* v_b_1651_){
_start:
{
lean_object* v_res_1652_; 
v_res_1652_ = l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___redArg(v_upperBound_1647_, v_hs_1648_, v_fst_1649_, v_a_1650_, v_b_1651_);
lean_dec_ref(v_fst_1649_);
lean_dec_ref(v_hs_1648_);
lean_dec(v_upperBound_1647_);
return v_res_1652_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___lam__0(lean_object* v___x_1653_, lean_object* v_hs_1654_, lean_object* v_fst_1655_, lean_object* v___x_1656_, lean_object* v_lctx_1657_){
_start:
{
lean_object* v___x_1658_; 
v___x_1658_ = l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___redArg(v___x_1653_, v_hs_1654_, v_fst_1655_, v___x_1656_, v_lctx_1657_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___lam__0___boxed(lean_object* v___x_1659_, lean_object* v_hs_1660_, lean_object* v_fst_1661_, lean_object* v___x_1662_, lean_object* v_lctx_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Lean_MVarId_assertHypotheses___lam__0(v___x_1659_, v_hs_1660_, v_fst_1661_, v___x_1662_, v_lctx_1663_);
lean_dec_ref(v_fst_1661_);
lean_dec_ref(v_hs_1660_);
lean_dec(v___x_1659_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__3(lean_object* v_as_1665_, size_t v_i_1666_, size_t v_stop_1667_, lean_object* v_b_1668_){
_start:
{
uint8_t v___x_1669_; 
v___x_1669_ = lean_usize_dec_eq(v_i_1666_, v_stop_1667_);
if (v___x_1669_ == 0)
{
size_t v___x_1670_; size_t v___x_1671_; lean_object* v___x_1672_; lean_object* v_userName_1673_; lean_object* v_type_1674_; uint8_t v_binderInfo_1675_; lean_object* v___x_1676_; 
v___x_1670_ = ((size_t)1ULL);
v___x_1671_ = lean_usize_sub(v_i_1666_, v___x_1670_);
v___x_1672_ = lean_array_uget_borrowed(v_as_1665_, v___x_1671_);
v_userName_1673_ = lean_ctor_get(v___x_1672_, 0);
v_type_1674_ = lean_ctor_get(v___x_1672_, 1);
v_binderInfo_1675_ = lean_ctor_get_uint8(v___x_1672_, sizeof(void*)*3);
lean_inc_ref(v_type_1674_);
lean_inc(v_userName_1673_);
v___x_1676_ = l_Lean_Expr_forallE___override(v_userName_1673_, v_type_1674_, v_b_1668_, v_binderInfo_1675_);
v_i_1666_ = v___x_1671_;
v_b_1668_ = v___x_1676_;
goto _start;
}
else
{
return v_b_1668_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__3___boxed(lean_object* v_as_1678_, lean_object* v_i_1679_, lean_object* v_stop_1680_, lean_object* v_b_1681_){
_start:
{
size_t v_i_boxed_1682_; size_t v_stop_boxed_1683_; lean_object* v_res_1684_; 
v_i_boxed_1682_ = lean_unbox_usize(v_i_1679_);
lean_dec(v_i_1679_);
v_stop_boxed_1683_ = lean_unbox_usize(v_stop_1680_);
lean_dec(v_stop_1680_);
v_res_1684_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__3(v_as_1678_, v_i_boxed_1682_, v_stop_boxed_1683_, v_b_1681_);
lean_dec_ref(v_as_1678_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__2(lean_object* v_as_1685_, size_t v_i_1686_, size_t v_stop_1687_, lean_object* v_b_1688_){
_start:
{
uint8_t v___x_1689_; 
v___x_1689_ = lean_usize_dec_eq(v_i_1686_, v_stop_1687_);
if (v___x_1689_ == 0)
{
lean_object* v___x_1690_; lean_object* v_value_1691_; lean_object* v___x_1692_; size_t v___x_1693_; size_t v___x_1694_; 
v___x_1690_ = lean_array_uget_borrowed(v_as_1685_, v_i_1686_);
v_value_1691_ = lean_ctor_get(v___x_1690_, 2);
lean_inc_ref(v_value_1691_);
v___x_1692_ = l_Lean_Expr_app___override(v_b_1688_, v_value_1691_);
v___x_1693_ = ((size_t)1ULL);
v___x_1694_ = lean_usize_add(v_i_1686_, v___x_1693_);
v_i_1686_ = v___x_1694_;
v_b_1688_ = v___x_1692_;
goto _start;
}
else
{
return v_b_1688_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__2___boxed(lean_object* v_as_1696_, lean_object* v_i_1697_, lean_object* v_stop_1698_, lean_object* v_b_1699_){
_start:
{
size_t v_i_boxed_1700_; size_t v_stop_boxed_1701_; lean_object* v_res_1702_; 
v_i_boxed_1700_ = lean_unbox_usize(v_i_1697_);
lean_dec(v_i_1697_);
v_stop_boxed_1701_ = lean_unbox_usize(v_stop_1698_);
lean_dec(v_stop_1698_);
v_res_1702_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__2(v_as_1696_, v_i_boxed_1700_, v_stop_boxed_1701_, v_b_1699_);
lean_dec_ref(v_as_1696_);
return v_res_1702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertHypotheses___lam__1(lean_object* v_mvarId_1703_, lean_object* v___x_1704_, uint8_t v___x_1705_, lean_object* v_hs_1706_, lean_object* v___x_1707_, lean_object* v___x_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v___y_1715_; lean_object* v___y_1716_; lean_object* v___y_1730_; uint8_t v___y_1731_; 
lean_inc(v_mvarId_1703_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1703_, v___x_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v___y_1732_; uint8_t v___y_1733_; 
lean_dec(v___y_1730_);
lean_inc(v_mvarId_1703_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1703_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v___y_1732_ = _res.v0;
v___y_1733_ = _res.v1;
}
if (v___y_1733_ == 0)
{
lean_object* v___y_1734_; uint8_t v___y_1735_; 
lean_inc(v_mvarId_1703_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1703_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v___y_1734_ = _res.v0;
v___y_1735_ = _res.v1;
}
if (v___y_1735_ == 0)
{
lean_object* v___y_1737_; uint8_t v___x_1745_; 
v___x_1745_ = lean_nat_dec_lt(v___x_1707_, v___x_1704_);
if (v___x_1745_ == 0)
{
v___y_1737_ = v___y_1734_;
goto v___jp_1736_;
}
else
{
size_t v___x_1746_; size_t v___x_1747_; lean_object* v___x_1748_; 
v___x_1746_ = lean_usize_of_nat(v___x_1704_);
v___x_1747_ = ((size_t)0ULL);
v___x_1748_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__3(v_hs_1706_, v___x_1746_, v___x_1747_, v___y_1734_);
v___y_1737_ = v___x_1748_;
goto v___jp_1736_;
}
v___jp_1736_:
{
lean_object* v___y_1738_; uint8_t v___y_1739_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_1737_, v___y_1732_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
if (v___y_1739_ == 0)
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_nat_dec_lt(v___x_1707_, v___x_1704_);
if (v___x_1740_ == 0)
{
lean_inc(v___y_1738_);
v___y_1715_ = v___y_1738_;
v___y_1716_ = v___y_1738_;
goto v___jp_1714_;
}
else
{
size_t v___x_1741_; size_t v___x_1742_; lean_object* v___x_1743_; 
v___x_1741_ = ((size_t)0ULL);
v___x_1742_ = lean_usize_of_nat(v___x_1704_);
lean_inc(v___y_1738_);
v___x_1743_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_assertHypotheses_spec__2(v_hs_1706_, v___x_1741_, v___x_1742_, v___y_1738_);
v___y_1715_ = v___y_1738_;
v___y_1716_ = v___x_1743_;
goto v___jp_1714_;
}
}
else
{
uint8_t v_tag_1744_; 
lean_dec(v___x_1707_);
lean_dec_ref(v_hs_1706_);
lean_dec(v___x_1704_);
lean_dec(v_mvarId_1703_);
v_tag_1744_ = 1;
struct lean_results_1 _res = {v___y_1738_, v_tag_1744_};
return _res;
}
}
}
else
{
uint8_t v_tag_1749_; 
lean_dec(v___y_1732_);
lean_dec(v___x_1707_);
lean_dec_ref(v_hs_1706_);
lean_dec(v___x_1704_);
lean_dec(v_mvarId_1703_);
v_tag_1749_ = 1;
struct lean_results_1 _res = {v___y_1734_, v_tag_1749_};
return _res;
}
}
else
{
uint8_t v_tag_1750_; 
lean_dec(v___x_1707_);
lean_dec_ref(v_hs_1706_);
lean_dec(v___x_1704_);
lean_dec(v_mvarId_1703_);
v_tag_1750_ = 1;
struct lean_results_1 _res = {v___y_1732_, v_tag_1750_};
return _res;
}
}
else
{
uint8_t v_tag_1751_; 
lean_dec(v___x_1707_);
lean_dec_ref(v_hs_1706_);
lean_dec(v___x_1704_);
lean_dec(v_mvarId_1703_);
v_tag_1751_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1751_};
return _res;
}
v___jp_1714_:
{
lean_object* v___y_1717_; uint8_t v___y_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; uint8_t v___x_1721_; lean_object* v___y_1722_; uint8_t v___y_1723_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assert_spec__0___redArg(v_mvarId_1703_, v___y_1716_, v___y_1710_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
lean_dec(v___y_1717_);
v___x_1719_ = l_Lean_Expr_mvarId_x21(v___y_1715_);
lean_dec_ref(v___y_1715_);
v___x_1720_ = lean_box(0);
v___x_1721_ = 1;
lean_inc(v___x_1704_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___x_1719_, v___x_1704_, v___x_1720_, v___x_1705_, v___x_1721_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v___y_1722_ = _res.v0;
v___y_1723_ = _res.v1;
}
if (v___y_1723_ == 0)
{
lean_object* v_fst_1724_; lean_object* v_snd_1725_; lean_object* v___f_1726_; lean_object* v___y_1727_; uint8_t v___y_1728_; uint8_t v_tag_1729_; 
v_fst_1724_ = lean_ctor_get(v___y_1722_, 0);
v_snd_1725_ = lean_ctor_get(v___y_1722_, 1);
lean_inc(v_fst_1724_);
v___f_1726_ = lean_alloc_closure((void*)(l_Lean_MVarId_assertHypotheses___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1726_, 0, v___x_1704_);
lean_closure_set(v___f_1726_, 1, v_hs_1706_);
lean_closure_set(v___f_1726_, 2, v_fst_1724_);
lean_closure_set(v___f_1726_, 3, v___x_1707_);
lean_inc(v_snd_1725_);
{
struct lean_results_1 _res = l_Lean_MVarId_modifyLCtx___at___00Lean_MVarId_assertHypotheses_spec__1___redArg(v_snd_1725_, v___f_1726_, v___y_1710_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
lean_dec(v___y_1727_);
v_tag_1729_ = 0;
struct lean_results_1 _res = {v___y_1722_, v_tag_1729_};
return _res;
}
else
{
lean_dec(v___x_1707_);
lean_dec_ref(v_hs_1706_);
lean_dec(v___x_1704_);
struct lean_results_1 _res = {v___y_1722_, v___y_1723_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___lam__1___boxed(lean_object* v_mvarId_1752_, lean_object* v___x_1753_, lean_object* v___x_1754_, lean_object* v_hs_1755_, lean_object* v___x_1756_, lean_object* v___x_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
uint8_t v___x_2302__boxed_1763_; lean_object* v_res_1764_; 
v___x_2302__boxed_1763_ = lean_unbox(v___x_1754_);
{
struct lean_results_1 _res = l_Lean_MVarId_assertHypotheses___lam__1(v_mvarId_1752_, v___x_1753_, v___x_2302__boxed_1763_, v_hs_1755_, v___x_1756_, v___x_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_);
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
return v_res_1764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assertHypotheses(lean_object* v_mvarId_1770_, lean_object* v_hs_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_){
_start:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1777_ = lean_array_get_size(v_hs_1771_);
v___x_1778_ = lean_unsigned_to_nat(0u);
v___x_1779_ = lean_nat_dec_eq(v___x_1777_, v___x_1778_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___f_1782_; 
v___x_1780_ = ((lean_object*)(l_Lean_MVarId_assertHypotheses___closed__1));
v___x_1781_ = lean_box(v___x_1779_);
lean_inc(v_mvarId_1770_);
v___f_1782_ = lean_alloc_closure((void*)(l_Lean_MVarId_assertHypotheses___lam__1___boxed), 11, 6);
lean_closure_set(v___f_1782_, 0, v_mvarId_1770_);
lean_closure_set(v___f_1782_, 1, v___x_1777_);
lean_closure_set(v___f_1782_, 2, v___x_1781_);
lean_closure_set(v___f_1782_, 3, v_hs_1771_);
lean_closure_set(v___f_1782_, 4, v___x_1778_);
lean_closure_set(v___f_1782_, 5, v___x_1780_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assert_spec__1___redArg(v_mvarId_1770_, v___f_1782_, v_a_1772_, v_a_1773_, v_a_1774_, v_a_1775_);
}
else
{
lean_object* v___x_1785_; lean_object* v___x_1786_; uint8_t v_tag_1787_; 
lean_dec_ref(v_hs_1771_);
v___x_1785_ = ((lean_object*)(l_Lean_MVarId_assertHypotheses___closed__2));
v___x_1786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1785_);
lean_ctor_set(v___x_1786_, 1, v_mvarId_1770_);
v_tag_1787_ = 0;
struct lean_results_1 _res = {v___x_1786_, v_tag_1787_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assertHypotheses___boxed(lean_object* v_mvarId_1788_, lean_object* v_hs_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_){
_start:
{
lean_object* v_res_1795_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assertHypotheses(v_mvarId_1788_, v_hs_1789_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_);
v_res_1795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1795_, 0, _res.v0);
}
lean_dec(v_a_1793_);
lean_dec_ref(v_a_1792_);
lean_dec(v_a_1791_);
lean_dec_ref(v_a_1790_);
return v_res_1795_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0(lean_object* v_upperBound_1796_, lean_object* v_hs_1797_, lean_object* v_fst_1798_, lean_object* v_inst_1799_, lean_object* v_R_1800_, lean_object* v_a_1801_, lean_object* v_b_1802_, lean_object* v_c_1803_){
_start:
{
lean_object* v___x_1804_; 
v___x_1804_ = l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___redArg(v_upperBound_1796_, v_hs_1797_, v_fst_1798_, v_a_1801_, v_b_1802_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0___boxed(lean_object* v_upperBound_1805_, lean_object* v_hs_1806_, lean_object* v_fst_1807_, lean_object* v_inst_1808_, lean_object* v_R_1809_, lean_object* v_a_1810_, lean_object* v_b_1811_, lean_object* v_c_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_assertHypotheses_spec__0(v_upperBound_1805_, v_hs_1806_, v_fst_1807_, v_inst_1808_, v_R_1809_, v_a_1810_, v_b_1811_, v_c_1812_);
lean_dec_ref(v_fst_1807_);
lean_dec_ref(v_hs_1806_);
lean_dec(v_upperBound_1805_);
return v_res_1813_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_InfoTree_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_ForEachExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Assert(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Assert(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* initialize_Lean_Elab_InfoTree_Main(uint8_t builtin);
lean_object* initialize_Lean_Util_ForEachExpr(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Assert(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Assert(builtin);
}
#ifdef __cplusplus
}
#endif
