// Lean compiler output
// Module: Lean.Meta.Sym.AlphaShareBuilder
// Imports: public import Lean.Meta.Sym.SymM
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_HashMap_instInhabited___redArg();
lean_object* l_EStateM_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_EStateM_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_seqRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvar___override(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_read___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lit___override(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_Meta_Sym_isDebugEnabled___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "__dummy__"};
static const lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 141, 137, 132, 208, 124, 31, 129)}};
static const lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0(lean_object*, lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Meta.Sym.Internal.Sym.assertShared"};
static const lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "assertion violation: isSameExpr prev.expr e\n\n"};
static const lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Internal_Sym_share1___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__0_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Internal_Sym_assertShared___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__1_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_isDebugEnabled___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__0_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__1_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__2_value)}};
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonSymM___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Sym.Internal.liftBuilderM"};
static const lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_liftBuilderM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_liftBuilderM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Meta.Sym.Internal.Builder.assertShared"};
static const lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 121, .m_capacity = 121, .m_length = 116, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Sym.AlphaShareBuilder.3401574005._hygCtx._hyg.9.0 ).set.contains ⟨e⟩\n\n"};
static const lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__0_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__1, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__1_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__2_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_map, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__3_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__0_value)}};
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__4_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_pure, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__5_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_seqRight, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__4_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__5_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__1_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__2_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__6_value)}};
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__7_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_bind, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__7_value),((lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__8_value)}};
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Internal_Builder_share1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__11 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__11_value;
static const lean_closure_object l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Internal_Builder_assertShared___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__12 = (const lean_object*)&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13;
static lean_once_cell_t l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLitS___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLitS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMVarS___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMVarS(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateAppS_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateAppS!"};
static const lean_object* l_Lean_Expr_updateAppS_x21___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_updateAppS_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_Expr_updateAppS_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "application expected"};
static const lean_object* l_Lean_Expr_updateAppS_x21___redArg___closed__1 = (const lean_object*)&l_Lean_Expr_updateAppS_x21___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Expr_updateAppS_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateAppS_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppS_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppS_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateMDataS_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Expr.updateMDataS!"};
static const lean_object* l_Lean_Expr_updateMDataS_x21___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_updateMDataS_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_Expr_updateMDataS_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "mdata expected"};
static const lean_object* l_Lean_Expr_updateMDataS_x21___redArg___closed__1 = (const lean_object*)&l_Lean_Expr_updateMDataS_x21___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Expr_updateMDataS_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateMDataS_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_updateMDataS_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateMDataS_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateProjS_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.updateProjS!"};
static const lean_object* l_Lean_Expr_updateProjS_x21___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_updateProjS_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_Expr_updateProjS_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l_Lean_Expr_updateProjS_x21___redArg___closed__1 = (const lean_object*)&l_Lean_Expr_updateProjS_x21___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Expr_updateProjS_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateProjS_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_updateProjS_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateProjS_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateForallS_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateForallS!"};
static const lean_object* l_Lean_Expr_updateForallS_x21___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_updateForallS_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_Expr_updateForallS_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "forall expected"};
static const lean_object* l_Lean_Expr_updateForallS_x21___redArg___closed__1 = (const lean_object*)&l_Lean_Expr_updateForallS_x21___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Expr_updateForallS_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateForallS_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallS_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallS_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateLambdaS_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Expr.updateLambdaS!"};
static const lean_object* l_Lean_Expr_updateLambdaS_x21___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_updateLambdaS_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_Expr_updateLambdaS_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "lambda expected"};
static const lean_object* l_Lean_Expr_updateLambdaS_x21___redArg___closed__1 = (const lean_object*)&l_Lean_Expr_updateLambdaS_x21___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Expr_updateLambdaS_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateLambdaS_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaS_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaS_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_updateLetS_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.updateLetS!"};
static const lean_object* l_Lean_Expr_updateLetS_x21___redArg___closed__0 = (const lean_object*)&l_Lean_Expr_updateLetS_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_Expr_updateLetS_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "let expression expected"};
static const lean_object* l_Lean_Expr_updateLetS_x21___redArg___closed__1 = (const lean_object*)&l_Lean_Expr_updateLetS_x21___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Expr_updateLetS_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_updateLetS_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetS_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetS_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRangeS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__0(lean_object* v_share1_1_, lean_object* v_inst_2_, lean_object* v_e_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_apply_1(v_share1_1_, v_e_3_);
v___x_5_ = lean_apply_2(v_inst_2_, lean_box(0), v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__1(lean_object* v_assertShared_6_, lean_object* v_inst_7_, lean_object* v_e_8_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_apply_1(v_assertShared_6_, v_e_8_);
v___x_10_ = lean_apply_2(v_inst_7_, lean_box(0), v___x_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg(lean_object* v_inst_11_, lean_object* v_inst_12_){
_start:
{
lean_object* v_share1_13_; lean_object* v_assertShared_14_; lean_object* v_isDebugEnabled_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_25_; 
v_share1_13_ = lean_ctor_get(v_inst_12_, 0);
v_assertShared_14_ = lean_ctor_get(v_inst_12_, 1);
v_isDebugEnabled_15_ = lean_ctor_get(v_inst_12_, 2);
v_isSharedCheck_25_ = !lean_is_exclusive(v_inst_12_);
if (v_isSharedCheck_25_ == 0)
{
v___x_17_ = v_inst_12_;
v_isShared_18_ = v_isSharedCheck_25_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_isDebugEnabled_15_);
lean_inc(v_assertShared_14_);
lean_inc(v_share1_13_);
lean_dec(v_inst_12_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_25_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___f_19_; lean_object* v___f_20_; lean_object* v___x_21_; lean_object* v___x_23_; 
lean_inc_n(v_inst_11_, 2);
v___f_19_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_19_, 0, v_share1_13_);
lean_closure_set(v___f_19_, 1, v_inst_11_);
v___f_20_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__1), 3, 2);
lean_closure_set(v___f_20_, 0, v_assertShared_14_);
lean_closure_set(v___f_20_, 1, v_inst_11_);
v___x_21_ = lean_apply_2(v_inst_11_, lean_box(0), v_isDebugEnabled_15_);
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 2, v___x_21_);
lean_ctor_set(v___x_17_, 1, v___f_20_);
lean_ctor_set(v___x_17_, 0, v___f_19_);
v___x_23_ = v___x_17_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v___f_19_);
lean_ctor_set(v_reuseFailAlloc_24_, 1, v___f_20_);
lean_ctor_set(v_reuseFailAlloc_24_, 2, v___x_21_);
v___x_23_ = v_reuseFailAlloc_24_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
return v___x_23_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift(lean_object* v_m_26_, lean_object* v_n_27_, lean_object* v_inst_28_, lean_object* v_inst_29_){
_start:
{
lean_object* v_share1_30_; lean_object* v_assertShared_31_; lean_object* v_isDebugEnabled_32_; lean_object* v___x_34_; uint8_t v_isShared_35_; uint8_t v_isSharedCheck_42_; 
v_share1_30_ = lean_ctor_get(v_inst_29_, 0);
v_assertShared_31_ = lean_ctor_get(v_inst_29_, 1);
v_isDebugEnabled_32_ = lean_ctor_get(v_inst_29_, 2);
v_isSharedCheck_42_ = !lean_is_exclusive(v_inst_29_);
if (v_isSharedCheck_42_ == 0)
{
v___x_34_ = v_inst_29_;
v_isShared_35_ = v_isSharedCheck_42_;
goto v_resetjp_33_;
}
else
{
lean_inc(v_isDebugEnabled_32_);
lean_inc(v_assertShared_31_);
lean_inc(v_share1_30_);
lean_dec(v_inst_29_);
v___x_34_ = lean_box(0);
v_isShared_35_ = v_isSharedCheck_42_;
goto v_resetjp_33_;
}
v_resetjp_33_:
{
lean_object* v___f_36_; lean_object* v___f_37_; lean_object* v___x_38_; lean_object* v___x_40_; 
lean_inc_n(v_inst_28_, 2);
v___f_36_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_36_, 0, v_share1_30_);
lean_closure_set(v___f_36_, 1, v_inst_28_);
v___f_37_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonOfMonadLift___redArg___lam__1), 3, 2);
lean_closure_set(v___f_37_, 0, v_assertShared_31_);
lean_closure_set(v___f_37_, 1, v_inst_28_);
v___x_38_ = lean_apply_2(v_inst_28_, lean_box(0), v_isDebugEnabled_32_);
if (v_isShared_35_ == 0)
{
lean_ctor_set(v___x_34_, 2, v___x_38_);
lean_ctor_set(v___x_34_, 1, v___f_37_);
lean_ctor_set(v___x_34_, 0, v___f_36_);
v___x_40_ = v___x_34_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___f_36_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v___f_37_);
lean_ctor_set(v_reuseFailAlloc_41_, 2, v___x_38_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__2(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_46_ = lean_box(0);
v___x_47_ = ((lean_object*)(l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__1));
v___x_48_ = l_Lean_mkConst(v___x_47_, v___x_46_);
return v___x_48_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy(void){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__2, &l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__2_once, _init_l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy___closed__2);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_50_, lean_object* v_x_51_, lean_object* v_x_52_, lean_object* v_x_53_){
_start:
{
lean_object* v_ks_54_; lean_object* v_vs_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_79_; 
v_ks_54_ = lean_ctor_get(v_x_50_, 0);
v_vs_55_ = lean_ctor_get(v_x_50_, 1);
v_isSharedCheck_79_ = !lean_is_exclusive(v_x_50_);
if (v_isSharedCheck_79_ == 0)
{
v___x_57_ = v_x_50_;
v_isShared_58_ = v_isSharedCheck_79_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_vs_55_);
lean_inc(v_ks_54_);
lean_dec(v_x_50_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_79_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___x_59_; uint8_t v___x_60_; 
v___x_59_ = lean_array_get_size(v_ks_54_);
v___x_60_ = lean_nat_dec_lt(v_x_51_, v___x_59_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_64_; 
lean_dec(v_x_51_);
v___x_61_ = lean_array_push(v_ks_54_, v_x_52_);
v___x_62_ = lean_array_push(v_vs_55_, v_x_53_);
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 1, v___x_62_);
lean_ctor_set(v___x_57_, 0, v___x_61_);
v___x_64_ = v___x_57_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v___x_61_);
lean_ctor_set(v_reuseFailAlloc_65_, 1, v___x_62_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
return v___x_64_;
}
}
else
{
lean_object* v_k_x27_66_; uint8_t v___x_67_; 
v_k_x27_66_ = lean_array_fget_borrowed(v_ks_54_, v_x_51_);
v___x_67_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_52_, v_k_x27_66_);
if (v___x_67_ == 0)
{
lean_object* v___x_69_; 
if (v_isShared_58_ == 0)
{
v___x_69_ = v___x_57_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_ks_54_);
lean_ctor_set(v_reuseFailAlloc_73_, 1, v_vs_55_);
v___x_69_ = v_reuseFailAlloc_73_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = lean_unsigned_to_nat(1u);
v___x_71_ = lean_nat_add(v_x_51_, v___x_70_);
lean_dec(v_x_51_);
v_x_50_ = v___x_69_;
v_x_51_ = v___x_71_;
goto _start;
}
}
else
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_77_; 
v___x_74_ = lean_array_fset(v_ks_54_, v_x_51_, v_x_52_);
v___x_75_ = lean_array_fset(v_vs_55_, v_x_51_, v_x_53_);
lean_dec(v_x_51_);
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 1, v___x_75_);
lean_ctor_set(v___x_57_, 0, v___x_74_);
v___x_77_ = v___x_57_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_74_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v___x_75_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3___redArg(lean_object* v_n_80_, lean_object* v_k_81_, lean_object* v_v_82_){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_84_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4___redArg(v_n_80_, v___x_83_, v_k_81_, v_v_82_);
return v___x_84_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(lean_object* v_x_86_, size_t v_x_87_, size_t v_x_88_, lean_object* v_x_89_, lean_object* v_x_90_){
_start:
{
if (lean_ptr_tag(v_x_86_) == 0)
{
lean_object* v_es_91_; size_t v___x_92_; size_t v___x_93_; lean_object* v_j_94_; lean_object* v___x_95_; uint8_t v___x_96_; 
v_es_91_ = lean_ctor_get(v_x_86_, 0);
v___x_92_ = ((size_t)31ULL);
v___x_93_ = lean_usize_land(v_x_87_, v___x_92_);
v_j_94_ = lean_usize_to_nat(v___x_93_);
v___x_95_ = lean_array_get_size(v_es_91_);
v___x_96_ = lean_nat_dec_lt(v_j_94_, v___x_95_);
if (v___x_96_ == 0)
{
lean_dec(v_j_94_);
lean_dec(v_x_90_);
lean_dec_ref(v_x_89_);
return v_x_86_;
}
else
{
lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_136_; 
lean_inc_ref(v_es_91_);
v_isSharedCheck_136_ = !lean_is_exclusive(v_x_86_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; 
v_unused_137_ = lean_ctor_get(v_x_86_, 0);
lean_dec(v_unused_137_);
v___x_98_ = v_x_86_;
v_isShared_99_ = v_isSharedCheck_136_;
goto v_resetjp_97_;
}
else
{
lean_dec(v_x_86_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_136_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v_xs_100_; lean_object* v_v_101_; lean_object* v___x_102_; lean_object* v_xs_x27_103_; lean_object* v___y_105_; 
v_xs_100_ = lean_ensure_exclusive_array(v_es_91_);
v_v_101_ = lean_array_fget_borrowed(v_xs_100_, v_j_94_);
v___x_102_ = lean_box(0);
v_xs_x27_103_ = lean_array_fset_exclusive_no_dec(v_xs_100_, v_j_94_, v___x_102_);
switch(lean_obj_tag(v_v_101_))
{
case 0:
{
lean_object* v_key_110_; lean_object* v_val_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_121_; 
v_key_110_ = lean_ctor_get(v_v_101_, 0);
v_val_111_ = lean_ctor_get(v_v_101_, 1);
v_isSharedCheck_121_ = !lean_is_exclusive(v_v_101_);
if (v_isSharedCheck_121_ == 0)
{
v___x_113_ = v_v_101_;
v_isShared_114_ = v_isSharedCheck_121_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_val_111_);
lean_inc(v_key_110_);
lean_dec(v_v_101_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_121_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
uint8_t v___x_115_; 
v___x_115_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_89_, v_key_110_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; 
lean_del_object(v___x_113_);
v___x_116_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_110_, v_val_111_, v_x_89_, v_x_90_);
v___x_117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_117_, 0, v___x_116_);
v___y_105_ = v___x_117_;
goto v___jp_104_;
}
else
{
lean_object* v___x_119_; 
lean_dec(v_val_111_);
lean_dec(v_key_110_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 1, v_x_90_);
lean_ctor_set(v___x_113_, 0, v_x_89_);
v___x_119_ = v___x_113_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v_x_89_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v_x_90_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
v___y_105_ = v___x_119_;
goto v___jp_104_;
}
}
}
}
case 1:
{
lean_object* v_node_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_134_; 
v_node_122_ = lean_ctor_get(v_v_101_, 0);
v_isSharedCheck_134_ = !lean_is_exclusive(v_v_101_);
if (v_isSharedCheck_134_ == 0)
{
v___x_124_ = v_v_101_;
v_isShared_125_ = v_isSharedCheck_134_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_node_122_);
lean_dec(v_v_101_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_134_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
size_t v___x_126_; size_t v___x_127_; size_t v___x_128_; size_t v___x_129_; lean_object* v___x_130_; lean_object* v___x_132_; 
v___x_126_ = ((size_t)5ULL);
v___x_127_ = lean_usize_shift_right(v_x_87_, v___x_126_);
v___x_128_ = ((size_t)1ULL);
v___x_129_ = lean_usize_add(v_x_88_, v___x_128_);
v___x_130_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(v_node_122_, v___x_127_, v___x_129_, v_x_89_, v_x_90_);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 0, v___x_130_);
v___x_132_ = v___x_124_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_130_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
v___y_105_ = v___x_132_;
goto v___jp_104_;
}
}
}
case 2:
{
lean_object* v___x_135_; 
v___x_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_135_, 0, v_x_89_);
lean_ctor_set(v___x_135_, 1, v_x_90_);
v___y_105_ = v___x_135_;
goto v___jp_104_;
}
default: LEAN_UNREACHABLE();
}
v___jp_104_:
{
lean_object* v___x_106_; lean_object* v___x_108_; 
v___x_106_ = lean_array_fset(v_xs_x27_103_, v_j_94_, v___y_105_);
lean_dec(v_j_94_);
if (v_isShared_99_ == 0)
{
lean_ctor_set(v___x_98_, 0, v___x_106_);
v___x_108_ = v___x_98_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v___x_106_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
return v___x_108_;
}
}
}
}
}
else
{
lean_object* v_ks_138_; lean_object* v_vs_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_157_; 
v_ks_138_ = lean_ctor_get(v_x_86_, 0);
v_vs_139_ = lean_ctor_get(v_x_86_, 1);
v_isSharedCheck_157_ = !lean_is_exclusive(v_x_86_);
if (v_isSharedCheck_157_ == 0)
{
v___x_141_ = v_x_86_;
v_isShared_142_ = v_isSharedCheck_157_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_vs_139_);
lean_inc(v_ks_138_);
lean_dec(v_x_86_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_157_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_144_; 
if (v_isShared_142_ == 0)
{
v___x_144_ = v___x_141_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_ks_138_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_vs_139_);
v___x_144_ = v_reuseFailAlloc_156_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
lean_object* v_newNode_145_; size_t v___x_146_; uint8_t v___x_147_; 
v_newNode_145_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3___redArg(v___x_144_, v_x_89_, v_x_90_);
v___x_146_ = ((size_t)7ULL);
v___x_147_ = lean_usize_dec_le(v___x_146_, v_x_88_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_148_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_145_);
v___x_149_ = lean_unsigned_to_nat(4u);
v___x_150_ = lean_nat_dec_lt(v___x_148_, v___x_149_);
lean_dec(v___x_148_);
if (v___x_150_ == 0)
{
lean_object* v_ks_151_; lean_object* v_vs_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v_ks_151_ = lean_ctor_get(v_newNode_145_, 0);
lean_inc_ref(v_ks_151_);
v_vs_152_ = lean_ctor_get(v_newNode_145_, 1);
lean_inc_ref(v_vs_152_);
lean_dec_ref(v_newNode_145_);
v___x_153_ = lean_unsigned_to_nat(0u);
v___x_154_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___closed__0);
v___x_155_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg(v_x_88_, v_ks_151_, v_vs_152_, v___x_153_, v___x_154_);
lean_dec_ref(v_vs_152_);
lean_dec_ref(v_ks_151_);
return v___x_155_;
}
else
{
return v_newNode_145_;
}
}
else
{
return v_newNode_145_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg(size_t v_depth_158_, lean_object* v_keys_159_, lean_object* v_vals_160_, lean_object* v_i_161_, lean_object* v_entries_162_){
_start:
{
lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_163_ = lean_array_get_size(v_keys_159_);
v___x_164_ = lean_nat_dec_lt(v_i_161_, v___x_163_);
if (v___x_164_ == 0)
{
lean_dec(v_i_161_);
return v_entries_162_;
}
else
{
lean_object* v_k_165_; lean_object* v_v_166_; uint64_t v___x_167_; size_t v_h_168_; size_t v___x_169_; lean_object* v___x_170_; size_t v___x_171_; size_t v___x_172_; size_t v___x_173_; size_t v_h_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v_k_165_ = lean_array_fget_borrowed(v_keys_159_, v_i_161_);
v_v_166_ = lean_array_fget_borrowed(v_vals_160_, v_i_161_);
v___x_167_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_k_165_);
v_h_168_ = lean_uint64_to_usize(v___x_167_);
v___x_169_ = ((size_t)5ULL);
v___x_170_ = lean_unsigned_to_nat(1u);
v___x_171_ = ((size_t)1ULL);
v___x_172_ = lean_usize_sub(v_depth_158_, v___x_171_);
v___x_173_ = lean_usize_mul(v___x_169_, v___x_172_);
v_h_174_ = lean_usize_shift_right(v_h_168_, v___x_173_);
v___x_175_ = lean_nat_add(v_i_161_, v___x_170_);
lean_dec(v_i_161_);
lean_inc(v_v_166_);
lean_inc(v_k_165_);
v___x_176_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(v_entries_162_, v_h_174_, v_depth_158_, v_k_165_, v_v_166_);
v_i_161_ = v___x_175_;
v_entries_162_ = v___x_176_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_depth_178_, lean_object* v_keys_179_, lean_object* v_vals_180_, lean_object* v_i_181_, lean_object* v_entries_182_){
_start:
{
size_t v_depth_boxed_183_; lean_object* v_res_184_; 
v_depth_boxed_183_ = lean_unbox_usize(v_depth_178_);
lean_dec(v_depth_178_);
v_res_184_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg(v_depth_boxed_183_, v_keys_179_, v_vals_180_, v_i_181_, v_entries_182_);
lean_dec_ref(v_vals_180_);
lean_dec_ref(v_keys_179_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg___boxed(lean_object* v_x_185_, lean_object* v_x_186_, lean_object* v_x_187_, lean_object* v_x_188_, lean_object* v_x_189_){
_start:
{
size_t v_x_1866__boxed_190_; size_t v_x_1867__boxed_191_; lean_object* v_res_192_; 
v_x_1866__boxed_190_ = lean_unbox_usize(v_x_186_);
lean_dec(v_x_186_);
v_x_1867__boxed_191_ = lean_unbox_usize(v_x_187_);
lean_dec(v_x_187_);
v_res_192_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(v_x_185_, v_x_1866__boxed_190_, v_x_1867__boxed_191_, v_x_188_, v_x_189_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1___redArg(lean_object* v_x_193_, lean_object* v_x_194_, lean_object* v_x_195_){
_start:
{
uint64_t v___x_196_; size_t v___x_197_; size_t v___x_198_; lean_object* v___x_199_; 
v___x_196_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_194_);
v___x_197_ = lean_uint64_to_usize(v___x_196_);
v___x_198_ = ((size_t)1ULL);
v___x_199_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(v_x_193_, v___x_197_, v___x_198_, v_x_194_, v_x_195_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg(lean_object* v_keys_200_, lean_object* v_k_201_, lean_object* v_miss_202_, size_t v_i_203_){
_start:
{
size_t v___x_204_; uint8_t v___x_205_; 
v___x_204_ = lean_array_size(v_keys_200_);
v___x_205_ = lean_usize_dec_lt(v_i_203_, v___x_204_);
if (v___x_205_ == 0)
{
lean_inc_ref(v_miss_202_);
return v_miss_202_;
}
else
{
lean_object* v_key_206_; uint8_t v___x_207_; 
v_key_206_ = lean_array_uget_borrowed(v_keys_200_, v_i_203_);
v___x_207_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_201_, v_key_206_);
if (v___x_207_ == 0)
{
size_t v___x_208_; size_t v___x_209_; 
v___x_208_ = ((size_t)1ULL);
v___x_209_ = lean_usize_add(v_i_203_, v___x_208_);
v_i_203_ = v___x_209_;
goto _start;
}
else
{
lean_inc(v_key_206_);
return v_key_206_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg___boxed(lean_object* v_keys_211_, lean_object* v_k_212_, lean_object* v_miss_213_, lean_object* v_i_214_){
_start:
{
size_t v_i_boxed_215_; lean_object* v_res_216_; 
v_i_boxed_215_ = lean_unbox_usize(v_i_214_);
lean_dec(v_i_214_);
v_res_216_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg(v_keys_211_, v_k_212_, v_miss_213_, v_i_boxed_215_);
lean_dec_ref(v_miss_213_);
lean_dec_ref(v_k_212_);
lean_dec_ref(v_keys_211_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(lean_object* v_x_217_, size_t v_x_218_, lean_object* v_x_219_, lean_object* v_x_220_){
_start:
{
if (lean_ptr_tag(v_x_217_) == 0)
{
lean_object* v_es_221_; lean_object* v___x_222_; size_t v___x_223_; size_t v___x_224_; lean_object* v_j_225_; lean_object* v___x_226_; 
v_es_221_ = lean_ctor_get(v_x_217_, 0);
v___x_222_ = lean_box(2);
v___x_223_ = ((size_t)31ULL);
v___x_224_ = lean_usize_land(v_x_218_, v___x_223_);
v_j_225_ = lean_usize_to_nat(v___x_224_);
v___x_226_ = lean_array_get_borrowed(v___x_222_, v_es_221_, v_j_225_);
lean_dec(v_j_225_);
switch(lean_obj_tag(v___x_226_))
{
case 0:
{
lean_object* v_key_227_; uint8_t v___x_228_; 
v_key_227_ = lean_ctor_get(v___x_226_, 0);
v___x_228_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_219_, v_key_227_);
if (v___x_228_ == 0)
{
lean_inc_ref(v_x_220_);
return v_x_220_;
}
else
{
lean_inc(v_key_227_);
return v_key_227_;
}
}
case 1:
{
lean_object* v_node_229_; size_t v___x_230_; size_t v___x_231_; 
v_node_229_ = lean_ctor_get(v___x_226_, 0);
v___x_230_ = ((size_t)5ULL);
v___x_231_ = lean_usize_shift_right(v_x_218_, v___x_230_);
v_x_217_ = v_node_229_;
v_x_218_ = v___x_231_;
goto _start;
}
case 2:
{
lean_inc_ref(v_x_220_);
return v_x_220_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_233_; size_t v_i_234_; lean_object* v___x_235_; 
v_ks_233_ = lean_ctor_get(v_x_217_, 0);
v_i_234_ = ((size_t)0ULL);
v___x_235_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg(v_ks_233_, v_x_219_, v_x_220_, v_i_234_);
return v___x_235_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg___boxed(lean_object* v_x_236_, lean_object* v_x_237_, lean_object* v_x_238_, lean_object* v_x_239_){
_start:
{
size_t v_x_2046__boxed_240_; lean_object* v_res_241_; 
v_x_2046__boxed_240_ = lean_unbox_usize(v_x_237_);
lean_dec(v_x_237_);
v_res_241_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_x_236_, v_x_2046__boxed_240_, v_x_238_, v_x_239_);
lean_dec_ref(v_x_239_);
lean_dec_ref(v_x_238_);
lean_dec_ref(v_x_236_);
return v_res_241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object* v_e_242_, lean_object* v_a_243_){
_start:
{
lean_object* v___x_245_; lean_object* v_share_246_; lean_object* v___x_247_; uint64_t v___x_248_; size_t v___x_249_; lean_object* v___x_250_; size_t v___x_251_; size_t v___x_252_; uint8_t v___x_253_; 
v___x_245_ = lean_st_ref_get(v_a_243_);
v_share_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc_ref(v_share_246_);
lean_dec(v___x_245_);
v___x_247_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy;
v___x_248_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_242_);
v___x_249_ = lean_uint64_to_usize(v___x_248_);
v___x_250_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_share_246_, v___x_249_, v_e_242_, v___x_247_);
lean_dec_ref(v_share_246_);
v___x_251_ = lean_ptr_addr(v___x_250_);
v___x_252_ = lean_ptr_addr(v___x_247_);
v___x_253_ = lean_usize_dec_eq(v___x_251_, v___x_252_);
if (v___x_253_ == 0)
{
uint8_t v_tag_254_; 
lean_dec_ref(v_e_242_);
v_tag_254_ = 0;
struct lean_results_1 _res = {v___x_250_, v_tag_254_};
return _res;
}
else
{
lean_object* v___x_255_; lean_object* v_share_256_; lean_object* v_maxFVar_257_; lean_object* v_proofInstInfo_258_; lean_object* v_proofInstInfoFVar_259_; lean_object* v_letValue_260_; lean_object* v_inferType_261_; lean_object* v_getLevel_262_; lean_object* v_congrInfo_263_; lean_object* v_defEqI_264_; lean_object* v_extensions_265_; lean_object* v_issues_266_; lean_object* v_canon_267_; lean_object* v_instanceOverrides_268_; uint8_t v_debug_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_280_; 
lean_dec_ref(v___x_250_);
v___x_255_ = lean_st_ref_take(v_a_243_);
v_share_256_ = lean_ctor_get(v___x_255_, 0);
v_maxFVar_257_ = lean_ctor_get(v___x_255_, 1);
v_proofInstInfo_258_ = lean_ctor_get(v___x_255_, 2);
v_proofInstInfoFVar_259_ = lean_ctor_get(v___x_255_, 3);
v_letValue_260_ = lean_ctor_get(v___x_255_, 4);
v_inferType_261_ = lean_ctor_get(v___x_255_, 5);
v_getLevel_262_ = lean_ctor_get(v___x_255_, 6);
v_congrInfo_263_ = lean_ctor_get(v___x_255_, 7);
v_defEqI_264_ = lean_ctor_get(v___x_255_, 8);
v_extensions_265_ = lean_ctor_get(v___x_255_, 9);
v_issues_266_ = lean_ctor_get(v___x_255_, 10);
v_canon_267_ = lean_ctor_get(v___x_255_, 11);
v_instanceOverrides_268_ = lean_ctor_get(v___x_255_, 12);
v_debug_269_ = lean_ctor_get_uint8(v___x_255_, sizeof(void*)*13);
v_isSharedCheck_280_ = !lean_is_exclusive(v___x_255_);
if (v_isSharedCheck_280_ == 0)
{
v___x_271_ = v___x_255_;
v_isShared_272_ = v_isSharedCheck_280_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_instanceOverrides_268_);
lean_inc(v_canon_267_);
lean_inc(v_issues_266_);
lean_inc(v_extensions_265_);
lean_inc(v_defEqI_264_);
lean_inc(v_congrInfo_263_);
lean_inc(v_getLevel_262_);
lean_inc(v_inferType_261_);
lean_inc(v_letValue_260_);
lean_inc(v_proofInstInfoFVar_259_);
lean_inc(v_proofInstInfo_258_);
lean_inc(v_maxFVar_257_);
lean_inc(v_share_256_);
lean_dec(v___x_255_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_280_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_273_ = lean_box(0);
lean_inc_ref(v_e_242_);
v___x_274_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1___redArg(v_share_256_, v_e_242_, v___x_273_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 0, v___x_274_);
v___x_276_ = v___x_271_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_274_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_maxFVar_257_);
lean_ctor_set(v_reuseFailAlloc_279_, 2, v_proofInstInfo_258_);
lean_ctor_set(v_reuseFailAlloc_279_, 3, v_proofInstInfoFVar_259_);
lean_ctor_set(v_reuseFailAlloc_279_, 4, v_letValue_260_);
lean_ctor_set(v_reuseFailAlloc_279_, 5, v_inferType_261_);
lean_ctor_set(v_reuseFailAlloc_279_, 6, v_getLevel_262_);
lean_ctor_set(v_reuseFailAlloc_279_, 7, v_congrInfo_263_);
lean_ctor_set(v_reuseFailAlloc_279_, 8, v_defEqI_264_);
lean_ctor_set(v_reuseFailAlloc_279_, 9, v_extensions_265_);
lean_ctor_set(v_reuseFailAlloc_279_, 10, v_issues_266_);
lean_ctor_set(v_reuseFailAlloc_279_, 11, v_canon_267_);
lean_ctor_set(v_reuseFailAlloc_279_, 12, v_instanceOverrides_268_);
lean_ctor_set_uint8(v_reuseFailAlloc_279_, sizeof(void*)*13, v_debug_269_);
v___x_276_ = v_reuseFailAlloc_279_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_277_; uint8_t v_tag_278_; 
v___x_277_ = lean_st_ref_put(v_a_243_, v___x_276_);
v_tag_278_ = 0;
struct lean_results_1 _res = {v_e_242_, v_tag_278_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg___boxed(lean_object* v_e_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v_e_281_, v_a_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v_a_282_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1(lean_object* v_e_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v_e_285_, v_a_287_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___boxed(lean_object* v_e_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_share1(v_e_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v_a_301_);
lean_dec_ref(v_a_300_);
lean_dec(v_a_299_);
lean_dec_ref(v_a_298_);
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0(lean_object* v_00_u03b2_304_, lean_object* v_x_305_, size_t v_x_306_, lean_object* v_x_307_, lean_object* v_x_308_){
_start:
{
lean_object* v___x_309_; 
v___x_309_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_x_305_, v_x_306_, v_x_307_, v_x_308_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___boxed(lean_object* v_00_u03b2_310_, lean_object* v_x_311_, lean_object* v_x_312_, lean_object* v_x_313_, lean_object* v_x_314_){
_start:
{
size_t v_x_2142__boxed_315_; lean_object* v_res_316_; 
v_x_2142__boxed_315_ = lean_unbox_usize(v_x_312_);
lean_dec(v_x_312_);
v_res_316_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0(v_00_u03b2_310_, v_x_311_, v_x_2142__boxed_315_, v_x_313_, v_x_314_);
lean_dec_ref(v_x_314_);
lean_dec_ref(v_x_313_);
lean_dec_ref(v_x_311_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1(lean_object* v_00_u03b2_317_, lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v_x_320_){
_start:
{
lean_object* v___x_321_; 
v___x_321_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1___redArg(v_x_318_, v_x_319_, v_x_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0(lean_object* v_00_u03b2_322_, lean_object* v_keys_323_, lean_object* v_vals_324_, lean_object* v_heq_325_, lean_object* v_k_326_, lean_object* v_miss_327_, size_t v_i_328_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg(v_keys_323_, v_k_326_, v_miss_327_, v_i_328_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___boxed(lean_object* v_00_u03b2_330_, lean_object* v_keys_331_, lean_object* v_vals_332_, lean_object* v_heq_333_, lean_object* v_k_334_, lean_object* v_miss_335_, lean_object* v_i_336_){
_start:
{
size_t v_i_boxed_337_; lean_object* v_res_338_; 
v_i_boxed_337_ = lean_unbox_usize(v_i_336_);
lean_dec(v_i_336_);
v_res_338_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0(v_00_u03b2_330_, v_keys_331_, v_vals_332_, v_heq_333_, v_k_334_, v_miss_335_, v_i_boxed_337_);
lean_dec_ref(v_miss_335_);
lean_dec_ref(v_k_334_);
lean_dec_ref(v_vals_332_);
lean_dec_ref(v_keys_331_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2(lean_object* v_00_u03b2_339_, lean_object* v_x_340_, size_t v_x_341_, size_t v_x_342_, lean_object* v_x_343_, lean_object* v_x_344_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(v_x_340_, v_x_341_, v_x_342_, v_x_343_, v_x_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_346_, lean_object* v_x_347_, lean_object* v_x_348_, lean_object* v_x_349_, lean_object* v_x_350_, lean_object* v_x_351_){
_start:
{
size_t v_x_2166__boxed_352_; size_t v_x_2167__boxed_353_; lean_object* v_res_354_; 
v_x_2166__boxed_352_ = lean_unbox_usize(v_x_348_);
lean_dec(v_x_348_);
v_x_2167__boxed_353_ = lean_unbox_usize(v_x_349_);
lean_dec(v_x_349_);
v_res_354_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2(v_00_u03b2_346_, v_x_347_, v_x_2166__boxed_352_, v_x_2167__boxed_353_, v_x_350_, v_x_351_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_355_, lean_object* v_n_356_, lean_object* v_k_357_, lean_object* v_v_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3___redArg(v_n_356_, v_k_357_, v_v_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_360_, size_t v_depth_361_, lean_object* v_keys_362_, lean_object* v_vals_363_, lean_object* v_heq_364_, lean_object* v_i_365_, lean_object* v_entries_366_){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg(v_depth_361_, v_keys_362_, v_vals_363_, v_i_365_, v_entries_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_368_, lean_object* v_depth_369_, lean_object* v_keys_370_, lean_object* v_vals_371_, lean_object* v_heq_372_, lean_object* v_i_373_, lean_object* v_entries_374_){
_start:
{
size_t v_depth_boxed_375_; lean_object* v_res_376_; 
v_depth_boxed_375_ = lean_unbox_usize(v_depth_369_);
lean_dec(v_depth_369_);
v_res_376_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4(v_00_u03b2_368_, v_depth_boxed_375_, v_keys_370_, v_vals_371_, v_heq_372_, v_i_373_, v_entries_374_);
lean_dec_ref(v_vals_371_);
lean_dec_ref(v_keys_370_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_377_, lean_object* v_x_378_, lean_object* v_x_379_, lean_object* v_x_380_, lean_object* v_x_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4___redArg(v_x_378_, v_x_379_, v_x_380_, v_x_381_);
return v___x_382_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0(void){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(lean_object* v_msg_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v___x_392_; lean_object* v___x_569__overap_393_; lean_object* v___x_394_; 
v___x_392_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0);
v___x_569__overap_393_ = lean_panic_fn_borrowed(v___x_392_, v_msg_384_);
lean_inc(v___y_390_);
lean_inc_ref(v___y_389_);
lean_inc(v___y_388_);
lean_inc_ref(v___y_387_);
lean_inc(v___y_386_);
lean_inc_ref(v___y_385_);
v___x_394_ = lean_apply_7(v___x_569__overap_393_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_394_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_394_);
lean_dec_ref(v___x_394_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___boxed(lean_object* v_msg_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(v_msg_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
return v_res_403_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_407_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2));
v___x_408_ = lean_unsigned_to_nat(2u);
v___x_409_ = lean_unsigned_to_nat(42u);
v___x_410_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1));
v___x_411_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_412_ = l_mkPanicMessageWithDecl(v___x_411_, v___x_410_, v___x_409_, v___x_408_, v___x_407_);
return v___x_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object* v_e_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_){
_start:
{
lean_object* v___x_421_; lean_object* v_share_422_; lean_object* v___x_423_; uint64_t v___x_424_; size_t v___x_425_; lean_object* v___x_426_; size_t v___x_427_; size_t v___x_428_; uint8_t v___x_429_; 
v___x_421_ = lean_st_ref_get(v_a_415_);
v_share_422_ = lean_ctor_get(v___x_421_, 0);
lean_inc_ref(v_share_422_);
lean_dec(v___x_421_);
v___x_423_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy;
v___x_424_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_413_);
v___x_425_ = lean_uint64_to_usize(v___x_424_);
v___x_426_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_share_422_, v___x_425_, v_e_413_, v___x_423_);
lean_dec_ref(v_share_422_);
v___x_427_ = lean_ptr_addr(v___x_426_);
lean_dec_ref(v___x_426_);
v___x_428_ = lean_ptr_addr(v_e_413_);
v___x_429_ = lean_usize_dec_eq(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; 
v___x_430_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3, &l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3_once, _init_l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3);
return l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(v___x_430_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_);
}
else
{
lean_object* v___x_433_; uint8_t v_tag_434_; 
v___x_433_ = lean_box(0);
v_tag_434_ = 0;
struct lean_results_1 _res = {v___x_433_, v_tag_434_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___boxed(lean_object* v_e_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_res_443_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_e_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_, v_a_440_, v_a_441_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
lean_dec(v_a_441_);
lean_dec_ref(v_a_440_);
lean_dec(v_a_439_);
lean_dec_ref(v_a_438_);
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec_ref(v_e_435_);
return v_res_443_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2(void){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_454_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__1));
v___x_455_ = lean_unsigned_to_nat(16u);
v___x_456_ = lean_unsigned_to_nat(62u);
v___x_457_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__0));
v___x_458_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_459_ = l_mkPanicMessageWithDecl(v___x_458_, v___x_457_, v___x_456_, v___x_455_, v___x_454_);
return v___x_459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_liftBuilderM___redArg(lean_object* v_k_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v_debug_470_; lean_object* v___x_471_; lean_object* v_env_472_; lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; lean_object* v___x_476_; lean_object* v___y_477_; uint8_t v___y_478_; 
v___x_468_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0);
v___x_469_ = lean_st_ref_get(v_a_462_);
v_debug_470_ = lean_ctor_get_uint8(v___x_469_, sizeof(void*)*13);
lean_dec(v___x_469_);
v___x_471_ = lean_st_ref_get(v_a_466_);
v_env_472_ = lean_ctor_get(v___x_471_, 0);
lean_inc_ref(v_env_472_);
lean_dec(v___x_471_);
v___x_473_ = lean_box(v_debug_470_);
v___x_474_ = lean_apply_1(v_k_460_, v___x_473_);
v___x_475_ = 0;
v___x_476_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_476_, 0, v_env_472_);
lean_ctor_set_uint8(v___x_476_, sizeof(void*)*1, v___x_475_);
lean_ctor_set_uint8(v___x_476_, sizeof(void*)*1 + 1, v___x_475_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_474_, v___x_476_, v_a_462_);
v___y_477_ = _res.v0;
v___y_478_ = _res.v1;
}
if (v___y_478_ == 0)
{
if (lean_obj_tag(v___y_477_) == 0)
{
lean_object* v___x_479_; lean_object* v___x_1015__overap_480_; lean_object* v___x_481_; 
lean_dec_ref_known(v___y_477_, 1);
v___x_479_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2, &l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2_once, _init_l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2);
v___x_1015__overap_480_ = l_panic___redArg(v___x_468_, v___x_479_);
lean_inc(v_a_466_);
lean_inc_ref(v_a_465_);
lean_inc(v_a_464_);
lean_inc_ref(v_a_463_);
lean_inc(v_a_462_);
lean_inc_ref(v_a_461_);
v___x_481_ = lean_apply_7(v___x_1015__overap_480_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_481_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_481_);
lean_dec_ref(v___x_481_);
return _res;
}
else
{
lean_object* v_a_482_; uint8_t v_tag_483_; 
v_a_482_ = lean_ctor_get(v___y_477_, 0);
lean_inc(v_a_482_);
lean_dec_ref_known(v___y_477_, 1);
v_tag_483_ = 0;
struct lean_results_1 _res = {v_a_482_, v_tag_483_};
return _res;
}
}
else
{
uint8_t v_tag_484_; 
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_477_, v_tag_484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___boxed(lean_object* v_k_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_liftBuilderM___redArg(v_k_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_);
v_res_493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_493_, 0, _res.v0);
}
lean_dec(v_a_491_);
lean_dec_ref(v_a_490_);
lean_dec(v_a_489_);
lean_dec_ref(v_a_488_);
lean_dec(v_a_487_);
lean_dec_ref(v_a_486_);
return v_res_493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_liftBuilderM(lean_object* v_00_u03b1_494_, lean_object* v_k_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v_debug_505_; lean_object* v___x_506_; lean_object* v_env_507_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; lean_object* v___x_511_; lean_object* v___y_512_; uint8_t v___y_513_; 
v___x_503_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0);
v___x_504_ = lean_st_ref_get(v_a_497_);
v_debug_505_ = lean_ctor_get_uint8(v___x_504_, sizeof(void*)*13);
lean_dec(v___x_504_);
v___x_506_ = lean_st_ref_get(v_a_501_);
v_env_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc_ref(v_env_507_);
lean_dec(v___x_506_);
v___x_508_ = lean_box(v_debug_505_);
v___x_509_ = lean_apply_1(v_k_495_, v___x_508_);
v___x_510_ = 0;
v___x_511_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_511_, 0, v_env_507_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*1, v___x_510_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*1 + 1, v___x_510_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_509_, v___x_511_, v_a_497_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
if (lean_obj_tag(v___y_512_) == 0)
{
lean_object* v___x_514_; lean_object* v___x_1038__overap_515_; lean_object* v___x_516_; 
lean_dec_ref_known(v___y_512_, 1);
v___x_514_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2, &l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2_once, _init_l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2);
v___x_1038__overap_515_ = l_panic___redArg(v___x_503_, v___x_514_);
lean_inc(v_a_501_);
lean_inc_ref(v_a_500_);
lean_inc(v_a_499_);
lean_inc_ref(v_a_498_);
lean_inc(v_a_497_);
lean_inc_ref(v_a_496_);
v___x_516_ = lean_apply_7(v___x_1038__overap_515_, v_a_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_516_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_516_);
lean_dec_ref(v___x_516_);
return _res;
}
else
{
lean_object* v_a_517_; uint8_t v_tag_518_; 
v_a_517_ = lean_ctor_get(v___y_512_, 0);
lean_inc(v_a_517_);
lean_dec_ref_known(v___y_512_, 1);
v_tag_518_ = 0;
struct lean_results_1 _res = {v_a_517_, v_tag_518_};
return _res;
}
}
else
{
uint8_t v_tag_519_; 
v_tag_519_ = 1;
struct lean_results_1 _res = {v___y_512_, v_tag_519_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___boxed(lean_object* v_00_u03b1_520_, lean_object* v_k_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v_res_529_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_liftBuilderM(v_00_u03b1_520_, v_k_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_);
v_res_529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_529_, 0, _res.v0);
}
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_a_525_);
lean_dec_ref(v_a_524_);
lean_dec(v_a_523_);
lean_dec_ref(v_a_522_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object* v_e_530_, lean_object* v_a_531_){
_start:
{
lean_object* v___x_532_; uint64_t v___x_533_; size_t v___x_534_; lean_object* v___x_535_; size_t v___x_536_; size_t v___x_537_; uint8_t v___x_538_; 
v___x_532_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy;
v___x_533_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_530_);
v___x_534_ = lean_uint64_to_usize(v___x_533_);
v___x_535_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_a_531_, v___x_534_, v_e_530_, v___x_532_);
v___x_536_ = lean_ptr_addr(v___x_535_);
v___x_537_ = lean_ptr_addr(v___x_532_);
v___x_538_ = lean_usize_dec_eq(v___x_536_, v___x_537_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; 
lean_dec_ref(v_e_530_);
v___x_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_539_, 0, v___x_535_);
lean_ctor_set(v___x_539_, 1, v_a_531_);
return v___x_539_;
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
lean_dec_ref(v___x_535_);
v___x_540_ = lean_box(0);
lean_inc_ref(v_e_530_);
v___x_541_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1___redArg(v_a_531_, v_e_530_, v___x_540_);
v___x_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_542_, 0, v_e_530_);
lean_ctor_set(v___x_542_, 1, v___x_541_);
return v___x_542_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1(lean_object* v_e_543_, uint8_t v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v_e_543_, v_a_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___boxed(lean_object* v_e_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_){
_start:
{
uint8_t v_a_boxed_552_; lean_object* v_res_553_; 
v_a_boxed_552_ = lean_unbox(v_a_549_);
v_res_553_ = l_Lean_Meta_Sym_Internal_Builder_share1(v_e_548_, v_a_boxed_552_, v_a_550_, v_a_551_);
lean_dec_ref(v_a_550_);
return v_res_553_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0(void){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_Std_HashMap_instInhabited___redArg();
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1(lean_object* v_msg_555_, uint8_t v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v___x_559_; lean_object* v___f_560_; lean_object* v___f_561_; lean_object* v___f_562_; lean_object* v___x_310__overap_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_559_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0);
v___f_560_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_560_, 0, v___x_559_);
v___f_561_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_561_, 0, v___f_560_);
v___f_562_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_562_, 0, v___f_561_);
v___x_310__overap_563_ = lean_panic_fn_borrowed(v___f_562_, v_msg_555_);
lean_dec_ref(v___f_562_);
v___x_564_ = lean_box(v___y_556_);
lean_inc_ref(v___y_557_);
v___x_565_ = lean_apply_3(v___x_310__overap_563_, v___x_564_, v___y_557_, v___y_558_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___boxed(lean_object* v_msg_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
uint8_t v___y_441__boxed_570_; lean_object* v_res_571_; 
v___y_441__boxed_570_ = lean_unbox(v___y_567_);
v_res_571_ = l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1(v_msg_566_, v___y_441__boxed_570_, v___y_568_, v___y_569_);
lean_dec_ref(v___y_568_);
return v_res_571_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_572_, lean_object* v_k_573_, uint8_t v_miss_574_, size_t v_i_575_){
_start:
{
size_t v___x_576_; uint8_t v___x_577_; 
v___x_576_ = lean_array_size(v_keys_572_);
v___x_577_ = lean_usize_dec_lt(v_i_575_, v___x_576_);
if (v___x_577_ == 0)
{
return v_miss_574_;
}
else
{
lean_object* v_key_578_; uint8_t v___x_579_; 
v_key_578_ = lean_array_uget_borrowed(v_keys_572_, v_i_575_);
v___x_579_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_573_, v_key_578_);
if (v___x_579_ == 0)
{
size_t v___x_580_; size_t v___x_581_; 
v___x_580_ = ((size_t)1ULL);
v___x_581_ = lean_usize_add(v_i_575_, v___x_580_);
v_i_575_ = v___x_581_;
goto _start;
}
else
{
return v___x_579_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_583_, lean_object* v_k_584_, lean_object* v_miss_585_, lean_object* v_i_586_){
_start:
{
uint8_t v_miss_boxed_587_; size_t v_i_boxed_588_; uint8_t v_res_589_; lean_object* v_r_590_; 
v_miss_boxed_587_ = lean_unbox(v_miss_585_);
v_i_boxed_588_ = lean_unbox_usize(v_i_586_);
lean_dec(v_i_586_);
v_res_589_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(v_keys_583_, v_k_584_, v_miss_boxed_587_, v_i_boxed_588_);
lean_dec_ref(v_k_584_);
lean_dec_ref(v_keys_583_);
v_r_590_ = lean_box(v_res_589_);
return v_r_590_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(lean_object* v_x_591_, size_t v_x_592_, lean_object* v_x_593_){
_start:
{
if (lean_ptr_tag(v_x_591_) == 0)
{
lean_object* v_es_594_; lean_object* v___x_595_; size_t v___x_596_; size_t v___x_597_; lean_object* v_j_598_; lean_object* v___x_599_; 
v_es_594_ = lean_ctor_get(v_x_591_, 0);
v___x_595_ = lean_box(2);
v___x_596_ = ((size_t)31ULL);
v___x_597_ = lean_usize_land(v_x_592_, v___x_596_);
v_j_598_ = lean_usize_to_nat(v___x_597_);
v___x_599_ = lean_array_get_borrowed(v___x_595_, v_es_594_, v_j_598_);
lean_dec(v_j_598_);
switch(lean_obj_tag(v___x_599_))
{
case 0:
{
lean_object* v_key_600_; uint8_t v___x_601_; 
v_key_600_ = lean_ctor_get(v___x_599_, 0);
v___x_601_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_593_, v_key_600_);
return v___x_601_;
}
case 1:
{
lean_object* v_node_602_; size_t v___x_603_; size_t v___x_604_; 
v_node_602_ = lean_ctor_get(v___x_599_, 0);
v___x_603_ = ((size_t)5ULL);
v___x_604_ = lean_usize_shift_right(v_x_592_, v___x_603_);
v_x_591_ = v_node_602_;
v_x_592_ = v___x_604_;
goto _start;
}
case 2:
{
uint8_t v___x_606_; 
v___x_606_ = 0;
return v___x_606_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_607_; uint8_t v___x_608_; size_t v_i_609_; uint8_t v___x_610_; 
v_ks_607_ = lean_ctor_get(v_x_591_, 0);
v___x_608_ = 0;
v_i_609_ = ((size_t)0ULL);
v___x_610_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(v_ks_607_, v_x_593_, v___x_608_, v_i_609_);
return v___x_610_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg___boxed(lean_object* v_x_611_, lean_object* v_x_612_, lean_object* v_x_613_){
_start:
{
size_t v_x_476__boxed_614_; uint8_t v_res_615_; lean_object* v_r_616_; 
v_x_476__boxed_614_ = lean_unbox_usize(v_x_612_);
lean_dec(v_x_612_);
v_res_615_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(v_x_611_, v_x_476__boxed_614_, v_x_613_);
lean_dec_ref(v_x_613_);
lean_dec_ref(v_x_611_);
v_r_616_ = lean_box(v_res_615_);
return v_r_616_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(lean_object* v_x_617_, lean_object* v_x_618_){
_start:
{
uint64_t v___x_619_; size_t v___x_620_; uint8_t v___x_621_; 
v___x_619_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_618_);
v___x_620_ = lean_uint64_to_usize(v___x_619_);
v___x_621_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(v_x_617_, v___x_620_, v_x_618_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg___boxed(lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
uint8_t v_res_624_; lean_object* v_r_625_; 
v_res_624_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(v_x_622_, v_x_623_);
lean_dec_ref(v_x_623_);
lean_dec_ref(v_x_622_);
v_r_625_ = lean_box(v_res_624_);
return v_r_625_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_628_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__1));
v___x_629_ = lean_unsigned_to_nat(2u);
v___x_630_ = lean_unsigned_to_nat(74u);
v___x_631_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__0));
v___x_632_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_633_ = l_mkPanicMessageWithDecl(v___x_632_, v___x_631_, v___x_630_, v___x_629_, v___x_628_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object* v_e_634_, uint8_t v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_){
_start:
{
uint8_t v___x_638_; 
v___x_638_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(v_a_637_, v_e_634_);
if (v___x_638_ == 0)
{
lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_639_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2, &l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2_once, _init_l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2);
v___x_640_ = l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1(v___x_639_, v_a_635_, v_a_636_, v_a_637_);
return v___x_640_;
}
else
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = lean_box(0);
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v___x_641_);
lean_ctor_set(v___x_642_, 1, v_a_637_);
return v___x_642_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared___boxed(lean_object* v_e_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_){
_start:
{
uint8_t v_a_boxed_647_; lean_object* v_res_648_; 
v_a_boxed_647_ = lean_unbox(v_a_644_);
v_res_648_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_643_, v_a_boxed_647_, v_a_645_, v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec_ref(v_e_643_);
return v_res_648_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0(lean_object* v_00_u03b2_649_, lean_object* v_x_650_, lean_object* v_x_651_){
_start:
{
uint8_t v___x_652_; 
v___x_652_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(v_x_650_, v_x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___boxed(lean_object* v_00_u03b2_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
uint8_t v_res_656_; lean_object* v_r_657_; 
v_res_656_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0(v_00_u03b2_653_, v_x_654_, v_x_655_);
lean_dec_ref(v_x_655_);
lean_dec_ref(v_x_654_);
v_r_657_ = lean_box(v_res_656_);
return v_r_657_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0(lean_object* v_00_u03b2_658_, lean_object* v_x_659_, size_t v_x_660_, lean_object* v_x_661_){
_start:
{
uint8_t v___x_662_; 
v___x_662_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(v_x_659_, v_x_660_, v_x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___boxed(lean_object* v_00_u03b2_663_, lean_object* v_x_664_, lean_object* v_x_665_, lean_object* v_x_666_){
_start:
{
size_t v_x_575__boxed_667_; uint8_t v_res_668_; lean_object* v_r_669_; 
v_x_575__boxed_667_ = lean_unbox_usize(v_x_665_);
lean_dec(v_x_665_);
v_res_668_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0(v_00_u03b2_663_, v_x_664_, v_x_575__boxed_667_, v_x_666_);
lean_dec_ref(v_x_666_);
lean_dec_ref(v_x_664_);
v_r_669_ = lean_box(v_res_668_);
return v_r_669_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_670_, lean_object* v_keys_671_, lean_object* v_vals_672_, lean_object* v_heq_673_, lean_object* v_k_674_, uint8_t v_miss_675_, size_t v_i_676_){
_start:
{
uint8_t v___x_677_; 
v___x_677_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(v_keys_671_, v_k_674_, v_miss_675_, v_i_676_);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_678_, lean_object* v_keys_679_, lean_object* v_vals_680_, lean_object* v_heq_681_, lean_object* v_k_682_, lean_object* v_miss_683_, lean_object* v_i_684_){
_start:
{
uint8_t v_miss_boxed_685_; size_t v_i_boxed_686_; uint8_t v_res_687_; lean_object* v_r_688_; 
v_miss_boxed_685_ = lean_unbox(v_miss_683_);
v_i_boxed_686_ = lean_unbox_usize(v_i_684_);
lean_dec(v_i_684_);
v_res_687_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2(v_00_u03b2_678_, v_keys_679_, v_vals_680_, v_heq_681_, v_k_682_, v_miss_boxed_685_, v_i_boxed_686_);
lean_dec_ref(v_k_682_);
lean_dec_ref(v_vals_680_);
lean_dec_ref(v_keys_679_);
v_r_688_ = lean_box(v_res_687_);
return v_r_688_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10(void){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; 
v___x_708_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__9));
v___x_709_ = l_ReaderT_instMonad___redArg(v___x_708_);
return v___x_709_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13(void){
_start:
{
lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_712_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10, &l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10_once, _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10);
v___x_713_ = lean_alloc_closure((void*)(l_ReaderT_read___boxed), 4, 3);
lean_closure_set(v___x_713_, 0, lean_box(0));
lean_closure_set(v___x_713_, 1, lean_box(0));
lean_closure_set(v___x_713_, 2, v___x_712_);
return v___x_713_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14(void){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_714_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13, &l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13_once, _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13);
v___x_715_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__12));
v___x_716_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__11));
v___x_717_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
lean_ctor_set(v___x_717_, 1, v___x_715_);
lean_ctor_set(v___x_717_, 2, v___x_714_);
return v___x_717_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM(void){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14, &l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14_once, _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLitS___redArg(lean_object* v_inst_719_, lean_object* v_l_720_){
_start:
{
lean_object* v_share1_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_share1_721_ = lean_ctor_get(v_inst_719_, 0);
lean_inc(v_share1_721_);
lean_dec_ref(v_inst_719_);
v___x_722_ = l_Lean_Expr_lit___override(v_l_720_);
v___x_723_ = lean_apply_1(v_share1_721_, v___x_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLitS(lean_object* v_m_724_, lean_object* v_inst_725_, lean_object* v_l_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_Lean_Meta_Sym_Internal_mkLitS___redArg(v_inst_725_, v_l_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___redArg(lean_object* v_inst_728_, lean_object* v_declName_729_, lean_object* v_us_730_){
_start:
{
lean_object* v_share1_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v_share1_731_ = lean_ctor_get(v_inst_728_, 0);
lean_inc(v_share1_731_);
lean_dec_ref(v_inst_728_);
v___x_732_ = l_Lean_Expr_const___override(v_declName_729_, v_us_730_);
v___x_733_ = lean_apply_1(v_share1_731_, v___x_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS(lean_object* v_m_734_, lean_object* v_inst_735_, lean_object* v_declName_736_, lean_object* v_us_737_){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = l_Lean_Meta_Sym_Internal_mkConstS___redArg(v_inst_735_, v_declName_736_, v_us_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___redArg(lean_object* v_inst_739_, lean_object* v_idx_740_){
_start:
{
lean_object* v_share1_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v_share1_741_ = lean_ctor_get(v_inst_739_, 0);
lean_inc(v_share1_741_);
lean_dec_ref(v_inst_739_);
v___x_742_ = l_Lean_Expr_bvar___override(v_idx_740_);
v___x_743_ = lean_apply_1(v_share1_741_, v___x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS(lean_object* v_m_744_, lean_object* v_inst_745_, lean_object* v_idx_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = l_Lean_Meta_Sym_Internal_mkBVarS___redArg(v_inst_745_, v_idx_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___redArg(lean_object* v_inst_748_, lean_object* v_u_749_){
_start:
{
lean_object* v_share1_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
v_share1_750_ = lean_ctor_get(v_inst_748_, 0);
lean_inc(v_share1_750_);
lean_dec_ref(v_inst_748_);
v___x_751_ = l_Lean_Expr_sort___override(v_u_749_);
v___x_752_ = lean_apply_1(v_share1_750_, v___x_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS(lean_object* v_m_753_, lean_object* v_inst_754_, lean_object* v_u_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l_Lean_Meta_Sym_Internal_mkSortS___redArg(v_inst_754_, v_u_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___redArg(lean_object* v_inst_757_, lean_object* v_fvarId_758_){
_start:
{
lean_object* v_share1_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v_share1_759_ = lean_ctor_get(v_inst_757_, 0);
lean_inc(v_share1_759_);
lean_dec_ref(v_inst_757_);
v___x_760_ = l_Lean_Expr_fvar___override(v_fvarId_758_);
v___x_761_ = lean_apply_1(v_share1_759_, v___x_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS(lean_object* v_m_762_, lean_object* v_inst_763_, lean_object* v_fvarId_764_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_Lean_Meta_Sym_Internal_mkFVarS___redArg(v_inst_763_, v_fvarId_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMVarS___redArg(lean_object* v_inst_766_, lean_object* v_mvarId_767_){
_start:
{
lean_object* v_share1_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v_share1_768_ = lean_ctor_get(v_inst_766_, 0);
lean_inc(v_share1_768_);
lean_dec_ref(v_inst_766_);
v___x_769_ = l_Lean_Expr_mvar___override(v_mvarId_767_);
v___x_770_ = lean_apply_1(v_share1_768_, v___x_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMVarS(lean_object* v_m_771_, lean_object* v_inst_772_, lean_object* v_mvarId_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l_Lean_Meta_Sym_Internal_mkMVarS___redArg(v_inst_772_, v_mvarId_773_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__0(lean_object* v_d_775_, lean_object* v_e_776_, lean_object* v_share1_777_, lean_object* v_____r_778_){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = l_Lean_Expr_mdata___override(v_d_775_, v_e_776_);
v___x_780_ = lean_apply_1(v_share1_777_, v___x_779_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1(lean_object* v___f_781_, lean_object* v_____r_782_){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = lean_apply_1(v___f_781_, v_____r_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2(lean_object* v___f_784_, lean_object* v_assertShared_785_, lean_object* v_e_786_, lean_object* v_toBind_787_, lean_object* v___f_788_, uint8_t v_____do__lift_789_){
_start:
{
if (v_____do__lift_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; 
lean_dec(v___f_788_);
lean_dec(v_toBind_787_);
lean_dec_ref(v_e_786_);
lean_dec(v_assertShared_785_);
v___x_790_ = lean_box(0);
v___x_791_ = lean_apply_1(v___f_784_, v___x_790_);
return v___x_791_;
}
else
{
lean_object* v___x_792_; lean_object* v___x_793_; 
lean_dec(v___f_784_);
v___x_792_ = lean_apply_1(v_assertShared_785_, v_e_786_);
v___x_793_ = lean_apply_4(v_toBind_787_, lean_box(0), lean_box(0), v___x_792_, v___f_788_);
return v___x_793_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2___boxed(lean_object* v___f_794_, lean_object* v_assertShared_795_, lean_object* v_e_796_, lean_object* v_toBind_797_, lean_object* v___f_798_, lean_object* v_____do__lift_799_){
_start:
{
uint8_t v_____do__lift_63__boxed_800_; lean_object* v_res_801_; 
v_____do__lift_63__boxed_800_ = lean_unbox(v_____do__lift_799_);
v_res_801_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2(v___f_794_, v_assertShared_795_, v_e_796_, v_toBind_797_, v___f_798_, v_____do__lift_63__boxed_800_);
return v_res_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg(lean_object* v_inst_802_, lean_object* v_inst_803_, lean_object* v_d_804_, lean_object* v_e_805_){
_start:
{
lean_object* v_toBind_806_; lean_object* v_share1_807_; lean_object* v_assertShared_808_; lean_object* v_isDebugEnabled_809_; lean_object* v___f_810_; lean_object* v___f_811_; lean_object* v___f_812_; lean_object* v___x_813_; 
v_toBind_806_ = lean_ctor_get(v_inst_803_, 1);
lean_inc_n(v_toBind_806_, 2);
lean_dec_ref(v_inst_803_);
v_share1_807_ = lean_ctor_get(v_inst_802_, 0);
lean_inc(v_share1_807_);
v_assertShared_808_ = lean_ctor_get(v_inst_802_, 1);
lean_inc(v_assertShared_808_);
v_isDebugEnabled_809_ = lean_ctor_get(v_inst_802_, 2);
lean_inc(v_isDebugEnabled_809_);
lean_dec_ref(v_inst_802_);
lean_inc_ref(v_e_805_);
v___f_810_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__0), 4, 3);
lean_closure_set(v___f_810_, 0, v_d_804_);
lean_closure_set(v___f_810_, 1, v_e_805_);
lean_closure_set(v___f_810_, 2, v_share1_807_);
lean_inc_ref(v___f_810_);
v___f_811_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_811_, 0, v___f_810_);
v___f_812_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_812_, 0, v___f_810_);
lean_closure_set(v___f_812_, 1, v_assertShared_808_);
lean_closure_set(v___f_812_, 2, v_e_805_);
lean_closure_set(v___f_812_, 3, v_toBind_806_);
lean_closure_set(v___f_812_, 4, v___f_811_);
v___x_813_ = lean_apply_4(v_toBind_806_, lean_box(0), lean_box(0), v_isDebugEnabled_809_, v___f_812_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS(lean_object* v_m_814_, lean_object* v_inst_815_, lean_object* v_inst_816_, lean_object* v_d_817_, lean_object* v_e_818_){
_start:
{
lean_object* v___x_819_; 
v___x_819_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg(v_inst_815_, v_inst_816_, v_d_817_, v_e_818_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__0(lean_object* v_structName_820_, lean_object* v_idx_821_, lean_object* v_struct_822_, lean_object* v_share1_823_, lean_object* v_____r_824_){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_825_ = l_Lean_Expr_proj___override(v_structName_820_, v_idx_821_, v_struct_822_);
v___x_826_ = lean_apply_1(v_share1_823_, v___x_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2(lean_object* v___f_827_, lean_object* v_assertShared_828_, lean_object* v_struct_829_, lean_object* v_toBind_830_, lean_object* v___f_831_, uint8_t v_____do__lift_832_){
_start:
{
if (v_____do__lift_832_ == 0)
{
lean_object* v___x_833_; lean_object* v___x_834_; 
lean_dec(v___f_831_);
lean_dec(v_toBind_830_);
lean_dec_ref(v_struct_829_);
lean_dec(v_assertShared_828_);
v___x_833_ = lean_box(0);
v___x_834_ = lean_apply_1(v___f_827_, v___x_833_);
return v___x_834_;
}
else
{
lean_object* v___x_835_; lean_object* v___x_836_; 
lean_dec(v___f_827_);
v___x_835_ = lean_apply_1(v_assertShared_828_, v_struct_829_);
v___x_836_ = lean_apply_4(v_toBind_830_, lean_box(0), lean_box(0), v___x_835_, v___f_831_);
return v___x_836_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2___boxed(lean_object* v___f_837_, lean_object* v_assertShared_838_, lean_object* v_struct_839_, lean_object* v_toBind_840_, lean_object* v___f_841_, lean_object* v_____do__lift_842_){
_start:
{
uint8_t v_____do__lift_57__boxed_843_; lean_object* v_res_844_; 
v_____do__lift_57__boxed_843_ = lean_unbox(v_____do__lift_842_);
v_res_844_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2(v___f_837_, v_assertShared_838_, v_struct_839_, v_toBind_840_, v___f_841_, v_____do__lift_57__boxed_843_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg(lean_object* v_inst_845_, lean_object* v_inst_846_, lean_object* v_structName_847_, lean_object* v_idx_848_, lean_object* v_struct_849_){
_start:
{
lean_object* v_toBind_850_; lean_object* v_share1_851_; lean_object* v_assertShared_852_; lean_object* v_isDebugEnabled_853_; lean_object* v___f_854_; lean_object* v___f_855_; lean_object* v___f_856_; lean_object* v___x_857_; 
v_toBind_850_ = lean_ctor_get(v_inst_846_, 1);
lean_inc_n(v_toBind_850_, 2);
lean_dec_ref(v_inst_846_);
v_share1_851_ = lean_ctor_get(v_inst_845_, 0);
lean_inc(v_share1_851_);
v_assertShared_852_ = lean_ctor_get(v_inst_845_, 1);
lean_inc(v_assertShared_852_);
v_isDebugEnabled_853_ = lean_ctor_get(v_inst_845_, 2);
lean_inc(v_isDebugEnabled_853_);
lean_dec_ref(v_inst_845_);
lean_inc_ref(v_struct_849_);
v___f_854_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__0), 5, 4);
lean_closure_set(v___f_854_, 0, v_structName_847_);
lean_closure_set(v___f_854_, 1, v_idx_848_);
lean_closure_set(v___f_854_, 2, v_struct_849_);
lean_closure_set(v___f_854_, 3, v_share1_851_);
lean_inc_ref(v___f_854_);
v___f_855_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_855_, 0, v___f_854_);
v___f_856_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_856_, 0, v___f_854_);
lean_closure_set(v___f_856_, 1, v_assertShared_852_);
lean_closure_set(v___f_856_, 2, v_struct_849_);
lean_closure_set(v___f_856_, 3, v_toBind_850_);
lean_closure_set(v___f_856_, 4, v___f_855_);
v___x_857_ = lean_apply_4(v_toBind_850_, lean_box(0), lean_box(0), v_isDebugEnabled_853_, v___f_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS(lean_object* v_m_858_, lean_object* v_inst_859_, lean_object* v_inst_860_, lean_object* v_structName_861_, lean_object* v_idx_862_, lean_object* v_struct_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg(v_inst_859_, v_inst_860_, v_structName_861_, v_idx_862_, v_struct_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__0(lean_object* v_f_865_, lean_object* v_a_866_, lean_object* v_share1_867_, lean_object* v_____r_868_){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = l_Lean_Expr_app___override(v_f_865_, v_a_866_);
v___x_870_ = lean_apply_1(v_share1_867_, v___x_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__2(lean_object* v_assertShared_871_, lean_object* v_a_872_, lean_object* v_toBind_873_, lean_object* v___f_874_, lean_object* v_____r_875_){
_start:
{
lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_876_ = lean_apply_1(v_assertShared_871_, v_a_872_);
v___x_877_ = lean_apply_4(v_toBind_873_, lean_box(0), lean_box(0), v___x_876_, v___f_874_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1(lean_object* v___f_878_, lean_object* v_assertShared_879_, lean_object* v_a_880_, lean_object* v_toBind_881_, lean_object* v___f_882_, lean_object* v_f_883_, uint8_t v_____do__lift_884_){
_start:
{
if (v_____do__lift_884_ == 0)
{
lean_object* v___x_885_; lean_object* v___x_886_; 
lean_dec_ref(v_f_883_);
lean_dec(v___f_882_);
lean_dec(v_toBind_881_);
lean_dec_ref(v_a_880_);
lean_dec(v_assertShared_879_);
v___x_885_ = lean_box(0);
v___x_886_ = lean_apply_1(v___f_878_, v___x_885_);
return v___x_886_;
}
else
{
lean_object* v___f_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
lean_dec(v___f_878_);
lean_inc(v_toBind_881_);
lean_inc(v_assertShared_879_);
v___f_887_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__2), 5, 4);
lean_closure_set(v___f_887_, 0, v_assertShared_879_);
lean_closure_set(v___f_887_, 1, v_a_880_);
lean_closure_set(v___f_887_, 2, v_toBind_881_);
lean_closure_set(v___f_887_, 3, v___f_882_);
v___x_888_ = lean_apply_1(v_assertShared_879_, v_f_883_);
v___x_889_ = lean_apply_4(v_toBind_881_, lean_box(0), lean_box(0), v___x_888_, v___f_887_);
return v___x_889_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1___boxed(lean_object* v___f_890_, lean_object* v_assertShared_891_, lean_object* v_a_892_, lean_object* v_toBind_893_, lean_object* v___f_894_, lean_object* v_f_895_, lean_object* v_____do__lift_896_){
_start:
{
uint8_t v_____do__lift_74__boxed_897_; lean_object* v_res_898_; 
v_____do__lift_74__boxed_897_ = lean_unbox(v_____do__lift_896_);
v_res_898_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1(v___f_890_, v_assertShared_891_, v_a_892_, v_toBind_893_, v___f_894_, v_f_895_, v_____do__lift_74__boxed_897_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg(lean_object* v_inst_899_, lean_object* v_inst_900_, lean_object* v_f_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_toBind_903_; lean_object* v_share1_904_; lean_object* v_assertShared_905_; lean_object* v_isDebugEnabled_906_; lean_object* v___f_907_; lean_object* v___f_908_; lean_object* v___f_909_; lean_object* v___x_910_; 
v_toBind_903_ = lean_ctor_get(v_inst_900_, 1);
lean_inc_n(v_toBind_903_, 2);
lean_dec_ref(v_inst_900_);
v_share1_904_ = lean_ctor_get(v_inst_899_, 0);
lean_inc(v_share1_904_);
v_assertShared_905_ = lean_ctor_get(v_inst_899_, 1);
lean_inc(v_assertShared_905_);
v_isDebugEnabled_906_ = lean_ctor_get(v_inst_899_, 2);
lean_inc(v_isDebugEnabled_906_);
lean_dec_ref(v_inst_899_);
lean_inc_ref(v_a_902_);
lean_inc_ref(v_f_901_);
v___f_907_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__0), 4, 3);
lean_closure_set(v___f_907_, 0, v_f_901_);
lean_closure_set(v___f_907_, 1, v_a_902_);
lean_closure_set(v___f_907_, 2, v_share1_904_);
lean_inc_ref(v___f_907_);
v___f_908_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_908_, 0, v___f_907_);
v___f_909_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_909_, 0, v___f_907_);
lean_closure_set(v___f_909_, 1, v_assertShared_905_);
lean_closure_set(v___f_909_, 2, v_a_902_);
lean_closure_set(v___f_909_, 3, v_toBind_903_);
lean_closure_set(v___f_909_, 4, v___f_908_);
lean_closure_set(v___f_909_, 5, v_f_901_);
v___x_910_ = lean_apply_4(v_toBind_903_, lean_box(0), lean_box(0), v_isDebugEnabled_906_, v___f_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS(lean_object* v_m_911_, lean_object* v_inst_912_, lean_object* v_inst_913_, lean_object* v_f_914_, lean_object* v_a_915_){
_start:
{
lean_object* v___x_916_; 
v___x_916_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_912_, v_inst_913_, v_f_914_, v_a_915_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0(lean_object* v_x_917_, lean_object* v_t_918_, lean_object* v_b_919_, uint8_t v_bi_920_, lean_object* v_share1_921_, lean_object* v_____r_922_){
_start:
{
lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_923_ = l_Lean_Expr_lam___override(v_x_917_, v_t_918_, v_b_919_, v_bi_920_);
v___x_924_ = lean_apply_1(v_share1_921_, v___x_923_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0___boxed(lean_object* v_x_925_, lean_object* v_t_926_, lean_object* v_b_927_, lean_object* v_bi_928_, lean_object* v_share1_929_, lean_object* v_____r_930_){
_start:
{
uint8_t v_bi_boxed_931_; lean_object* v_res_932_; 
v_bi_boxed_931_ = lean_unbox(v_bi_928_);
v_res_932_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0(v_x_925_, v_t_926_, v_b_927_, v_bi_boxed_931_, v_share1_929_, v_____r_930_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2(lean_object* v_assertShared_933_, lean_object* v_b_934_, lean_object* v_toBind_935_, lean_object* v___f_936_, lean_object* v_____r_937_){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_938_ = lean_apply_1(v_assertShared_933_, v_b_934_);
v___x_939_ = lean_apply_4(v_toBind_935_, lean_box(0), lean_box(0), v___x_938_, v___f_936_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1(lean_object* v___f_940_, lean_object* v_assertShared_941_, lean_object* v_b_942_, lean_object* v_toBind_943_, lean_object* v___f_944_, lean_object* v_t_945_, uint8_t v_____do__lift_946_){
_start:
{
if (v_____do__lift_946_ == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; 
lean_dec_ref(v_t_945_);
lean_dec(v___f_944_);
lean_dec(v_toBind_943_);
lean_dec_ref(v_b_942_);
lean_dec(v_assertShared_941_);
v___x_947_ = lean_box(0);
v___x_948_ = lean_apply_1(v___f_940_, v___x_947_);
return v___x_948_;
}
else
{
lean_object* v___f_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
lean_dec(v___f_940_);
lean_inc(v_toBind_943_);
lean_inc(v_assertShared_941_);
v___f_949_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2), 5, 4);
lean_closure_set(v___f_949_, 0, v_assertShared_941_);
lean_closure_set(v___f_949_, 1, v_b_942_);
lean_closure_set(v___f_949_, 2, v_toBind_943_);
lean_closure_set(v___f_949_, 3, v___f_944_);
v___x_950_ = lean_apply_1(v_assertShared_941_, v_t_945_);
v___x_951_ = lean_apply_4(v_toBind_943_, lean_box(0), lean_box(0), v___x_950_, v___f_949_);
return v___x_951_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed(lean_object* v___f_952_, lean_object* v_assertShared_953_, lean_object* v_b_954_, lean_object* v_toBind_955_, lean_object* v___f_956_, lean_object* v_t_957_, lean_object* v_____do__lift_958_){
_start:
{
uint8_t v_____do__lift_75__boxed_959_; lean_object* v_res_960_; 
v_____do__lift_75__boxed_959_ = lean_unbox(v_____do__lift_958_);
v_res_960_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1(v___f_952_, v_assertShared_953_, v_b_954_, v_toBind_955_, v___f_956_, v_t_957_, v_____do__lift_75__boxed_959_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(lean_object* v_inst_961_, lean_object* v_inst_962_, lean_object* v_x_963_, uint8_t v_bi_964_, lean_object* v_t_965_, lean_object* v_b_966_){
_start:
{
lean_object* v_toBind_967_; lean_object* v_share1_968_; lean_object* v_assertShared_969_; lean_object* v_isDebugEnabled_970_; lean_object* v___x_971_; lean_object* v___f_972_; lean_object* v___f_973_; lean_object* v___f_974_; lean_object* v___x_975_; 
v_toBind_967_ = lean_ctor_get(v_inst_962_, 1);
lean_inc_n(v_toBind_967_, 2);
lean_dec_ref(v_inst_962_);
v_share1_968_ = lean_ctor_get(v_inst_961_, 0);
lean_inc(v_share1_968_);
v_assertShared_969_ = lean_ctor_get(v_inst_961_, 1);
lean_inc(v_assertShared_969_);
v_isDebugEnabled_970_ = lean_ctor_get(v_inst_961_, 2);
lean_inc(v_isDebugEnabled_970_);
lean_dec_ref(v_inst_961_);
v___x_971_ = lean_box(v_bi_964_);
lean_inc_ref(v_b_966_);
lean_inc_ref(v_t_965_);
v___f_972_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_972_, 0, v_x_963_);
lean_closure_set(v___f_972_, 1, v_t_965_);
lean_closure_set(v___f_972_, 2, v_b_966_);
lean_closure_set(v___f_972_, 3, v___x_971_);
lean_closure_set(v___f_972_, 4, v_share1_968_);
lean_inc_ref(v___f_972_);
v___f_973_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_973_, 0, v___f_972_);
v___f_974_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_974_, 0, v___f_972_);
lean_closure_set(v___f_974_, 1, v_assertShared_969_);
lean_closure_set(v___f_974_, 2, v_b_966_);
lean_closure_set(v___f_974_, 3, v_toBind_967_);
lean_closure_set(v___f_974_, 4, v___f_973_);
lean_closure_set(v___f_974_, 5, v_t_965_);
v___x_975_ = lean_apply_4(v_toBind_967_, lean_box(0), lean_box(0), v_isDebugEnabled_970_, v___f_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___boxed(lean_object* v_inst_976_, lean_object* v_inst_977_, lean_object* v_x_978_, lean_object* v_bi_979_, lean_object* v_t_980_, lean_object* v_b_981_){
_start:
{
uint8_t v_bi_boxed_982_; lean_object* v_res_983_; 
v_bi_boxed_982_ = lean_unbox(v_bi_979_);
v_res_983_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_976_, v_inst_977_, v_x_978_, v_bi_boxed_982_, v_t_980_, v_b_981_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS(lean_object* v_m_984_, lean_object* v_inst_985_, lean_object* v_inst_986_, lean_object* v_x_987_, uint8_t v_bi_988_, lean_object* v_t_989_, lean_object* v_b_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_985_, v_inst_986_, v_x_987_, v_bi_988_, v_t_989_, v_b_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___boxed(lean_object* v_m_992_, lean_object* v_inst_993_, lean_object* v_inst_994_, lean_object* v_x_995_, lean_object* v_bi_996_, lean_object* v_t_997_, lean_object* v_b_998_){
_start:
{
uint8_t v_bi_boxed_999_; lean_object* v_res_1000_; 
v_bi_boxed_999_ = lean_unbox(v_bi_996_);
v_res_1000_ = l_Lean_Meta_Sym_Internal_mkLambdaS(v_m_992_, v_inst_993_, v_inst_994_, v_x_995_, v_bi_boxed_999_, v_t_997_, v_b_998_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0(lean_object* v_x_1001_, lean_object* v_t_1002_, lean_object* v_b_1003_, uint8_t v_bi_1004_, lean_object* v_share1_1005_, lean_object* v_____r_1006_){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1007_ = l_Lean_Expr_forallE___override(v_x_1001_, v_t_1002_, v_b_1003_, v_bi_1004_);
v___x_1008_ = lean_apply_1(v_share1_1005_, v___x_1007_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0___boxed(lean_object* v_x_1009_, lean_object* v_t_1010_, lean_object* v_b_1011_, lean_object* v_bi_1012_, lean_object* v_share1_1013_, lean_object* v_____r_1014_){
_start:
{
uint8_t v_bi_boxed_1015_; lean_object* v_res_1016_; 
v_bi_boxed_1015_ = lean_unbox(v_bi_1012_);
v_res_1016_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0(v_x_1009_, v_t_1010_, v_b_1011_, v_bi_boxed_1015_, v_share1_1013_, v_____r_1014_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg(lean_object* v_inst_1017_, lean_object* v_inst_1018_, lean_object* v_x_1019_, uint8_t v_bi_1020_, lean_object* v_t_1021_, lean_object* v_b_1022_){
_start:
{
lean_object* v_toBind_1023_; lean_object* v_share1_1024_; lean_object* v_assertShared_1025_; lean_object* v_isDebugEnabled_1026_; lean_object* v___x_1027_; lean_object* v___f_1028_; lean_object* v___f_1029_; lean_object* v___f_1030_; lean_object* v___x_1031_; 
v_toBind_1023_ = lean_ctor_get(v_inst_1018_, 1);
lean_inc_n(v_toBind_1023_, 2);
lean_dec_ref(v_inst_1018_);
v_share1_1024_ = lean_ctor_get(v_inst_1017_, 0);
lean_inc(v_share1_1024_);
v_assertShared_1025_ = lean_ctor_get(v_inst_1017_, 1);
lean_inc(v_assertShared_1025_);
v_isDebugEnabled_1026_ = lean_ctor_get(v_inst_1017_, 2);
lean_inc(v_isDebugEnabled_1026_);
lean_dec_ref(v_inst_1017_);
v___x_1027_ = lean_box(v_bi_1020_);
lean_inc_ref(v_b_1022_);
lean_inc_ref(v_t_1021_);
v___f_1028_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1028_, 0, v_x_1019_);
lean_closure_set(v___f_1028_, 1, v_t_1021_);
lean_closure_set(v___f_1028_, 2, v_b_1022_);
lean_closure_set(v___f_1028_, 3, v___x_1027_);
lean_closure_set(v___f_1028_, 4, v_share1_1024_);
lean_inc_ref(v___f_1028_);
v___f_1029_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1029_, 0, v___f_1028_);
v___f_1030_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_1030_, 0, v___f_1028_);
lean_closure_set(v___f_1030_, 1, v_assertShared_1025_);
lean_closure_set(v___f_1030_, 2, v_b_1022_);
lean_closure_set(v___f_1030_, 3, v_toBind_1023_);
lean_closure_set(v___f_1030_, 4, v___f_1029_);
lean_closure_set(v___f_1030_, 5, v_t_1021_);
v___x_1031_ = lean_apply_4(v_toBind_1023_, lean_box(0), lean_box(0), v_isDebugEnabled_1026_, v___f_1030_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___boxed(lean_object* v_inst_1032_, lean_object* v_inst_1033_, lean_object* v_x_1034_, lean_object* v_bi_1035_, lean_object* v_t_1036_, lean_object* v_b_1037_){
_start:
{
uint8_t v_bi_boxed_1038_; lean_object* v_res_1039_; 
v_bi_boxed_1038_ = lean_unbox(v_bi_1035_);
v_res_1039_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1032_, v_inst_1033_, v_x_1034_, v_bi_boxed_1038_, v_t_1036_, v_b_1037_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS(lean_object* v_m_1040_, lean_object* v_inst_1041_, lean_object* v_inst_1042_, lean_object* v_x_1043_, uint8_t v_bi_1044_, lean_object* v_t_1045_, lean_object* v_b_1046_){
_start:
{
lean_object* v___x_1047_; 
v___x_1047_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1041_, v_inst_1042_, v_x_1043_, v_bi_1044_, v_t_1045_, v_b_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___boxed(lean_object* v_m_1048_, lean_object* v_inst_1049_, lean_object* v_inst_1050_, lean_object* v_x_1051_, lean_object* v_bi_1052_, lean_object* v_t_1053_, lean_object* v_b_1054_){
_start:
{
uint8_t v_bi_boxed_1055_; lean_object* v_res_1056_; 
v_bi_boxed_1055_ = lean_unbox(v_bi_1052_);
v_res_1056_ = l_Lean_Meta_Sym_Internal_mkForallS(v_m_1048_, v_inst_1049_, v_inst_1050_, v_x_1051_, v_bi_boxed_1055_, v_t_1053_, v_b_1054_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0(lean_object* v_x_1057_, lean_object* v_t_1058_, lean_object* v_v_1059_, lean_object* v_b_1060_, uint8_t v_nondep_1061_, lean_object* v_share1_1062_, lean_object* v_____r_1063_){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1064_ = l_Lean_Expr_letE___override(v_x_1057_, v_t_1058_, v_v_1059_, v_b_1060_, v_nondep_1061_);
v___x_1065_ = lean_apply_1(v_share1_1062_, v___x_1064_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0___boxed(lean_object* v_x_1066_, lean_object* v_t_1067_, lean_object* v_v_1068_, lean_object* v_b_1069_, lean_object* v_nondep_1070_, lean_object* v_share1_1071_, lean_object* v_____r_1072_){
_start:
{
uint8_t v_nondep_boxed_1073_; lean_object* v_res_1074_; 
v_nondep_boxed_1073_ = lean_unbox(v_nondep_1070_);
v_res_1074_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0(v_x_1066_, v_t_1067_, v_v_1068_, v_b_1069_, v_nondep_boxed_1073_, v_share1_1071_, v_____r_1072_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__3(lean_object* v_assertShared_1075_, lean_object* v_v_1076_, lean_object* v_toBind_1077_, lean_object* v___f_1078_, lean_object* v_____r_1079_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1080_ = lean_apply_1(v_assertShared_1075_, v_v_1076_);
v___x_1081_ = lean_apply_4(v_toBind_1077_, lean_box(0), lean_box(0), v___x_1080_, v___f_1078_);
return v___x_1081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1(lean_object* v___f_1082_, lean_object* v_assertShared_1083_, lean_object* v_b_1084_, lean_object* v_toBind_1085_, lean_object* v___f_1086_, lean_object* v_v_1087_, lean_object* v_t_1088_, uint8_t v_____do__lift_1089_){
_start:
{
if (v_____do__lift_1089_ == 0)
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
lean_dec_ref(v_t_1088_);
lean_dec_ref(v_v_1087_);
lean_dec(v___f_1086_);
lean_dec(v_toBind_1085_);
lean_dec_ref(v_b_1084_);
lean_dec(v_assertShared_1083_);
v___x_1090_ = lean_box(0);
v___x_1091_ = lean_apply_1(v___f_1082_, v___x_1090_);
return v___x_1091_;
}
else
{
lean_object* v___f_1092_; lean_object* v___f_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
lean_dec(v___f_1082_);
lean_inc_n(v_toBind_1085_, 2);
lean_inc_n(v_assertShared_1083_, 2);
v___f_1092_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1092_, 0, v_assertShared_1083_);
lean_closure_set(v___f_1092_, 1, v_b_1084_);
lean_closure_set(v___f_1092_, 2, v_toBind_1085_);
lean_closure_set(v___f_1092_, 3, v___f_1086_);
v___f_1093_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1093_, 0, v_assertShared_1083_);
lean_closure_set(v___f_1093_, 1, v_v_1087_);
lean_closure_set(v___f_1093_, 2, v_toBind_1085_);
lean_closure_set(v___f_1093_, 3, v___f_1092_);
v___x_1094_ = lean_apply_1(v_assertShared_1083_, v_t_1088_);
v___x_1095_ = lean_apply_4(v_toBind_1085_, lean_box(0), lean_box(0), v___x_1094_, v___f_1093_);
return v___x_1095_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed(lean_object* v___f_1096_, lean_object* v_assertShared_1097_, lean_object* v_b_1098_, lean_object* v_toBind_1099_, lean_object* v___f_1100_, lean_object* v_v_1101_, lean_object* v_t_1102_, lean_object* v_____do__lift_1103_){
_start:
{
uint8_t v_____do__lift_84__boxed_1104_; lean_object* v_res_1105_; 
v_____do__lift_84__boxed_1104_ = lean_unbox(v_____do__lift_1103_);
v_res_1105_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1(v___f_1096_, v_assertShared_1097_, v_b_1098_, v_toBind_1099_, v___f_1100_, v_v_1101_, v_t_1102_, v_____do__lift_84__boxed_1104_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg(lean_object* v_inst_1106_, lean_object* v_inst_1107_, lean_object* v_x_1108_, lean_object* v_t_1109_, lean_object* v_v_1110_, lean_object* v_b_1111_, uint8_t v_nondep_1112_){
_start:
{
lean_object* v_toBind_1113_; lean_object* v_share1_1114_; lean_object* v_assertShared_1115_; lean_object* v_isDebugEnabled_1116_; lean_object* v___x_1117_; lean_object* v___f_1118_; lean_object* v___f_1119_; lean_object* v___f_1120_; lean_object* v___x_1121_; 
v_toBind_1113_ = lean_ctor_get(v_inst_1107_, 1);
lean_inc_n(v_toBind_1113_, 2);
lean_dec_ref(v_inst_1107_);
v_share1_1114_ = lean_ctor_get(v_inst_1106_, 0);
lean_inc(v_share1_1114_);
v_assertShared_1115_ = lean_ctor_get(v_inst_1106_, 1);
lean_inc(v_assertShared_1115_);
v_isDebugEnabled_1116_ = lean_ctor_get(v_inst_1106_, 2);
lean_inc(v_isDebugEnabled_1116_);
lean_dec_ref(v_inst_1106_);
v___x_1117_ = lean_box(v_nondep_1112_);
lean_inc_ref(v_b_1111_);
lean_inc_ref(v_v_1110_);
lean_inc_ref(v_t_1109_);
v___f_1118_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1118_, 0, v_x_1108_);
lean_closure_set(v___f_1118_, 1, v_t_1109_);
lean_closure_set(v___f_1118_, 2, v_v_1110_);
lean_closure_set(v___f_1118_, 3, v_b_1111_);
lean_closure_set(v___f_1118_, 4, v___x_1117_);
lean_closure_set(v___f_1118_, 5, v_share1_1114_);
lean_inc_ref(v___f_1118_);
v___f_1119_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1119_, 0, v___f_1118_);
v___f_1120_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_1120_, 0, v___f_1118_);
lean_closure_set(v___f_1120_, 1, v_assertShared_1115_);
lean_closure_set(v___f_1120_, 2, v_b_1111_);
lean_closure_set(v___f_1120_, 3, v_toBind_1113_);
lean_closure_set(v___f_1120_, 4, v___f_1119_);
lean_closure_set(v___f_1120_, 5, v_v_1110_);
lean_closure_set(v___f_1120_, 6, v_t_1109_);
v___x_1121_ = lean_apply_4(v_toBind_1113_, lean_box(0), lean_box(0), v_isDebugEnabled_1116_, v___f_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___boxed(lean_object* v_inst_1122_, lean_object* v_inst_1123_, lean_object* v_x_1124_, lean_object* v_t_1125_, lean_object* v_v_1126_, lean_object* v_b_1127_, lean_object* v_nondep_1128_){
_start:
{
uint8_t v_nondep_boxed_1129_; lean_object* v_res_1130_; 
v_nondep_boxed_1129_ = lean_unbox(v_nondep_1128_);
v_res_1130_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1122_, v_inst_1123_, v_x_1124_, v_t_1125_, v_v_1126_, v_b_1127_, v_nondep_boxed_1129_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS(lean_object* v_m_1131_, lean_object* v_inst_1132_, lean_object* v_inst_1133_, lean_object* v_x_1134_, lean_object* v_t_1135_, lean_object* v_v_1136_, lean_object* v_b_1137_, uint8_t v_nondep_1138_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1132_, v_inst_1133_, v_x_1134_, v_t_1135_, v_v_1136_, v_b_1137_, v_nondep_1138_);
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___boxed(lean_object* v_m_1140_, lean_object* v_inst_1141_, lean_object* v_inst_1142_, lean_object* v_x_1143_, lean_object* v_t_1144_, lean_object* v_v_1145_, lean_object* v_b_1146_, lean_object* v_nondep_1147_){
_start:
{
uint8_t v_nondep_boxed_1148_; lean_object* v_res_1149_; 
v_nondep_boxed_1148_ = lean_unbox(v_nondep_1147_);
v_res_1149_ = l_Lean_Meta_Sym_Internal_mkLetS(v_m_1140_, v_inst_1141_, v_inst_1142_, v_x_1143_, v_t_1144_, v_v_1145_, v_b_1146_, v_nondep_boxed_1148_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS___redArg___lam__0(lean_object* v_x_1150_, lean_object* v_t_1151_, lean_object* v_v_1152_, lean_object* v_b_1153_, lean_object* v_share1_1154_, lean_object* v_____r_1155_){
_start:
{
uint8_t v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1156_ = 1;
v___x_1157_ = l_Lean_Expr_letE___override(v_x_1150_, v_t_1151_, v_v_1152_, v_b_1153_, v___x_1156_);
v___x_1158_ = lean_apply_1(v_share1_1154_, v___x_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS___redArg(lean_object* v_inst_1159_, lean_object* v_inst_1160_, lean_object* v_x_1161_, lean_object* v_t_1162_, lean_object* v_v_1163_, lean_object* v_b_1164_){
_start:
{
lean_object* v_toBind_1165_; lean_object* v_share1_1166_; lean_object* v_assertShared_1167_; lean_object* v_isDebugEnabled_1168_; lean_object* v___f_1169_; lean_object* v___f_1170_; lean_object* v___f_1171_; lean_object* v___x_1172_; 
v_toBind_1165_ = lean_ctor_get(v_inst_1160_, 1);
lean_inc_n(v_toBind_1165_, 2);
lean_dec_ref(v_inst_1160_);
v_share1_1166_ = lean_ctor_get(v_inst_1159_, 0);
lean_inc(v_share1_1166_);
v_assertShared_1167_ = lean_ctor_get(v_inst_1159_, 1);
lean_inc(v_assertShared_1167_);
v_isDebugEnabled_1168_ = lean_ctor_get(v_inst_1159_, 2);
lean_inc(v_isDebugEnabled_1168_);
lean_dec_ref(v_inst_1159_);
lean_inc_ref(v_b_1164_);
lean_inc_ref(v_v_1163_);
lean_inc_ref(v_t_1162_);
v___f_1169_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkHaveS___redArg___lam__0), 6, 5);
lean_closure_set(v___f_1169_, 0, v_x_1161_);
lean_closure_set(v___f_1169_, 1, v_t_1162_);
lean_closure_set(v___f_1169_, 2, v_v_1163_);
lean_closure_set(v___f_1169_, 3, v_b_1164_);
lean_closure_set(v___f_1169_, 4, v_share1_1166_);
lean_inc_ref(v___f_1169_);
v___f_1170_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1170_, 0, v___f_1169_);
v___f_1171_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_1171_, 0, v___f_1169_);
lean_closure_set(v___f_1171_, 1, v_assertShared_1167_);
lean_closure_set(v___f_1171_, 2, v_b_1164_);
lean_closure_set(v___f_1171_, 3, v_toBind_1165_);
lean_closure_set(v___f_1171_, 4, v___f_1170_);
lean_closure_set(v___f_1171_, 5, v_v_1163_);
lean_closure_set(v___f_1171_, 6, v_t_1162_);
v___x_1172_ = lean_apply_4(v_toBind_1165_, lean_box(0), lean_box(0), v_isDebugEnabled_1168_, v___f_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS(lean_object* v_m_1173_, lean_object* v_inst_1174_, lean_object* v_inst_1175_, lean_object* v_x_1176_, lean_object* v_t_1177_, lean_object* v_v_1178_, lean_object* v_b_1179_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = l_Lean_Meta_Sym_Internal_mkHaveS___redArg(v_inst_1174_, v_inst_1175_, v_x_1176_, v_t_1177_, v_v_1178_, v_b_1179_);
return v___x_1180_;
}
}
static lean_object* _init_l_Lean_Expr_updateAppS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1183_ = ((lean_object*)(l_Lean_Expr_updateAppS_x21___redArg___closed__1));
v___x_1184_ = lean_unsigned_to_nat(25u);
v___x_1185_ = lean_unsigned_to_nat(148u);
v___x_1186_ = ((lean_object*)(l_Lean_Expr_updateAppS_x21___redArg___closed__0));
v___x_1187_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1188_ = l_mkPanicMessageWithDecl(v___x_1187_, v___x_1186_, v___x_1185_, v___x_1184_, v___x_1183_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppS_x21___redArg(lean_object* v_inst_1189_, lean_object* v_inst_1190_, lean_object* v_e_1191_, lean_object* v_newFn_1192_, lean_object* v_newArg_1193_){
_start:
{
if (lean_ptr_tag(v_e_1191_) == 5)
{
lean_object* v_toApplicative_1194_; lean_object* v_toPure_1195_; lean_object* v_fn_1196_; lean_object* v_arg_1197_; size_t v___x_1198_; size_t v___x_1199_; uint8_t v___x_1200_; 
v_toApplicative_1194_ = lean_ctor_get(v_inst_1190_, 0);
v_toPure_1195_ = lean_ctor_get(v_toApplicative_1194_, 1);
v_fn_1196_ = lean_ctor_get(v_e_1191_, 0);
v_arg_1197_ = lean_ctor_get(v_e_1191_, 1);
v___x_1198_ = lean_ptr_addr(v_fn_1196_);
v___x_1199_ = lean_ptr_addr(v_newFn_1192_);
v___x_1200_ = lean_usize_dec_eq(v___x_1198_, v___x_1199_);
if (v___x_1200_ == 0)
{
lean_object* v___x_1201_; 
lean_dec_ref_known(v_e_1191_, 2);
v___x_1201_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1189_, v_inst_1190_, v_newFn_1192_, v_newArg_1193_);
return v___x_1201_;
}
else
{
size_t v___x_1202_; size_t v___x_1203_; uint8_t v___x_1204_; 
v___x_1202_ = lean_ptr_addr(v_arg_1197_);
v___x_1203_ = lean_ptr_addr(v_newArg_1193_);
v___x_1204_ = lean_usize_dec_eq(v___x_1202_, v___x_1203_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; 
lean_dec_ref_known(v_e_1191_, 2);
v___x_1205_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1189_, v_inst_1190_, v_newFn_1192_, v_newArg_1193_);
return v___x_1205_;
}
else
{
lean_object* v___x_1206_; 
lean_inc(v_toPure_1195_);
lean_dec_ref(v_newArg_1193_);
lean_dec_ref(v_newFn_1192_);
lean_dec_ref(v_inst_1190_);
lean_dec_ref(v_inst_1189_);
v___x_1206_ = lean_apply_2(v_toPure_1195_, lean_box(0), v_e_1191_);
return v___x_1206_;
}
}
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
lean_dec_ref(v_newArg_1193_);
lean_dec_ref(v_newFn_1192_);
lean_dec_ref(v_e_1191_);
lean_dec_ref(v_inst_1189_);
v___x_1207_ = l_Lean_instInhabitedExpr;
v___x_1208_ = l_instInhabitedOfMonad___redArg(v_inst_1190_, v___x_1207_);
v___x_1209_ = lean_obj_once(&l_Lean_Expr_updateAppS_x21___redArg___closed__2, &l_Lean_Expr_updateAppS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateAppS_x21___redArg___closed__2);
v___x_1210_ = l_panic___redArg(v___x_1208_, v___x_1209_);
lean_dec(v___x_1208_);
return v___x_1210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppS_x21(lean_object* v_m_1211_, lean_object* v_inst_1212_, lean_object* v_inst_1213_, lean_object* v_e_1214_, lean_object* v_newFn_1215_, lean_object* v_newArg_1216_){
_start:
{
if (lean_ptr_tag(v_e_1214_) == 5)
{
lean_object* v_toApplicative_1217_; lean_object* v_toPure_1218_; lean_object* v_fn_1219_; lean_object* v_arg_1220_; size_t v___x_1221_; size_t v___x_1222_; uint8_t v___x_1223_; 
v_toApplicative_1217_ = lean_ctor_get(v_inst_1213_, 0);
v_toPure_1218_ = lean_ctor_get(v_toApplicative_1217_, 1);
v_fn_1219_ = lean_ctor_get(v_e_1214_, 0);
v_arg_1220_ = lean_ctor_get(v_e_1214_, 1);
v___x_1221_ = lean_ptr_addr(v_fn_1219_);
v___x_1222_ = lean_ptr_addr(v_newFn_1215_);
v___x_1223_ = lean_usize_dec_eq(v___x_1221_, v___x_1222_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; 
lean_dec_ref_known(v_e_1214_, 2);
v___x_1224_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1212_, v_inst_1213_, v_newFn_1215_, v_newArg_1216_);
return v___x_1224_;
}
else
{
size_t v___x_1225_; size_t v___x_1226_; uint8_t v___x_1227_; 
v___x_1225_ = lean_ptr_addr(v_arg_1220_);
v___x_1226_ = lean_ptr_addr(v_newArg_1216_);
v___x_1227_ = lean_usize_dec_eq(v___x_1225_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; 
lean_dec_ref_known(v_e_1214_, 2);
v___x_1228_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1212_, v_inst_1213_, v_newFn_1215_, v_newArg_1216_);
return v___x_1228_;
}
else
{
lean_object* v___x_1229_; 
lean_inc(v_toPure_1218_);
lean_dec_ref(v_newArg_1216_);
lean_dec_ref(v_newFn_1215_);
lean_dec_ref(v_inst_1213_);
lean_dec_ref(v_inst_1212_);
v___x_1229_ = lean_apply_2(v_toPure_1218_, lean_box(0), v_e_1214_);
return v___x_1229_;
}
}
}
else
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
lean_dec_ref(v_newArg_1216_);
lean_dec_ref(v_newFn_1215_);
lean_dec_ref(v_e_1214_);
lean_dec_ref(v_inst_1212_);
v___x_1230_ = l_Lean_instInhabitedExpr;
v___x_1231_ = l_instInhabitedOfMonad___redArg(v_inst_1213_, v___x_1230_);
v___x_1232_ = lean_obj_once(&l_Lean_Expr_updateAppS_x21___redArg___closed__2, &l_Lean_Expr_updateAppS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateAppS_x21___redArg___closed__2);
v___x_1233_ = l_panic___redArg(v___x_1231_, v___x_1232_);
lean_dec(v___x_1231_);
return v___x_1233_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateMDataS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1236_ = ((lean_object*)(l_Lean_Expr_updateMDataS_x21___redArg___closed__1));
v___x_1237_ = lean_unsigned_to_nat(24u);
v___x_1238_ = lean_unsigned_to_nat(152u);
v___x_1239_ = ((lean_object*)(l_Lean_Expr_updateMDataS_x21___redArg___closed__0));
v___x_1240_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1241_ = l_mkPanicMessageWithDecl(v___x_1240_, v___x_1239_, v___x_1238_, v___x_1237_, v___x_1236_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateMDataS_x21___redArg(lean_object* v_inst_1242_, lean_object* v_inst_1243_, lean_object* v_e_1244_, lean_object* v_newExpr_1245_){
_start:
{
if (lean_ptr_tag(v_e_1244_) == 10)
{
lean_object* v_toApplicative_1246_; lean_object* v_toPure_1247_; lean_object* v_data_1248_; lean_object* v_expr_1249_; size_t v___x_1250_; size_t v___x_1251_; uint8_t v___x_1252_; 
v_toApplicative_1246_ = lean_ctor_get(v_inst_1243_, 0);
v_toPure_1247_ = lean_ctor_get(v_toApplicative_1246_, 1);
v_data_1248_ = lean_ctor_get(v_e_1244_, 0);
v_expr_1249_ = lean_ctor_get(v_e_1244_, 1);
v___x_1250_ = lean_ptr_addr(v_expr_1249_);
v___x_1251_ = lean_ptr_addr(v_newExpr_1245_);
v___x_1252_ = lean_usize_dec_eq(v___x_1250_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; 
lean_inc(v_data_1248_);
lean_dec_ref_known(v_e_1244_, 2);
v___x_1253_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg(v_inst_1242_, v_inst_1243_, v_data_1248_, v_newExpr_1245_);
return v___x_1253_;
}
else
{
lean_object* v___x_1254_; 
lean_inc(v_toPure_1247_);
lean_dec_ref(v_newExpr_1245_);
lean_dec_ref(v_inst_1243_);
lean_dec_ref(v_inst_1242_);
v___x_1254_ = lean_apply_2(v_toPure_1247_, lean_box(0), v_e_1244_);
return v___x_1254_;
}
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
lean_dec_ref(v_newExpr_1245_);
lean_dec_ref(v_e_1244_);
lean_dec_ref(v_inst_1242_);
v___x_1255_ = l_Lean_instInhabitedExpr;
v___x_1256_ = l_instInhabitedOfMonad___redArg(v_inst_1243_, v___x_1255_);
v___x_1257_ = lean_obj_once(&l_Lean_Expr_updateMDataS_x21___redArg___closed__2, &l_Lean_Expr_updateMDataS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateMDataS_x21___redArg___closed__2);
v___x_1258_ = l_panic___redArg(v___x_1256_, v___x_1257_);
lean_dec(v___x_1256_);
return v___x_1258_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateMDataS_x21(lean_object* v_m_1259_, lean_object* v_inst_1260_, lean_object* v_inst_1261_, lean_object* v_e_1262_, lean_object* v_newExpr_1263_){
_start:
{
if (lean_ptr_tag(v_e_1262_) == 10)
{
lean_object* v_toApplicative_1264_; lean_object* v_toPure_1265_; lean_object* v_data_1266_; lean_object* v_expr_1267_; size_t v___x_1268_; size_t v___x_1269_; uint8_t v___x_1270_; 
v_toApplicative_1264_ = lean_ctor_get(v_inst_1261_, 0);
v_toPure_1265_ = lean_ctor_get(v_toApplicative_1264_, 1);
v_data_1266_ = lean_ctor_get(v_e_1262_, 0);
v_expr_1267_ = lean_ctor_get(v_e_1262_, 1);
v___x_1268_ = lean_ptr_addr(v_expr_1267_);
v___x_1269_ = lean_ptr_addr(v_newExpr_1263_);
v___x_1270_ = lean_usize_dec_eq(v___x_1268_, v___x_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1271_; 
lean_inc(v_data_1266_);
lean_dec_ref_known(v_e_1262_, 2);
v___x_1271_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg(v_inst_1260_, v_inst_1261_, v_data_1266_, v_newExpr_1263_);
return v___x_1271_;
}
else
{
lean_object* v___x_1272_; 
lean_inc(v_toPure_1265_);
lean_dec_ref(v_newExpr_1263_);
lean_dec_ref(v_inst_1261_);
lean_dec_ref(v_inst_1260_);
v___x_1272_ = lean_apply_2(v_toPure_1265_, lean_box(0), v_e_1262_);
return v___x_1272_;
}
}
else
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; 
lean_dec_ref(v_newExpr_1263_);
lean_dec_ref(v_e_1262_);
lean_dec_ref(v_inst_1260_);
v___x_1273_ = l_Lean_instInhabitedExpr;
v___x_1274_ = l_instInhabitedOfMonad___redArg(v_inst_1261_, v___x_1273_);
v___x_1275_ = lean_obj_once(&l_Lean_Expr_updateMDataS_x21___redArg___closed__2, &l_Lean_Expr_updateMDataS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateMDataS_x21___redArg___closed__2);
v___x_1276_ = l_panic___redArg(v___x_1274_, v___x_1275_);
lean_dec(v___x_1274_);
return v___x_1276_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateProjS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1279_ = ((lean_object*)(l_Lean_Expr_updateProjS_x21___redArg___closed__1));
v___x_1280_ = lean_unsigned_to_nat(25u);
v___x_1281_ = lean_unsigned_to_nat(156u);
v___x_1282_ = ((lean_object*)(l_Lean_Expr_updateProjS_x21___redArg___closed__0));
v___x_1283_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1284_ = l_mkPanicMessageWithDecl(v___x_1283_, v___x_1282_, v___x_1281_, v___x_1280_, v___x_1279_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateProjS_x21___redArg(lean_object* v_inst_1285_, lean_object* v_inst_1286_, lean_object* v_e_1287_, lean_object* v_newExpr_1288_){
_start:
{
if (lean_ptr_tag(v_e_1287_) == 11)
{
lean_object* v_toApplicative_1289_; lean_object* v_toPure_1290_; lean_object* v_typeName_1291_; lean_object* v_idx_1292_; lean_object* v_struct_1293_; size_t v___x_1294_; size_t v___x_1295_; uint8_t v___x_1296_; 
v_toApplicative_1289_ = lean_ctor_get(v_inst_1286_, 0);
v_toPure_1290_ = lean_ctor_get(v_toApplicative_1289_, 1);
v_typeName_1291_ = lean_ctor_get(v_e_1287_, 0);
v_idx_1292_ = lean_ctor_get(v_e_1287_, 1);
v_struct_1293_ = lean_ctor_get(v_e_1287_, 2);
v___x_1294_ = lean_ptr_addr(v_struct_1293_);
v___x_1295_ = lean_ptr_addr(v_newExpr_1288_);
v___x_1296_ = lean_usize_dec_eq(v___x_1294_, v___x_1295_);
if (v___x_1296_ == 0)
{
lean_object* v___x_1297_; 
lean_inc(v_idx_1292_);
lean_inc(v_typeName_1291_);
lean_dec_ref_known(v_e_1287_, 3);
v___x_1297_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg(v_inst_1285_, v_inst_1286_, v_typeName_1291_, v_idx_1292_, v_newExpr_1288_);
return v___x_1297_;
}
else
{
lean_object* v___x_1298_; 
lean_inc(v_toPure_1290_);
lean_dec_ref(v_newExpr_1288_);
lean_dec_ref(v_inst_1286_);
lean_dec_ref(v_inst_1285_);
v___x_1298_ = lean_apply_2(v_toPure_1290_, lean_box(0), v_e_1287_);
return v___x_1298_;
}
}
else
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
lean_dec_ref(v_newExpr_1288_);
lean_dec_ref(v_e_1287_);
lean_dec_ref(v_inst_1285_);
v___x_1299_ = l_Lean_instInhabitedExpr;
v___x_1300_ = l_instInhabitedOfMonad___redArg(v_inst_1286_, v___x_1299_);
v___x_1301_ = lean_obj_once(&l_Lean_Expr_updateProjS_x21___redArg___closed__2, &l_Lean_Expr_updateProjS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateProjS_x21___redArg___closed__2);
v___x_1302_ = l_panic___redArg(v___x_1300_, v___x_1301_);
lean_dec(v___x_1300_);
return v___x_1302_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateProjS_x21(lean_object* v_m_1303_, lean_object* v_inst_1304_, lean_object* v_inst_1305_, lean_object* v_e_1306_, lean_object* v_newExpr_1307_){
_start:
{
if (lean_ptr_tag(v_e_1306_) == 11)
{
lean_object* v_toApplicative_1308_; lean_object* v_toPure_1309_; lean_object* v_typeName_1310_; lean_object* v_idx_1311_; lean_object* v_struct_1312_; size_t v___x_1313_; size_t v___x_1314_; uint8_t v___x_1315_; 
v_toApplicative_1308_ = lean_ctor_get(v_inst_1305_, 0);
v_toPure_1309_ = lean_ctor_get(v_toApplicative_1308_, 1);
v_typeName_1310_ = lean_ctor_get(v_e_1306_, 0);
v_idx_1311_ = lean_ctor_get(v_e_1306_, 1);
v_struct_1312_ = lean_ctor_get(v_e_1306_, 2);
v___x_1313_ = lean_ptr_addr(v_struct_1312_);
v___x_1314_ = lean_ptr_addr(v_newExpr_1307_);
v___x_1315_ = lean_usize_dec_eq(v___x_1313_, v___x_1314_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; 
lean_inc(v_idx_1311_);
lean_inc(v_typeName_1310_);
lean_dec_ref_known(v_e_1306_, 3);
v___x_1316_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg(v_inst_1304_, v_inst_1305_, v_typeName_1310_, v_idx_1311_, v_newExpr_1307_);
return v___x_1316_;
}
else
{
lean_object* v___x_1317_; 
lean_inc(v_toPure_1309_);
lean_dec_ref(v_newExpr_1307_);
lean_dec_ref(v_inst_1305_);
lean_dec_ref(v_inst_1304_);
v___x_1317_ = lean_apply_2(v_toPure_1309_, lean_box(0), v_e_1306_);
return v___x_1317_;
}
}
else
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
lean_dec_ref(v_newExpr_1307_);
lean_dec_ref(v_e_1306_);
lean_dec_ref(v_inst_1304_);
v___x_1318_ = l_Lean_instInhabitedExpr;
v___x_1319_ = l_instInhabitedOfMonad___redArg(v_inst_1305_, v___x_1318_);
v___x_1320_ = lean_obj_once(&l_Lean_Expr_updateProjS_x21___redArg___closed__2, &l_Lean_Expr_updateProjS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateProjS_x21___redArg___closed__2);
v___x_1321_ = l_panic___redArg(v___x_1319_, v___x_1320_);
lean_dec(v___x_1319_);
return v___x_1321_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateForallS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1324_ = ((lean_object*)(l_Lean_Expr_updateForallS_x21___redArg___closed__1));
v___x_1325_ = lean_unsigned_to_nat(31u);
v___x_1326_ = lean_unsigned_to_nat(160u);
v___x_1327_ = ((lean_object*)(l_Lean_Expr_updateForallS_x21___redArg___closed__0));
v___x_1328_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1329_ = l_mkPanicMessageWithDecl(v___x_1328_, v___x_1327_, v___x_1326_, v___x_1325_, v___x_1324_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallS_x21___redArg(lean_object* v_inst_1330_, lean_object* v_inst_1331_, lean_object* v_e_1332_, lean_object* v_newDomain_1333_, lean_object* v_newBody_1334_){
_start:
{
if (lean_ptr_tag(v_e_1332_) == 7)
{
lean_object* v_toApplicative_1335_; lean_object* v_toPure_1336_; lean_object* v_binderName_1337_; lean_object* v_binderType_1338_; lean_object* v_body_1339_; uint8_t v_binderInfo_1340_; size_t v___x_1341_; size_t v___x_1342_; uint8_t v___x_1343_; 
v_toApplicative_1335_ = lean_ctor_get(v_inst_1331_, 0);
v_toPure_1336_ = lean_ctor_get(v_toApplicative_1335_, 1);
v_binderName_1337_ = lean_ctor_get(v_e_1332_, 0);
v_binderType_1338_ = lean_ctor_get(v_e_1332_, 1);
v_body_1339_ = lean_ctor_get(v_e_1332_, 2);
v_binderInfo_1340_ = lean_ctor_get_uint8(v_e_1332_, sizeof(void*)*3 + 8);
v___x_1341_ = lean_ptr_addr(v_binderType_1338_);
v___x_1342_ = lean_ptr_addr(v_newDomain_1333_);
v___x_1343_ = lean_usize_dec_eq(v___x_1341_, v___x_1342_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; 
lean_inc(v_binderName_1337_);
lean_dec_ref_known(v_e_1332_, 3);
v___x_1344_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1330_, v_inst_1331_, v_binderName_1337_, v_binderInfo_1340_, v_newDomain_1333_, v_newBody_1334_);
return v___x_1344_;
}
else
{
size_t v___x_1345_; size_t v___x_1346_; uint8_t v___x_1347_; 
v___x_1345_ = lean_ptr_addr(v_body_1339_);
v___x_1346_ = lean_ptr_addr(v_newBody_1334_);
v___x_1347_ = lean_usize_dec_eq(v___x_1345_, v___x_1346_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; 
lean_inc(v_binderName_1337_);
lean_dec_ref_known(v_e_1332_, 3);
v___x_1348_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1330_, v_inst_1331_, v_binderName_1337_, v_binderInfo_1340_, v_newDomain_1333_, v_newBody_1334_);
return v___x_1348_;
}
else
{
lean_object* v___x_1349_; 
lean_inc(v_toPure_1336_);
lean_dec_ref(v_newBody_1334_);
lean_dec_ref(v_newDomain_1333_);
lean_dec_ref(v_inst_1331_);
lean_dec_ref(v_inst_1330_);
v___x_1349_ = lean_apply_2(v_toPure_1336_, lean_box(0), v_e_1332_);
return v___x_1349_;
}
}
}
else
{
lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
lean_dec_ref(v_newBody_1334_);
lean_dec_ref(v_newDomain_1333_);
lean_dec_ref(v_e_1332_);
lean_dec_ref(v_inst_1330_);
v___x_1350_ = l_Lean_instInhabitedExpr;
v___x_1351_ = l_instInhabitedOfMonad___redArg(v_inst_1331_, v___x_1350_);
v___x_1352_ = lean_obj_once(&l_Lean_Expr_updateForallS_x21___redArg___closed__2, &l_Lean_Expr_updateForallS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateForallS_x21___redArg___closed__2);
v___x_1353_ = l_panic___redArg(v___x_1351_, v___x_1352_);
lean_dec(v___x_1351_);
return v___x_1353_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallS_x21(lean_object* v_m_1354_, lean_object* v_inst_1355_, lean_object* v_inst_1356_, lean_object* v_e_1357_, lean_object* v_newDomain_1358_, lean_object* v_newBody_1359_){
_start:
{
if (lean_ptr_tag(v_e_1357_) == 7)
{
lean_object* v_toApplicative_1360_; lean_object* v_toPure_1361_; lean_object* v_binderName_1362_; lean_object* v_binderType_1363_; lean_object* v_body_1364_; uint8_t v_binderInfo_1365_; size_t v___x_1366_; size_t v___x_1367_; uint8_t v___x_1368_; 
v_toApplicative_1360_ = lean_ctor_get(v_inst_1356_, 0);
v_toPure_1361_ = lean_ctor_get(v_toApplicative_1360_, 1);
v_binderName_1362_ = lean_ctor_get(v_e_1357_, 0);
v_binderType_1363_ = lean_ctor_get(v_e_1357_, 1);
v_body_1364_ = lean_ctor_get(v_e_1357_, 2);
v_binderInfo_1365_ = lean_ctor_get_uint8(v_e_1357_, sizeof(void*)*3 + 8);
v___x_1366_ = lean_ptr_addr(v_binderType_1363_);
v___x_1367_ = lean_ptr_addr(v_newDomain_1358_);
v___x_1368_ = lean_usize_dec_eq(v___x_1366_, v___x_1367_);
if (v___x_1368_ == 0)
{
lean_object* v___x_1369_; 
lean_inc(v_binderName_1362_);
lean_dec_ref_known(v_e_1357_, 3);
v___x_1369_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1355_, v_inst_1356_, v_binderName_1362_, v_binderInfo_1365_, v_newDomain_1358_, v_newBody_1359_);
return v___x_1369_;
}
else
{
size_t v___x_1370_; size_t v___x_1371_; uint8_t v___x_1372_; 
v___x_1370_ = lean_ptr_addr(v_body_1364_);
v___x_1371_ = lean_ptr_addr(v_newBody_1359_);
v___x_1372_ = lean_usize_dec_eq(v___x_1370_, v___x_1371_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; 
lean_inc(v_binderName_1362_);
lean_dec_ref_known(v_e_1357_, 3);
v___x_1373_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1355_, v_inst_1356_, v_binderName_1362_, v_binderInfo_1365_, v_newDomain_1358_, v_newBody_1359_);
return v___x_1373_;
}
else
{
lean_object* v___x_1374_; 
lean_inc(v_toPure_1361_);
lean_dec_ref(v_newBody_1359_);
lean_dec_ref(v_newDomain_1358_);
lean_dec_ref(v_inst_1356_);
lean_dec_ref(v_inst_1355_);
v___x_1374_ = lean_apply_2(v_toPure_1361_, lean_box(0), v_e_1357_);
return v___x_1374_;
}
}
}
else
{
lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; 
lean_dec_ref(v_newBody_1359_);
lean_dec_ref(v_newDomain_1358_);
lean_dec_ref(v_e_1357_);
lean_dec_ref(v_inst_1355_);
v___x_1375_ = l_Lean_instInhabitedExpr;
v___x_1376_ = l_instInhabitedOfMonad___redArg(v_inst_1356_, v___x_1375_);
v___x_1377_ = lean_obj_once(&l_Lean_Expr_updateForallS_x21___redArg___closed__2, &l_Lean_Expr_updateForallS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateForallS_x21___redArg___closed__2);
v___x_1378_ = l_panic___redArg(v___x_1376_, v___x_1377_);
lean_dec(v___x_1376_);
return v___x_1378_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateLambdaS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1381_ = ((lean_object*)(l_Lean_Expr_updateLambdaS_x21___redArg___closed__1));
v___x_1382_ = lean_unsigned_to_nat(27u);
v___x_1383_ = lean_unsigned_to_nat(167u);
v___x_1384_ = ((lean_object*)(l_Lean_Expr_updateLambdaS_x21___redArg___closed__0));
v___x_1385_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1386_ = l_mkPanicMessageWithDecl(v___x_1385_, v___x_1384_, v___x_1383_, v___x_1382_, v___x_1381_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaS_x21___redArg(lean_object* v_inst_1387_, lean_object* v_inst_1388_, lean_object* v_e_1389_, lean_object* v_newDomain_1390_, lean_object* v_newBody_1391_){
_start:
{
if (lean_ptr_tag(v_e_1389_) == 6)
{
lean_object* v_toApplicative_1392_; lean_object* v_toPure_1393_; lean_object* v_binderName_1394_; lean_object* v_binderType_1395_; lean_object* v_body_1396_; uint8_t v_binderInfo_1397_; size_t v___x_1398_; size_t v___x_1399_; uint8_t v___x_1400_; 
v_toApplicative_1392_ = lean_ctor_get(v_inst_1388_, 0);
v_toPure_1393_ = lean_ctor_get(v_toApplicative_1392_, 1);
v_binderName_1394_ = lean_ctor_get(v_e_1389_, 0);
v_binderType_1395_ = lean_ctor_get(v_e_1389_, 1);
v_body_1396_ = lean_ctor_get(v_e_1389_, 2);
v_binderInfo_1397_ = lean_ctor_get_uint8(v_e_1389_, sizeof(void*)*3 + 8);
v___x_1398_ = lean_ptr_addr(v_binderType_1395_);
v___x_1399_ = lean_ptr_addr(v_newDomain_1390_);
v___x_1400_ = lean_usize_dec_eq(v___x_1398_, v___x_1399_);
if (v___x_1400_ == 0)
{
lean_object* v___x_1401_; 
lean_inc(v_binderName_1394_);
lean_dec_ref_known(v_e_1389_, 3);
v___x_1401_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1387_, v_inst_1388_, v_binderName_1394_, v_binderInfo_1397_, v_newDomain_1390_, v_newBody_1391_);
return v___x_1401_;
}
else
{
size_t v___x_1402_; size_t v___x_1403_; uint8_t v___x_1404_; 
v___x_1402_ = lean_ptr_addr(v_body_1396_);
v___x_1403_ = lean_ptr_addr(v_newBody_1391_);
v___x_1404_ = lean_usize_dec_eq(v___x_1402_, v___x_1403_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; 
lean_inc(v_binderName_1394_);
lean_dec_ref_known(v_e_1389_, 3);
v___x_1405_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1387_, v_inst_1388_, v_binderName_1394_, v_binderInfo_1397_, v_newDomain_1390_, v_newBody_1391_);
return v___x_1405_;
}
else
{
lean_object* v___x_1406_; 
lean_inc(v_toPure_1393_);
lean_dec_ref(v_newBody_1391_);
lean_dec_ref(v_newDomain_1390_);
lean_dec_ref(v_inst_1388_);
lean_dec_ref(v_inst_1387_);
v___x_1406_ = lean_apply_2(v_toPure_1393_, lean_box(0), v_e_1389_);
return v___x_1406_;
}
}
}
else
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
lean_dec_ref(v_newBody_1391_);
lean_dec_ref(v_newDomain_1390_);
lean_dec_ref(v_e_1389_);
lean_dec_ref(v_inst_1387_);
v___x_1407_ = l_Lean_instInhabitedExpr;
v___x_1408_ = l_instInhabitedOfMonad___redArg(v_inst_1388_, v___x_1407_);
v___x_1409_ = lean_obj_once(&l_Lean_Expr_updateLambdaS_x21___redArg___closed__2, &l_Lean_Expr_updateLambdaS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLambdaS_x21___redArg___closed__2);
v___x_1410_ = l_panic___redArg(v___x_1408_, v___x_1409_);
lean_dec(v___x_1408_);
return v___x_1410_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaS_x21(lean_object* v_m_1411_, lean_object* v_inst_1412_, lean_object* v_inst_1413_, lean_object* v_e_1414_, lean_object* v_newDomain_1415_, lean_object* v_newBody_1416_){
_start:
{
if (lean_ptr_tag(v_e_1414_) == 6)
{
lean_object* v_toApplicative_1417_; lean_object* v_toPure_1418_; lean_object* v_binderName_1419_; lean_object* v_binderType_1420_; lean_object* v_body_1421_; uint8_t v_binderInfo_1422_; size_t v___x_1423_; size_t v___x_1424_; uint8_t v___x_1425_; 
v_toApplicative_1417_ = lean_ctor_get(v_inst_1413_, 0);
v_toPure_1418_ = lean_ctor_get(v_toApplicative_1417_, 1);
v_binderName_1419_ = lean_ctor_get(v_e_1414_, 0);
v_binderType_1420_ = lean_ctor_get(v_e_1414_, 1);
v_body_1421_ = lean_ctor_get(v_e_1414_, 2);
v_binderInfo_1422_ = lean_ctor_get_uint8(v_e_1414_, sizeof(void*)*3 + 8);
v___x_1423_ = lean_ptr_addr(v_binderType_1420_);
v___x_1424_ = lean_ptr_addr(v_newDomain_1415_);
v___x_1425_ = lean_usize_dec_eq(v___x_1423_, v___x_1424_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; 
lean_inc(v_binderName_1419_);
lean_dec_ref_known(v_e_1414_, 3);
v___x_1426_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1412_, v_inst_1413_, v_binderName_1419_, v_binderInfo_1422_, v_newDomain_1415_, v_newBody_1416_);
return v___x_1426_;
}
else
{
size_t v___x_1427_; size_t v___x_1428_; uint8_t v___x_1429_; 
v___x_1427_ = lean_ptr_addr(v_body_1421_);
v___x_1428_ = lean_ptr_addr(v_newBody_1416_);
v___x_1429_ = lean_usize_dec_eq(v___x_1427_, v___x_1428_);
if (v___x_1429_ == 0)
{
lean_object* v___x_1430_; 
lean_inc(v_binderName_1419_);
lean_dec_ref_known(v_e_1414_, 3);
v___x_1430_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1412_, v_inst_1413_, v_binderName_1419_, v_binderInfo_1422_, v_newDomain_1415_, v_newBody_1416_);
return v___x_1430_;
}
else
{
lean_object* v___x_1431_; 
lean_inc(v_toPure_1418_);
lean_dec_ref(v_newBody_1416_);
lean_dec_ref(v_newDomain_1415_);
lean_dec_ref(v_inst_1413_);
lean_dec_ref(v_inst_1412_);
v___x_1431_ = lean_apply_2(v_toPure_1418_, lean_box(0), v_e_1414_);
return v___x_1431_;
}
}
}
else
{
lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
lean_dec_ref(v_newBody_1416_);
lean_dec_ref(v_newDomain_1415_);
lean_dec_ref(v_e_1414_);
lean_dec_ref(v_inst_1412_);
v___x_1432_ = l_Lean_instInhabitedExpr;
v___x_1433_ = l_instInhabitedOfMonad___redArg(v_inst_1413_, v___x_1432_);
v___x_1434_ = lean_obj_once(&l_Lean_Expr_updateLambdaS_x21___redArg___closed__2, &l_Lean_Expr_updateLambdaS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLambdaS_x21___redArg___closed__2);
v___x_1435_ = l_panic___redArg(v___x_1433_, v___x_1434_);
lean_dec(v___x_1433_);
return v___x_1435_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateLetS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1438_ = ((lean_object*)(l_Lean_Expr_updateLetS_x21___redArg___closed__1));
v___x_1439_ = lean_unsigned_to_nat(34u);
v___x_1440_ = lean_unsigned_to_nat(174u);
v___x_1441_ = ((lean_object*)(l_Lean_Expr_updateLetS_x21___redArg___closed__0));
v___x_1442_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1443_ = l_mkPanicMessageWithDecl(v___x_1442_, v___x_1441_, v___x_1440_, v___x_1439_, v___x_1438_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetS_x21___redArg(lean_object* v_inst_1444_, lean_object* v_inst_1445_, lean_object* v_e_1446_, lean_object* v_newType_1447_, lean_object* v_newVal_1448_, lean_object* v_newBody_1449_){
_start:
{
if (lean_ptr_tag(v_e_1446_) == 8)
{
lean_object* v_toApplicative_1450_; lean_object* v_toPure_1451_; lean_object* v_declName_1452_; lean_object* v_type_1453_; lean_object* v_value_1454_; lean_object* v_body_1455_; uint8_t v_nondep_1456_; size_t v___x_1457_; size_t v___x_1458_; uint8_t v___x_1459_; 
v_toApplicative_1450_ = lean_ctor_get(v_inst_1445_, 0);
v_toPure_1451_ = lean_ctor_get(v_toApplicative_1450_, 1);
v_declName_1452_ = lean_ctor_get(v_e_1446_, 0);
v_type_1453_ = lean_ctor_get(v_e_1446_, 1);
v_value_1454_ = lean_ctor_get(v_e_1446_, 2);
v_body_1455_ = lean_ctor_get(v_e_1446_, 3);
v_nondep_1456_ = lean_ctor_get_uint8(v_e_1446_, sizeof(void*)*4 + 8);
v___x_1457_ = lean_ptr_addr(v_type_1453_);
v___x_1458_ = lean_ptr_addr(v_newType_1447_);
v___x_1459_ = lean_usize_dec_eq(v___x_1457_, v___x_1458_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; 
lean_inc(v_declName_1452_);
lean_dec_ref_known(v_e_1446_, 4);
v___x_1460_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1444_, v_inst_1445_, v_declName_1452_, v_newType_1447_, v_newVal_1448_, v_newBody_1449_, v_nondep_1456_);
return v___x_1460_;
}
else
{
size_t v___x_1461_; size_t v___x_1462_; uint8_t v___x_1463_; 
v___x_1461_ = lean_ptr_addr(v_value_1454_);
v___x_1462_ = lean_ptr_addr(v_newVal_1448_);
v___x_1463_ = lean_usize_dec_eq(v___x_1461_, v___x_1462_);
if (v___x_1463_ == 0)
{
lean_object* v___x_1464_; 
lean_inc(v_declName_1452_);
lean_dec_ref_known(v_e_1446_, 4);
v___x_1464_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1444_, v_inst_1445_, v_declName_1452_, v_newType_1447_, v_newVal_1448_, v_newBody_1449_, v_nondep_1456_);
return v___x_1464_;
}
else
{
size_t v___x_1465_; size_t v___x_1466_; uint8_t v___x_1467_; 
v___x_1465_ = lean_ptr_addr(v_body_1455_);
v___x_1466_ = lean_ptr_addr(v_newBody_1449_);
v___x_1467_ = lean_usize_dec_eq(v___x_1465_, v___x_1466_);
if (v___x_1467_ == 0)
{
lean_object* v___x_1468_; 
lean_inc(v_declName_1452_);
lean_dec_ref_known(v_e_1446_, 4);
v___x_1468_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1444_, v_inst_1445_, v_declName_1452_, v_newType_1447_, v_newVal_1448_, v_newBody_1449_, v_nondep_1456_);
return v___x_1468_;
}
else
{
lean_object* v___x_1469_; 
lean_inc(v_toPure_1451_);
lean_dec_ref(v_newBody_1449_);
lean_dec_ref(v_newVal_1448_);
lean_dec_ref(v_newType_1447_);
lean_dec_ref(v_inst_1445_);
lean_dec_ref(v_inst_1444_);
v___x_1469_ = lean_apply_2(v_toPure_1451_, lean_box(0), v_e_1446_);
return v___x_1469_;
}
}
}
}
else
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
lean_dec_ref(v_newBody_1449_);
lean_dec_ref(v_newVal_1448_);
lean_dec_ref(v_newType_1447_);
lean_dec_ref(v_e_1446_);
lean_dec_ref(v_inst_1444_);
v___x_1470_ = l_Lean_instInhabitedExpr;
v___x_1471_ = l_instInhabitedOfMonad___redArg(v_inst_1445_, v___x_1470_);
v___x_1472_ = lean_obj_once(&l_Lean_Expr_updateLetS_x21___redArg___closed__2, &l_Lean_Expr_updateLetS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLetS_x21___redArg___closed__2);
v___x_1473_ = l_panic___redArg(v___x_1471_, v___x_1472_);
lean_dec(v___x_1471_);
return v___x_1473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetS_x21(lean_object* v_m_1474_, lean_object* v_inst_1475_, lean_object* v_inst_1476_, lean_object* v_e_1477_, lean_object* v_newType_1478_, lean_object* v_newVal_1479_, lean_object* v_newBody_1480_){
_start:
{
if (lean_ptr_tag(v_e_1477_) == 8)
{
lean_object* v_toApplicative_1481_; lean_object* v_toPure_1482_; lean_object* v_declName_1483_; lean_object* v_type_1484_; lean_object* v_value_1485_; lean_object* v_body_1486_; uint8_t v_nondep_1487_; size_t v___x_1488_; size_t v___x_1489_; uint8_t v___x_1490_; 
v_toApplicative_1481_ = lean_ctor_get(v_inst_1476_, 0);
v_toPure_1482_ = lean_ctor_get(v_toApplicative_1481_, 1);
v_declName_1483_ = lean_ctor_get(v_e_1477_, 0);
v_type_1484_ = lean_ctor_get(v_e_1477_, 1);
v_value_1485_ = lean_ctor_get(v_e_1477_, 2);
v_body_1486_ = lean_ctor_get(v_e_1477_, 3);
v_nondep_1487_ = lean_ctor_get_uint8(v_e_1477_, sizeof(void*)*4 + 8);
v___x_1488_ = lean_ptr_addr(v_type_1484_);
v___x_1489_ = lean_ptr_addr(v_newType_1478_);
v___x_1490_ = lean_usize_dec_eq(v___x_1488_, v___x_1489_);
if (v___x_1490_ == 0)
{
lean_object* v___x_1491_; 
lean_inc(v_declName_1483_);
lean_dec_ref_known(v_e_1477_, 4);
v___x_1491_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1475_, v_inst_1476_, v_declName_1483_, v_newType_1478_, v_newVal_1479_, v_newBody_1480_, v_nondep_1487_);
return v___x_1491_;
}
else
{
size_t v___x_1492_; size_t v___x_1493_; uint8_t v___x_1494_; 
v___x_1492_ = lean_ptr_addr(v_value_1485_);
v___x_1493_ = lean_ptr_addr(v_newVal_1479_);
v___x_1494_ = lean_usize_dec_eq(v___x_1492_, v___x_1493_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; 
lean_inc(v_declName_1483_);
lean_dec_ref_known(v_e_1477_, 4);
v___x_1495_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1475_, v_inst_1476_, v_declName_1483_, v_newType_1478_, v_newVal_1479_, v_newBody_1480_, v_nondep_1487_);
return v___x_1495_;
}
else
{
size_t v___x_1496_; size_t v___x_1497_; uint8_t v___x_1498_; 
v___x_1496_ = lean_ptr_addr(v_body_1486_);
v___x_1497_ = lean_ptr_addr(v_newBody_1480_);
v___x_1498_ = lean_usize_dec_eq(v___x_1496_, v___x_1497_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; 
lean_inc(v_declName_1483_);
lean_dec_ref_known(v_e_1477_, 4);
v___x_1499_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1475_, v_inst_1476_, v_declName_1483_, v_newType_1478_, v_newVal_1479_, v_newBody_1480_, v_nondep_1487_);
return v___x_1499_;
}
else
{
lean_object* v___x_1500_; 
lean_inc(v_toPure_1482_);
lean_dec_ref(v_newBody_1480_);
lean_dec_ref(v_newVal_1479_);
lean_dec_ref(v_newType_1478_);
lean_dec_ref(v_inst_1476_);
lean_dec_ref(v_inst_1475_);
v___x_1500_ = lean_apply_2(v_toPure_1482_, lean_box(0), v_e_1477_);
return v___x_1500_;
}
}
}
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; 
lean_dec_ref(v_newBody_1480_);
lean_dec_ref(v_newVal_1479_);
lean_dec_ref(v_newType_1478_);
lean_dec_ref(v_e_1477_);
lean_dec_ref(v_inst_1475_);
v___x_1501_ = l_Lean_instInhabitedExpr;
v___x_1502_ = l_instInhabitedOfMonad___redArg(v_inst_1476_, v___x_1501_);
v___x_1503_ = lean_obj_once(&l_Lean_Expr_updateLetS_x21___redArg___closed__2, &l_Lean_Expr_updateLetS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLetS_x21___redArg___closed__2);
v___x_1504_ = l_panic___redArg(v___x_1502_, v___x_1503_);
lean_dec(v___x_1502_);
return v___x_1504_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg___lam__0(lean_object* v_inst_1505_, lean_object* v_inst_1506_, lean_object* v_a_u2082_1507_, lean_object* v_____do__lift_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1505_, v_inst_1506_, v_____do__lift_1508_, v_a_u2082_1507_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg(lean_object* v_inst_1510_, lean_object* v_inst_1511_, lean_object* v_f_1512_, lean_object* v_a_u2081_1513_, lean_object* v_a_u2082_1514_){
_start:
{
lean_object* v_toBind_1515_; lean_object* v___f_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v_toBind_1515_ = lean_ctor_get(v_inst_1511_, 1);
lean_inc(v_toBind_1515_);
lean_inc_ref(v_inst_1511_);
lean_inc_ref(v_inst_1510_);
v___f_1516_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1516_, 0, v_inst_1510_);
lean_closure_set(v___f_1516_, 1, v_inst_1511_);
lean_closure_set(v___f_1516_, 2, v_a_u2082_1514_);
v___x_1517_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1510_, v_inst_1511_, v_f_1512_, v_a_u2081_1513_);
v___x_1518_ = lean_apply_4(v_toBind_1515_, lean_box(0), lean_box(0), v___x_1517_, v___f_1516_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082(lean_object* v_m_1519_, lean_object* v_inst_1520_, lean_object* v_inst_1521_, lean_object* v_f_1522_, lean_object* v_a_u2081_1523_, lean_object* v_a_u2082_1524_){
_start:
{
lean_object* v___x_1525_; 
v___x_1525_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg(v_inst_1520_, v_inst_1521_, v_f_1522_, v_a_u2081_1523_, v_a_u2082_1524_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg___lam__0(lean_object* v_inst_1526_, lean_object* v_inst_1527_, lean_object* v_a_u2083_1528_, lean_object* v_____do__lift_1529_){
_start:
{
lean_object* v___x_1530_; 
v___x_1530_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1526_, v_inst_1527_, v_____do__lift_1529_, v_a_u2083_1528_);
return v___x_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg(lean_object* v_inst_1531_, lean_object* v_inst_1532_, lean_object* v_f_1533_, lean_object* v_a_u2081_1534_, lean_object* v_a_u2082_1535_, lean_object* v_a_u2083_1536_){
_start:
{
lean_object* v_toBind_1537_; lean_object* v___f_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v_toBind_1537_ = lean_ctor_get(v_inst_1532_, 1);
lean_inc(v_toBind_1537_);
lean_inc_ref(v_inst_1532_);
lean_inc_ref(v_inst_1531_);
v___f_1538_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1538_, 0, v_inst_1531_);
lean_closure_set(v___f_1538_, 1, v_inst_1532_);
lean_closure_set(v___f_1538_, 2, v_a_u2083_1536_);
v___x_1539_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg(v_inst_1531_, v_inst_1532_, v_f_1533_, v_a_u2081_1534_, v_a_u2082_1535_);
v___x_1540_ = lean_apply_4(v_toBind_1537_, lean_box(0), lean_box(0), v___x_1539_, v___f_1538_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083(lean_object* v_m_1541_, lean_object* v_inst_1542_, lean_object* v_inst_1543_, lean_object* v_f_1544_, lean_object* v_a_u2081_1545_, lean_object* v_a_u2082_1546_, lean_object* v_a_u2083_1547_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg(v_inst_1542_, v_inst_1543_, v_f_1544_, v_a_u2081_1545_, v_a_u2082_1546_, v_a_u2083_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg___lam__0(lean_object* v_inst_1549_, lean_object* v_inst_1550_, lean_object* v_a_u2084_1551_, lean_object* v_____do__lift_1552_){
_start:
{
lean_object* v___x_1553_; 
v___x_1553_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1549_, v_inst_1550_, v_____do__lift_1552_, v_a_u2084_1551_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg(lean_object* v_inst_1554_, lean_object* v_inst_1555_, lean_object* v_f_1556_, lean_object* v_a_u2081_1557_, lean_object* v_a_u2082_1558_, lean_object* v_a_u2083_1559_, lean_object* v_a_u2084_1560_){
_start:
{
lean_object* v_toBind_1561_; lean_object* v___f_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v_toBind_1561_ = lean_ctor_get(v_inst_1555_, 1);
lean_inc(v_toBind_1561_);
lean_inc_ref(v_inst_1555_);
lean_inc_ref(v_inst_1554_);
v___f_1562_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1562_, 0, v_inst_1554_);
lean_closure_set(v___f_1562_, 1, v_inst_1555_);
lean_closure_set(v___f_1562_, 2, v_a_u2084_1560_);
v___x_1563_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg(v_inst_1554_, v_inst_1555_, v_f_1556_, v_a_u2081_1557_, v_a_u2082_1558_, v_a_u2083_1559_);
v___x_1564_ = lean_apply_4(v_toBind_1561_, lean_box(0), lean_box(0), v___x_1563_, v___f_1562_);
return v___x_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084(lean_object* v_m_1565_, lean_object* v_inst_1566_, lean_object* v_inst_1567_, lean_object* v_f_1568_, lean_object* v_a_u2081_1569_, lean_object* v_a_u2082_1570_, lean_object* v_a_u2083_1571_, lean_object* v_a_u2084_1572_){
_start:
{
lean_object* v___x_1573_; 
v___x_1573_ = l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg(v_inst_1566_, v_inst_1567_, v_f_1568_, v_a_u2081_1569_, v_a_u2082_1570_, v_a_u2083_1571_, v_a_u2084_1572_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg___lam__0(lean_object* v_inst_1574_, lean_object* v_inst_1575_, lean_object* v_a_u2085_1576_, lean_object* v_____do__lift_1577_){
_start:
{
lean_object* v___x_1578_; 
v___x_1578_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1574_, v_inst_1575_, v_____do__lift_1577_, v_a_u2085_1576_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg(lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_f_1581_, lean_object* v_a_u2081_1582_, lean_object* v_a_u2082_1583_, lean_object* v_a_u2083_1584_, lean_object* v_a_u2084_1585_, lean_object* v_a_u2085_1586_){
_start:
{
lean_object* v_toBind_1587_; lean_object* v___f_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v_toBind_1587_ = lean_ctor_get(v_inst_1580_, 1);
lean_inc(v_toBind_1587_);
lean_inc_ref(v_inst_1580_);
lean_inc_ref(v_inst_1579_);
v___f_1588_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1588_, 0, v_inst_1579_);
lean_closure_set(v___f_1588_, 1, v_inst_1580_);
lean_closure_set(v___f_1588_, 2, v_a_u2085_1586_);
v___x_1589_ = l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg(v_inst_1579_, v_inst_1580_, v_f_1581_, v_a_u2081_1582_, v_a_u2082_1583_, v_a_u2083_1584_, v_a_u2084_1585_);
v___x_1590_ = lean_apply_4(v_toBind_1587_, lean_box(0), lean_box(0), v___x_1589_, v___f_1588_);
return v___x_1590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085(lean_object* v_m_1591_, lean_object* v_inst_1592_, lean_object* v_inst_1593_, lean_object* v_f_1594_, lean_object* v_a_u2081_1595_, lean_object* v_a_u2082_1596_, lean_object* v_a_u2083_1597_, lean_object* v_a_u2084_1598_, lean_object* v_a_u2085_1599_){
_start:
{
lean_object* v___x_1600_; 
v___x_1600_ = l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg(v_inst_1592_, v_inst_1593_, v_f_1594_, v_a_u2081_1595_, v_a_u2082_1596_, v_a_u2083_1597_, v_a_u2084_1598_, v_a_u2085_1599_);
return v___x_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg___lam__0(lean_object* v_inst_1601_, lean_object* v_inst_1602_, lean_object* v_a_u2086_1603_, lean_object* v_____do__lift_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1601_, v_inst_1602_, v_____do__lift_1604_, v_a_u2086_1603_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg(lean_object* v_inst_1606_, lean_object* v_inst_1607_, lean_object* v_f_1608_, lean_object* v_a_u2081_1609_, lean_object* v_a_u2082_1610_, lean_object* v_a_u2083_1611_, lean_object* v_a_u2084_1612_, lean_object* v_a_u2085_1613_, lean_object* v_a_u2086_1614_){
_start:
{
lean_object* v_toBind_1615_; lean_object* v___f_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v_toBind_1615_ = lean_ctor_get(v_inst_1607_, 1);
lean_inc(v_toBind_1615_);
lean_inc_ref(v_inst_1607_);
lean_inc_ref(v_inst_1606_);
v___f_1616_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1616_, 0, v_inst_1606_);
lean_closure_set(v___f_1616_, 1, v_inst_1607_);
lean_closure_set(v___f_1616_, 2, v_a_u2086_1614_);
v___x_1617_ = l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg(v_inst_1606_, v_inst_1607_, v_f_1608_, v_a_u2081_1609_, v_a_u2082_1610_, v_a_u2083_1611_, v_a_u2084_1612_, v_a_u2085_1613_);
v___x_1618_ = lean_apply_4(v_toBind_1615_, lean_box(0), lean_box(0), v___x_1617_, v___f_1616_);
return v___x_1618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086(lean_object* v_m_1619_, lean_object* v_inst_1620_, lean_object* v_inst_1621_, lean_object* v_f_1622_, lean_object* v_a_u2081_1623_, lean_object* v_a_u2082_1624_, lean_object* v_a_u2083_1625_, lean_object* v_a_u2084_1626_, lean_object* v_a_u2085_1627_, lean_object* v_a_u2086_1628_){
_start:
{
lean_object* v___x_1629_; 
v___x_1629_ = l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg(v_inst_1620_, v_inst_1621_, v_f_1622_, v_a_u2081_1623_, v_a_u2082_1624_, v_a_u2083_1625_, v_a_u2084_1626_, v_a_u2085_1627_, v_a_u2086_1628_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg___lam__0(lean_object* v_inst_1630_, lean_object* v_inst_1631_, lean_object* v_a_u2087_1632_, lean_object* v_____do__lift_1633_){
_start:
{
lean_object* v___x_1634_; 
v___x_1634_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1630_, v_inst_1631_, v_____do__lift_1633_, v_a_u2087_1632_);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg(lean_object* v_inst_1635_, lean_object* v_inst_1636_, lean_object* v_f_1637_, lean_object* v_a_u2081_1638_, lean_object* v_a_u2082_1639_, lean_object* v_a_u2083_1640_, lean_object* v_a_u2084_1641_, lean_object* v_a_u2085_1642_, lean_object* v_a_u2086_1643_, lean_object* v_a_u2087_1644_){
_start:
{
lean_object* v_toBind_1645_; lean_object* v___f_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
v_toBind_1645_ = lean_ctor_get(v_inst_1636_, 1);
lean_inc(v_toBind_1645_);
lean_inc_ref(v_inst_1636_);
lean_inc_ref(v_inst_1635_);
v___f_1646_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1646_, 0, v_inst_1635_);
lean_closure_set(v___f_1646_, 1, v_inst_1636_);
lean_closure_set(v___f_1646_, 2, v_a_u2087_1644_);
v___x_1647_ = l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg(v_inst_1635_, v_inst_1636_, v_f_1637_, v_a_u2081_1638_, v_a_u2082_1639_, v_a_u2083_1640_, v_a_u2084_1641_, v_a_u2085_1642_, v_a_u2086_1643_);
v___x_1648_ = lean_apply_4(v_toBind_1645_, lean_box(0), lean_box(0), v___x_1647_, v___f_1646_);
return v___x_1648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087(lean_object* v_m_1649_, lean_object* v_inst_1650_, lean_object* v_inst_1651_, lean_object* v_f_1652_, lean_object* v_a_u2081_1653_, lean_object* v_a_u2082_1654_, lean_object* v_a_u2083_1655_, lean_object* v_a_u2084_1656_, lean_object* v_a_u2085_1657_, lean_object* v_a_u2086_1658_, lean_object* v_a_u2087_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg(v_inst_1650_, v_inst_1651_, v_f_1652_, v_a_u2081_1653_, v_a_u2082_1654_, v_a_u2083_1655_, v_a_u2084_1656_, v_a_u2085_1657_, v_a_u2086_1658_, v_a_u2087_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg___lam__0(lean_object* v_inst_1661_, lean_object* v_inst_1662_, lean_object* v_a_u2088_1663_, lean_object* v_____do__lift_1664_){
_start:
{
lean_object* v___x_1665_; 
v___x_1665_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1661_, v_inst_1662_, v_____do__lift_1664_, v_a_u2088_1663_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg(lean_object* v_inst_1666_, lean_object* v_inst_1667_, lean_object* v_f_1668_, lean_object* v_a_u2081_1669_, lean_object* v_a_u2082_1670_, lean_object* v_a_u2083_1671_, lean_object* v_a_u2084_1672_, lean_object* v_a_u2085_1673_, lean_object* v_a_u2086_1674_, lean_object* v_a_u2087_1675_, lean_object* v_a_u2088_1676_){
_start:
{
lean_object* v_toBind_1677_; lean_object* v___f_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v_toBind_1677_ = lean_ctor_get(v_inst_1667_, 1);
lean_inc(v_toBind_1677_);
lean_inc_ref(v_inst_1667_);
lean_inc_ref(v_inst_1666_);
v___f_1678_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1678_, 0, v_inst_1666_);
lean_closure_set(v___f_1678_, 1, v_inst_1667_);
lean_closure_set(v___f_1678_, 2, v_a_u2088_1676_);
v___x_1679_ = l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg(v_inst_1666_, v_inst_1667_, v_f_1668_, v_a_u2081_1669_, v_a_u2082_1670_, v_a_u2083_1671_, v_a_u2084_1672_, v_a_u2085_1673_, v_a_u2086_1674_, v_a_u2087_1675_);
v___x_1680_ = lean_apply_4(v_toBind_1677_, lean_box(0), lean_box(0), v___x_1679_, v___f_1678_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088(lean_object* v_m_1681_, lean_object* v_inst_1682_, lean_object* v_inst_1683_, lean_object* v_f_1684_, lean_object* v_a_u2081_1685_, lean_object* v_a_u2082_1686_, lean_object* v_a_u2083_1687_, lean_object* v_a_u2084_1688_, lean_object* v_a_u2085_1689_, lean_object* v_a_u2086_1690_, lean_object* v_a_u2087_1691_, lean_object* v_a_u2088_1692_){
_start:
{
lean_object* v___x_1693_; 
v___x_1693_ = l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg(v_inst_1682_, v_inst_1683_, v_f_1684_, v_a_u2081_1685_, v_a_u2082_1686_, v_a_u2083_1687_, v_a_u2084_1688_, v_a_u2085_1689_, v_a_u2086_1690_, v_a_u2087_1691_, v_a_u2088_1692_);
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg___lam__0(lean_object* v_inst_1694_, lean_object* v_inst_1695_, lean_object* v_a_u2089_1696_, lean_object* v_____do__lift_1697_){
_start:
{
lean_object* v___x_1698_; 
v___x_1698_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1694_, v_inst_1695_, v_____do__lift_1697_, v_a_u2089_1696_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg(lean_object* v_inst_1699_, lean_object* v_inst_1700_, lean_object* v_f_1701_, lean_object* v_a_u2081_1702_, lean_object* v_a_u2082_1703_, lean_object* v_a_u2083_1704_, lean_object* v_a_u2084_1705_, lean_object* v_a_u2085_1706_, lean_object* v_a_u2086_1707_, lean_object* v_a_u2087_1708_, lean_object* v_a_u2088_1709_, lean_object* v_a_u2089_1710_){
_start:
{
lean_object* v_toBind_1711_; lean_object* v___f_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v_toBind_1711_ = lean_ctor_get(v_inst_1700_, 1);
lean_inc(v_toBind_1711_);
lean_inc_ref(v_inst_1700_);
lean_inc_ref(v_inst_1699_);
v___f_1712_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1712_, 0, v_inst_1699_);
lean_closure_set(v___f_1712_, 1, v_inst_1700_);
lean_closure_set(v___f_1712_, 2, v_a_u2089_1710_);
v___x_1713_ = l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg(v_inst_1699_, v_inst_1700_, v_f_1701_, v_a_u2081_1702_, v_a_u2082_1703_, v_a_u2083_1704_, v_a_u2084_1705_, v_a_u2085_1706_, v_a_u2086_1707_, v_a_u2087_1708_, v_a_u2088_1709_);
v___x_1714_ = lean_apply_4(v_toBind_1711_, lean_box(0), lean_box(0), v___x_1713_, v___f_1712_);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089(lean_object* v_m_1715_, lean_object* v_inst_1716_, lean_object* v_inst_1717_, lean_object* v_f_1718_, lean_object* v_a_u2081_1719_, lean_object* v_a_u2082_1720_, lean_object* v_a_u2083_1721_, lean_object* v_a_u2084_1722_, lean_object* v_a_u2085_1723_, lean_object* v_a_u2086_1724_, lean_object* v_a_u2087_1725_, lean_object* v_a_u2088_1726_, lean_object* v_a_u2089_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg(v_inst_1716_, v_inst_1717_, v_f_1718_, v_a_u2081_1719_, v_a_u2082_1720_, v_a_u2083_1721_, v_a_u2084_1722_, v_a_u2085_1723_, v_a_u2086_1724_, v_a_u2087_1725_, v_a_u2088_1726_, v_a_u2089_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg___lam__0(lean_object* v_inst_1729_, lean_object* v_inst_1730_, lean_object* v_a_u2081_u2080_1731_, lean_object* v_____do__lift_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1729_, v_inst_1730_, v_____do__lift_1732_, v_a_u2081_u2080_1731_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg(lean_object* v_inst_1734_, lean_object* v_inst_1735_, lean_object* v_f_1736_, lean_object* v_a_u2081_1737_, lean_object* v_a_u2082_1738_, lean_object* v_a_u2083_1739_, lean_object* v_a_u2084_1740_, lean_object* v_a_u2085_1741_, lean_object* v_a_u2086_1742_, lean_object* v_a_u2087_1743_, lean_object* v_a_u2088_1744_, lean_object* v_a_u2089_1745_, lean_object* v_a_u2081_u2080_1746_){
_start:
{
lean_object* v_toBind_1747_; lean_object* v___f_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
v_toBind_1747_ = lean_ctor_get(v_inst_1735_, 1);
lean_inc(v_toBind_1747_);
lean_inc_ref(v_inst_1735_);
lean_inc_ref(v_inst_1734_);
v___f_1748_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1748_, 0, v_inst_1734_);
lean_closure_set(v___f_1748_, 1, v_inst_1735_);
lean_closure_set(v___f_1748_, 2, v_a_u2081_u2080_1746_);
v___x_1749_ = l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg(v_inst_1734_, v_inst_1735_, v_f_1736_, v_a_u2081_1737_, v_a_u2082_1738_, v_a_u2083_1739_, v_a_u2084_1740_, v_a_u2085_1741_, v_a_u2086_1742_, v_a_u2087_1743_, v_a_u2088_1744_, v_a_u2089_1745_);
v___x_1750_ = lean_apply_4(v_toBind_1747_, lean_box(0), lean_box(0), v___x_1749_, v___f_1748_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080(lean_object* v_m_1751_, lean_object* v_inst_1752_, lean_object* v_inst_1753_, lean_object* v_f_1754_, lean_object* v_a_u2081_1755_, lean_object* v_a_u2082_1756_, lean_object* v_a_u2083_1757_, lean_object* v_a_u2084_1758_, lean_object* v_a_u2085_1759_, lean_object* v_a_u2086_1760_, lean_object* v_a_u2087_1761_, lean_object* v_a_u2088_1762_, lean_object* v_a_u2089_1763_, lean_object* v_a_u2081_u2080_1764_){
_start:
{
lean_object* v___x_1765_; 
v___x_1765_ = l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg(v_inst_1752_, v_inst_1753_, v_f_1754_, v_a_u2081_1755_, v_a_u2082_1756_, v_a_u2083_1757_, v_a_u2084_1758_, v_a_u2085_1759_, v_a_u2086_1760_, v_a_u2087_1761_, v_a_u2088_1762_, v_a_u2089_1763_, v_a_u2081_u2080_1764_);
return v___x_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg___lam__0(lean_object* v_inst_1766_, lean_object* v_inst_1767_, lean_object* v_a_u2081_u2081_1768_, lean_object* v_____do__lift_1769_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1766_, v_inst_1767_, v_____do__lift_1769_, v_a_u2081_u2081_1768_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg(lean_object* v_inst_1771_, lean_object* v_inst_1772_, lean_object* v_f_1773_, lean_object* v_a_u2081_1774_, lean_object* v_a_u2082_1775_, lean_object* v_a_u2083_1776_, lean_object* v_a_u2084_1777_, lean_object* v_a_u2085_1778_, lean_object* v_a_u2086_1779_, lean_object* v_a_u2087_1780_, lean_object* v_a_u2088_1781_, lean_object* v_a_u2089_1782_, lean_object* v_a_u2081_u2080_1783_, lean_object* v_a_u2081_u2081_1784_){
_start:
{
lean_object* v_toBind_1785_; lean_object* v___f_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v_toBind_1785_ = lean_ctor_get(v_inst_1772_, 1);
lean_inc(v_toBind_1785_);
lean_inc_ref(v_inst_1772_);
lean_inc_ref(v_inst_1771_);
v___f_1786_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1786_, 0, v_inst_1771_);
lean_closure_set(v___f_1786_, 1, v_inst_1772_);
lean_closure_set(v___f_1786_, 2, v_a_u2081_u2081_1784_);
v___x_1787_ = l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg(v_inst_1771_, v_inst_1772_, v_f_1773_, v_a_u2081_1774_, v_a_u2082_1775_, v_a_u2083_1776_, v_a_u2084_1777_, v_a_u2085_1778_, v_a_u2086_1779_, v_a_u2087_1780_, v_a_u2088_1781_, v_a_u2089_1782_, v_a_u2081_u2080_1783_);
v___x_1788_ = lean_apply_4(v_toBind_1785_, lean_box(0), lean_box(0), v___x_1787_, v___f_1786_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081(lean_object* v_m_1789_, lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_f_1792_, lean_object* v_a_u2081_1793_, lean_object* v_a_u2082_1794_, lean_object* v_a_u2083_1795_, lean_object* v_a_u2084_1796_, lean_object* v_a_u2085_1797_, lean_object* v_a_u2086_1798_, lean_object* v_a_u2087_1799_, lean_object* v_a_u2088_1800_, lean_object* v_a_u2089_1801_, lean_object* v_a_u2081_u2080_1802_, lean_object* v_a_u2081_u2081_1803_){
_start:
{
lean_object* v___x_1804_; 
v___x_1804_ = l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg(v_inst_1790_, v_inst_1791_, v_f_1792_, v_a_u2081_1793_, v_a_u2082_1794_, v_a_u2083_1795_, v_a_u2084_1796_, v_a_u2085_1797_, v_a_u2086_1798_, v_a_u2087_1799_, v_a_u2088_1800_, v_a_u2089_1801_, v_a_u2081_u2080_1802_, v_a_u2081_u2081_1803_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0___boxed(lean_object* v_i_1805_, lean_object* v_inst_1806_, lean_object* v_inst_1807_, lean_object* v_args_1808_, lean_object* v_endIdx_1809_, lean_object* v_____do__lift_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0(v_i_1805_, v_inst_1806_, v_inst_1807_, v_args_1808_, v_endIdx_1809_, v_____do__lift_1810_);
lean_dec(v_i_1805_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(lean_object* v_inst_1812_, lean_object* v_inst_1813_, lean_object* v_args_1814_, lean_object* v_endIdx_1815_, lean_object* v_b_1816_, lean_object* v_i_1817_){
_start:
{
lean_object* v_toApplicative_1818_; lean_object* v_toBind_1819_; lean_object* v_toPure_1820_; uint8_t v___x_1821_; 
v_toApplicative_1818_ = lean_ctor_get(v_inst_1813_, 0);
v_toBind_1819_ = lean_ctor_get(v_inst_1813_, 1);
lean_inc(v_toBind_1819_);
v_toPure_1820_ = lean_ctor_get(v_toApplicative_1818_, 1);
v___x_1821_ = lean_nat_dec_le(v_endIdx_1815_, v_i_1817_);
if (v___x_1821_ == 0)
{
lean_object* v___f_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; 
lean_inc_ref(v_args_1814_);
lean_inc_ref(v_inst_1813_);
lean_inc_ref(v_inst_1812_);
lean_inc(v_i_1817_);
v___f_1822_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1822_, 0, v_i_1817_);
lean_closure_set(v___f_1822_, 1, v_inst_1812_);
lean_closure_set(v___f_1822_, 2, v_inst_1813_);
lean_closure_set(v___f_1822_, 3, v_args_1814_);
lean_closure_set(v___f_1822_, 4, v_endIdx_1815_);
v___x_1823_ = l_Lean_instInhabitedExpr;
v___x_1824_ = lean_array_get(v___x_1823_, v_args_1814_, v_i_1817_);
lean_dec(v_i_1817_);
lean_dec_ref(v_args_1814_);
v___x_1825_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1812_, v_inst_1813_, v_b_1816_, v___x_1824_);
v___x_1826_ = lean_apply_4(v_toBind_1819_, lean_box(0), lean_box(0), v___x_1825_, v___f_1822_);
return v___x_1826_;
}
else
{
lean_object* v___x_1827_; 
lean_inc(v_toPure_1820_);
lean_dec(v_toBind_1819_);
lean_dec(v_i_1817_);
lean_dec(v_endIdx_1815_);
lean_dec_ref(v_args_1814_);
lean_dec_ref(v_inst_1813_);
lean_dec_ref(v_inst_1812_);
v___x_1827_ = lean_apply_2(v_toPure_1820_, lean_box(0), v_b_1816_);
return v___x_1827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0(lean_object* v_i_1828_, lean_object* v_inst_1829_, lean_object* v_inst_1830_, lean_object* v_args_1831_, lean_object* v_endIdx_1832_, lean_object* v_____do__lift_1833_){
_start:
{
lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1834_ = lean_unsigned_to_nat(1u);
v___x_1835_ = lean_nat_add(v_i_1828_, v___x_1834_);
v___x_1836_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1829_, v_inst_1830_, v_args_1831_, v_endIdx_1832_, v_____do__lift_1833_, v___x_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go(lean_object* v_m_1837_, lean_object* v_inst_1838_, lean_object* v_inst_1839_, lean_object* v_args_1840_, lean_object* v_endIdx_1841_, lean_object* v_b_1842_, lean_object* v_i_1843_){
_start:
{
lean_object* v___x_1844_; 
v___x_1844_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1838_, v_inst_1839_, v_args_1840_, v_endIdx_1841_, v_b_1842_, v_i_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRangeS___redArg(lean_object* v_inst_1845_, lean_object* v_inst_1846_, lean_object* v_f_1847_, lean_object* v_beginIdx_1848_, lean_object* v_endIdx_1849_, lean_object* v_args_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1845_, v_inst_1846_, v_args_1850_, v_endIdx_1849_, v_f_1847_, v_beginIdx_1848_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRangeS(lean_object* v_m_1852_, lean_object* v_inst_1853_, lean_object* v_inst_1854_, lean_object* v_f_1855_, lean_object* v_beginIdx_1856_, lean_object* v_endIdx_1857_, lean_object* v_args_1858_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1853_, v_inst_1854_, v_args_1858_, v_endIdx_1857_, v_f_1855_, v_beginIdx_1856_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___redArg(lean_object* v_inst_1860_, lean_object* v_inst_1861_, lean_object* v_f_1862_, lean_object* v_args_1863_){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1864_ = lean_unsigned_to_nat(0u);
v___x_1865_ = lean_array_get_size(v_args_1863_);
v___x_1866_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1860_, v_inst_1861_, v_args_1863_, v___x_1865_, v_f_1862_, v___x_1864_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS(lean_object* v_m_1867_, lean_object* v_inst_1868_, lean_object* v_inst_1869_, lean_object* v_f_1870_, lean_object* v_args_1871_){
_start:
{
lean_object* v___x_1872_; 
v___x_1872_ = l_Lean_Meta_Sym_Internal_mkAppNS___redArg(v_inst_1868_, v_inst_1869_, v_f_1870_, v_args_1871_);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0___boxed(lean_object* v_inst_1873_, lean_object* v_inst_1874_, lean_object* v_revArgs_1875_, lean_object* v_start_1876_, lean_object* v_i_1877_, lean_object* v_____do__lift_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0(v_inst_1873_, v_inst_1874_, v_revArgs_1875_, v_start_1876_, v_i_1877_, v_____do__lift_1878_);
lean_dec(v_i_1877_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(lean_object* v_inst_1880_, lean_object* v_inst_1881_, lean_object* v_revArgs_1882_, lean_object* v_start_1883_, lean_object* v_b_1884_, lean_object* v_i_1885_){
_start:
{
lean_object* v_toApplicative_1886_; lean_object* v_toBind_1887_; lean_object* v_toPure_1888_; uint8_t v___x_1889_; 
v_toApplicative_1886_ = lean_ctor_get(v_inst_1881_, 0);
v_toBind_1887_ = lean_ctor_get(v_inst_1881_, 1);
lean_inc(v_toBind_1887_);
v_toPure_1888_ = lean_ctor_get(v_toApplicative_1886_, 1);
v___x_1889_ = lean_nat_dec_le(v_i_1885_, v_start_1883_);
if (v___x_1889_ == 0)
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v_i_1892_; lean_object* v___f_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1890_ = l_Lean_instInhabitedExpr;
v___x_1891_ = lean_unsigned_to_nat(1u);
v_i_1892_ = lean_nat_sub(v_i_1885_, v___x_1891_);
lean_inc(v_i_1892_);
lean_inc_ref(v_revArgs_1882_);
lean_inc_ref(v_inst_1881_);
lean_inc_ref(v_inst_1880_);
v___f_1893_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1893_, 0, v_inst_1880_);
lean_closure_set(v___f_1893_, 1, v_inst_1881_);
lean_closure_set(v___f_1893_, 2, v_revArgs_1882_);
lean_closure_set(v___f_1893_, 3, v_start_1883_);
lean_closure_set(v___f_1893_, 4, v_i_1892_);
v___x_1894_ = lean_array_get(v___x_1890_, v_revArgs_1882_, v_i_1892_);
lean_dec(v_i_1892_);
lean_dec_ref(v_revArgs_1882_);
v___x_1895_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1880_, v_inst_1881_, v_b_1884_, v___x_1894_);
v___x_1896_ = lean_apply_4(v_toBind_1887_, lean_box(0), lean_box(0), v___x_1895_, v___f_1893_);
return v___x_1896_;
}
else
{
lean_object* v___x_1897_; 
lean_inc(v_toPure_1888_);
lean_dec(v_toBind_1887_);
lean_dec(v_start_1883_);
lean_dec_ref(v_revArgs_1882_);
lean_dec_ref(v_inst_1881_);
lean_dec_ref(v_inst_1880_);
v___x_1897_ = lean_apply_2(v_toPure_1888_, lean_box(0), v_b_1884_);
return v___x_1897_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0(lean_object* v_inst_1898_, lean_object* v_inst_1899_, lean_object* v_revArgs_1900_, lean_object* v_start_1901_, lean_object* v_i_1902_, lean_object* v_____do__lift_1903_){
_start:
{
lean_object* v___x_1904_; 
v___x_1904_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1898_, v_inst_1899_, v_revArgs_1900_, v_start_1901_, v_____do__lift_1903_, v_i_1902_);
return v___x_1904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___boxed(lean_object* v_inst_1905_, lean_object* v_inst_1906_, lean_object* v_revArgs_1907_, lean_object* v_start_1908_, lean_object* v_b_1909_, lean_object* v_i_1910_){
_start:
{
lean_object* v_res_1911_; 
v_res_1911_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1905_, v_inst_1906_, v_revArgs_1907_, v_start_1908_, v_b_1909_, v_i_1910_);
lean_dec(v_i_1910_);
return v_res_1911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go(lean_object* v_m_1912_, lean_object* v_inst_1913_, lean_object* v_inst_1914_, lean_object* v_revArgs_1915_, lean_object* v_start_1916_, lean_object* v_b_1917_, lean_object* v_i_1918_){
_start:
{
lean_object* v___x_1919_; 
v___x_1919_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1913_, v_inst_1914_, v_revArgs_1915_, v_start_1916_, v_b_1917_, v_i_1918_);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___boxed(lean_object* v_m_1920_, lean_object* v_inst_1921_, lean_object* v_inst_1922_, lean_object* v_revArgs_1923_, lean_object* v_start_1924_, lean_object* v_b_1925_, lean_object* v_i_1926_){
_start:
{
lean_object* v_res_1927_; 
v_res_1927_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go(v_m_1920_, v_inst_1921_, v_inst_1922_, v_revArgs_1923_, v_start_1924_, v_b_1925_, v_i_1926_);
lean_dec(v_i_1926_);
return v_res_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg(lean_object* v_inst_1928_, lean_object* v_inst_1929_, lean_object* v_f_1930_, lean_object* v_beginIdx_1931_, lean_object* v_endIdx_1932_, lean_object* v_revArgs_1933_){
_start:
{
lean_object* v___x_1934_; 
v___x_1934_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1928_, v_inst_1929_, v_revArgs_1933_, v_beginIdx_1931_, v_f_1930_, v_endIdx_1932_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg___boxed(lean_object* v_inst_1935_, lean_object* v_inst_1936_, lean_object* v_f_1937_, lean_object* v_beginIdx_1938_, lean_object* v_endIdx_1939_, lean_object* v_revArgs_1940_){
_start:
{
lean_object* v_res_1941_; 
v_res_1941_ = l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg(v_inst_1935_, v_inst_1936_, v_f_1937_, v_beginIdx_1938_, v_endIdx_1939_, v_revArgs_1940_);
lean_dec(v_endIdx_1939_);
return v_res_1941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS(lean_object* v_m_1942_, lean_object* v_inst_1943_, lean_object* v_inst_1944_, lean_object* v_f_1945_, lean_object* v_beginIdx_1946_, lean_object* v_endIdx_1947_, lean_object* v_revArgs_1948_){
_start:
{
lean_object* v___x_1949_; 
v___x_1949_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1943_, v_inst_1944_, v_revArgs_1948_, v_beginIdx_1946_, v_f_1945_, v_endIdx_1947_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___boxed(lean_object* v_m_1950_, lean_object* v_inst_1951_, lean_object* v_inst_1952_, lean_object* v_f_1953_, lean_object* v_beginIdx_1954_, lean_object* v_endIdx_1955_, lean_object* v_revArgs_1956_){
_start:
{
lean_object* v_res_1957_; 
v_res_1957_ = l_Lean_Meta_Sym_Internal_mkAppRevRangeS(v_m_1950_, v_inst_1951_, v_inst_1952_, v_f_1953_, v_beginIdx_1954_, v_endIdx_1955_, v_revArgs_1956_);
lean_dec(v_endIdx_1955_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS___redArg(lean_object* v_inst_1958_, lean_object* v_inst_1959_, lean_object* v_f_1960_, lean_object* v_revArgs_1961_){
_start:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1962_ = lean_unsigned_to_nat(0u);
v___x_1963_ = lean_array_get_size(v_revArgs_1961_);
v___x_1964_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1958_, v_inst_1959_, v_revArgs_1961_, v___x_1962_, v_f_1960_, v___x_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS(lean_object* v_m_1965_, lean_object* v_inst_1966_, lean_object* v_inst_1967_, lean_object* v_f_1968_, lean_object* v_revArgs_1969_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = l_Lean_Meta_Sym_Internal_mkAppRevS___redArg(v_inst_1966_, v_inst_1967_, v_f_1968_, v_revArgs_1969_);
return v___x_1970_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy = _init_l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy();
lean_mark_persistent(l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy);
l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM = _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM();
lean_mark_persistent(l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
}
#ifdef __cplusplus
}
#endif
