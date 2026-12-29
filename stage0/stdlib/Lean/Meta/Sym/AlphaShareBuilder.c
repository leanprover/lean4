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
lean_object* l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Meta.Sym.Internal.Sym.assertShared"};
static const lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "assertion violation: isSameExpr prev.expr e\n\n"};
static const lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object* v_e_242_, lean_object* v_a_243_){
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
lean_object* v___x_254_; 
lean_dec_ref(v_e_242_);
v___x_254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_254_, 0, v___x_250_);
return v___x_254_;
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
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = lean_st_ref_put(v_a_243_, v___x_276_);
v___x_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_278_, 0, v_e_242_);
return v___x_278_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___redArg___boxed(lean_object* v_e_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v_e_281_, v_a_282_);
lean_dec(v_a_282_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1(lean_object* v_e_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v_e_285_, v_a_287_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_share1___boxed(lean_object* v_e_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_){
_start:
{
lean_object* v_res_302_; 
v_res_302_ = l_Lean_Meta_Sym_Internal_Sym_share1(v_e_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_);
lean_dec(v_a_300_);
lean_dec_ref(v_a_299_);
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
lean_dec(v_a_296_);
lean_dec_ref(v_a_295_);
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0(lean_object* v_00_u03b2_303_, lean_object* v_x_304_, size_t v_x_305_, lean_object* v_x_306_, lean_object* v_x_307_){
_start:
{
lean_object* v___x_308_; 
v___x_308_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_x_304_, v_x_305_, v_x_306_, v_x_307_);
return v___x_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___boxed(lean_object* v_00_u03b2_309_, lean_object* v_x_310_, lean_object* v_x_311_, lean_object* v_x_312_, lean_object* v_x_313_){
_start:
{
size_t v_x_2136__boxed_314_; lean_object* v_res_315_; 
v_x_2136__boxed_314_ = lean_unbox_usize(v_x_311_);
lean_dec(v_x_311_);
v_res_315_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0(v_00_u03b2_309_, v_x_310_, v_x_2136__boxed_314_, v_x_312_, v_x_313_);
lean_dec_ref(v_x_313_);
lean_dec_ref(v_x_312_);
lean_dec_ref(v_x_310_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1(lean_object* v_00_u03b2_316_, lean_object* v_x_317_, lean_object* v_x_318_, lean_object* v_x_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1___redArg(v_x_317_, v_x_318_, v_x_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0(lean_object* v_00_u03b2_321_, lean_object* v_keys_322_, lean_object* v_vals_323_, lean_object* v_heq_324_, lean_object* v_k_325_, lean_object* v_miss_326_, size_t v_i_327_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___redArg(v_keys_322_, v_k_325_, v_miss_326_, v_i_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0___boxed(lean_object* v_00_u03b2_329_, lean_object* v_keys_330_, lean_object* v_vals_331_, lean_object* v_heq_332_, lean_object* v_k_333_, lean_object* v_miss_334_, lean_object* v_i_335_){
_start:
{
size_t v_i_boxed_336_; lean_object* v_res_337_; 
v_i_boxed_336_ = lean_unbox_usize(v_i_335_);
lean_dec(v_i_335_);
v_res_337_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0_spec__0(v_00_u03b2_329_, v_keys_330_, v_vals_331_, v_heq_332_, v_k_333_, v_miss_334_, v_i_boxed_336_);
lean_dec_ref(v_miss_334_);
lean_dec_ref(v_k_333_);
lean_dec_ref(v_vals_331_);
lean_dec_ref(v_keys_330_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2(lean_object* v_00_u03b2_338_, lean_object* v_x_339_, size_t v_x_340_, size_t v_x_341_, lean_object* v_x_342_, lean_object* v_x_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___redArg(v_x_339_, v_x_340_, v_x_341_, v_x_342_, v_x_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_345_, lean_object* v_x_346_, lean_object* v_x_347_, lean_object* v_x_348_, lean_object* v_x_349_, lean_object* v_x_350_){
_start:
{
size_t v_x_2160__boxed_351_; size_t v_x_2161__boxed_352_; lean_object* v_res_353_; 
v_x_2160__boxed_351_ = lean_unbox_usize(v_x_347_);
lean_dec(v_x_347_);
v_x_2161__boxed_352_ = lean_unbox_usize(v_x_348_);
lean_dec(v_x_348_);
v_res_353_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2(v_00_u03b2_345_, v_x_346_, v_x_2160__boxed_351_, v_x_2161__boxed_352_, v_x_349_, v_x_350_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_354_, lean_object* v_n_355_, lean_object* v_k_356_, lean_object* v_v_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3___redArg(v_n_355_, v_k_356_, v_v_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_359_, size_t v_depth_360_, lean_object* v_keys_361_, lean_object* v_vals_362_, lean_object* v_heq_363_, lean_object* v_i_364_, lean_object* v_entries_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___redArg(v_depth_360_, v_keys_361_, v_vals_362_, v_i_364_, v_entries_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_367_, lean_object* v_depth_368_, lean_object* v_keys_369_, lean_object* v_vals_370_, lean_object* v_heq_371_, lean_object* v_i_372_, lean_object* v_entries_373_){
_start:
{
size_t v_depth_boxed_374_; lean_object* v_res_375_; 
v_depth_boxed_374_ = lean_unbox_usize(v_depth_368_);
lean_dec(v_depth_368_);
v_res_375_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__4(v_00_u03b2_367_, v_depth_boxed_374_, v_keys_369_, v_vals_370_, v_heq_371_, v_i_372_, v_entries_373_);
lean_dec_ref(v_vals_370_);
lean_dec_ref(v_keys_369_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_376_, lean_object* v_x_377_, lean_object* v_x_378_, lean_object* v_x_379_, lean_object* v_x_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1_spec__2_spec__3_spec__4___redArg(v_x_377_, v_x_378_, v_x_379_, v_x_380_);
return v___x_381_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0(void){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(lean_object* v_msg_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v___x_391_; lean_object* v___x_569__overap_392_; lean_object* v___x_393_; 
v___x_391_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0);
v___x_569__overap_392_ = lean_panic_fn_borrowed(v___x_391_, v_msg_383_);
lean_inc(v___y_389_);
lean_inc_ref(v___y_388_);
lean_inc(v___y_387_);
lean_inc_ref(v___y_386_);
lean_inc(v___y_385_);
lean_inc_ref(v___y_384_);
v___x_393_ = lean_apply_7(v___x_569__overap_392_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, lean_box(0));
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___boxed(lean_object* v_msg_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(v_msg_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
return v_res_402_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3(void){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_406_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__2));
v___x_407_ = lean_unsigned_to_nat(2u);
v___x_408_ = lean_unsigned_to_nat(42u);
v___x_409_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__1));
v___x_410_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_411_ = l_mkPanicMessageWithDecl(v___x_410_, v___x_409_, v___x_408_, v___x_407_, v___x_406_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object* v_e_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v___x_420_; lean_object* v_share_421_; lean_object* v___x_422_; uint64_t v___x_423_; size_t v___x_424_; lean_object* v___x_425_; size_t v___x_426_; size_t v___x_427_; uint8_t v___x_428_; 
v___x_420_ = lean_st_ref_get(v_a_414_);
v_share_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc_ref(v_share_421_);
lean_dec(v___x_420_);
v___x_422_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy;
v___x_423_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_412_);
v___x_424_ = lean_uint64_to_usize(v___x_423_);
v___x_425_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_share_421_, v___x_424_, v_e_412_, v___x_422_);
lean_dec_ref(v_share_421_);
v___x_426_ = lean_ptr_addr(v___x_425_);
lean_dec_ref(v___x_425_);
v___x_427_ = lean_ptr_addr(v_e_412_);
v___x_428_ = lean_usize_dec_eq(v___x_426_, v___x_427_);
if (v___x_428_ == 0)
{
lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_429_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3, &l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3_once, _init_l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__3);
v___x_430_ = l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0(v___x_429_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_);
return v___x_430_;
}
else
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = lean_box(0);
v___x_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Sym_assertShared___boxed(lean_object* v_e_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_e_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_);
lean_dec(v_a_439_);
lean_dec_ref(v_a_438_);
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec(v_a_435_);
lean_dec_ref(v_a_434_);
lean_dec_ref(v_e_433_);
return v_res_441_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2(void){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_452_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__1));
v___x_453_ = lean_unsigned_to_nat(16u);
v___x_454_ = lean_unsigned_to_nat(62u);
v___x_455_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__0));
v___x_456_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_457_ = l_mkPanicMessageWithDecl(v___x_456_, v___x_455_, v___x_454_, v___x_453_, v___x_452_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg(lean_object* v_k_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; uint8_t v_debug_468_; lean_object* v___x_469_; lean_object* v_env_470_; lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_466_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0);
v___x_467_ = lean_st_ref_get(v_a_460_);
v_debug_468_ = lean_ctor_get_uint8(v___x_467_, sizeof(void*)*13);
lean_dec(v___x_467_);
v___x_469_ = lean_st_ref_get(v_a_464_);
v_env_470_ = lean_ctor_get(v___x_469_, 0);
lean_inc_ref(v_env_470_);
lean_dec(v___x_469_);
v___x_471_ = lean_box(v_debug_468_);
v___x_472_ = lean_apply_1(v_k_458_, v___x_471_);
v___x_473_ = 0;
v___x_474_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_474_, 0, v_env_470_);
lean_ctor_set_uint8(v___x_474_, sizeof(void*)*1, v___x_473_);
lean_ctor_set_uint8(v___x_474_, sizeof(void*)*1 + 1, v___x_473_);
v___x_475_ = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_472_, v___x_474_, v_a_460_);
if (lean_ptr_tag(v___x_475_) == 0)
{
lean_object* v_a_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_487_; 
v_a_476_ = lean_ctor_get(v___x_475_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_475_);
if (v_isSharedCheck_487_ == 0)
{
v___x_478_ = v___x_475_;
v_isShared_479_ = v_isSharedCheck_487_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_a_476_);
lean_dec(v___x_475_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_487_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
if (lean_obj_tag(v_a_476_) == 0)
{
lean_object* v___x_480_; lean_object* v___x_1015__overap_481_; lean_object* v___x_482_; 
lean_dec_ref_known(v_a_476_, 1);
lean_del_object(v___x_478_);
v___x_480_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2, &l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2_once, _init_l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2);
v___x_1015__overap_481_ = l_panic___redArg(v___x_466_, v___x_480_);
lean_inc(v_a_464_);
lean_inc_ref(v_a_463_);
lean_inc(v_a_462_);
lean_inc_ref(v_a_461_);
lean_inc(v_a_460_);
lean_inc_ref(v_a_459_);
v___x_482_ = lean_apply_7(v___x_1015__overap_481_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, lean_box(0));
return v___x_482_;
}
else
{
lean_object* v_a_483_; lean_object* v___x_485_; 
v_a_483_ = lean_ctor_get(v_a_476_, 0);
lean_inc(v_a_483_);
lean_dec_ref_known(v_a_476_, 1);
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 0, v_a_483_);
v___x_485_ = v___x_478_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v_a_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
}
else
{
lean_object* v_a_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_495_; 
v_a_488_ = lean_ctor_get(v___x_475_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_475_);
if (v_isSharedCheck_495_ == 0)
{
v___x_490_ = v___x_475_;
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_a_488_);
lean_dec(v___x_475_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_493_; 
if (v_isShared_491_ == 0)
{
v___x_493_ = v___x_490_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_a_488_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___boxed(lean_object* v_k_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l_Lean_Meta_Sym_Internal_liftBuilderM___redArg(v_k_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
lean_dec(v_a_500_);
lean_dec_ref(v_a_499_);
lean_dec(v_a_498_);
lean_dec_ref(v_a_497_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM(lean_object* v_00_u03b1_505_, lean_object* v_k_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_){
_start:
{
lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v_debug_516_; lean_object* v___x_517_; lean_object* v_env_518_; lean_object* v___x_519_; lean_object* v___x_520_; uint8_t v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_514_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Sym_assertShared_spec__0___closed__0);
v___x_515_ = lean_st_ref_get(v_a_508_);
v_debug_516_ = lean_ctor_get_uint8(v___x_515_, sizeof(void*)*13);
lean_dec(v___x_515_);
v___x_517_ = lean_st_ref_get(v_a_512_);
v_env_518_ = lean_ctor_get(v___x_517_, 0);
lean_inc_ref(v_env_518_);
lean_dec(v___x_517_);
v___x_519_ = lean_box(v_debug_516_);
v___x_520_ = lean_apply_1(v_k_506_, v___x_519_);
v___x_521_ = 0;
v___x_522_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_522_, 0, v_env_518_);
lean_ctor_set_uint8(v___x_522_, sizeof(void*)*1, v___x_521_);
lean_ctor_set_uint8(v___x_522_, sizeof(void*)*1 + 1, v___x_521_);
v___x_523_ = l_Lean_Meta_Sym_runShareCommonM___redArg(v___x_520_, v___x_522_, v_a_508_);
if (lean_ptr_tag(v___x_523_) == 0)
{
lean_object* v_a_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_535_; 
v_a_524_ = lean_ctor_get(v___x_523_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v___x_523_);
if (v_isSharedCheck_535_ == 0)
{
v___x_526_ = v___x_523_;
v_isShared_527_ = v_isSharedCheck_535_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_a_524_);
lean_dec(v___x_523_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_535_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
if (lean_obj_tag(v_a_524_) == 0)
{
lean_object* v___x_528_; lean_object* v___x_1038__overap_529_; lean_object* v___x_530_; 
lean_dec_ref_known(v_a_524_, 1);
lean_del_object(v___x_526_);
v___x_528_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2, &l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2_once, _init_l_Lean_Meta_Sym_Internal_liftBuilderM___redArg___closed__2);
v___x_1038__overap_529_ = l_panic___redArg(v___x_514_, v___x_528_);
lean_inc(v_a_512_);
lean_inc_ref(v_a_511_);
lean_inc(v_a_510_);
lean_inc_ref(v_a_509_);
lean_inc(v_a_508_);
lean_inc_ref(v_a_507_);
v___x_530_ = lean_apply_7(v___x_1038__overap_529_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_, lean_box(0));
return v___x_530_;
}
else
{
lean_object* v_a_531_; lean_object* v___x_533_; 
v_a_531_ = lean_ctor_get(v_a_524_, 0);
lean_inc(v_a_531_);
lean_dec_ref_known(v_a_524_, 1);
if (v_isShared_527_ == 0)
{
lean_ctor_set(v___x_526_, 0, v_a_531_);
v___x_533_ = v___x_526_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v_a_531_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
}
}
else
{
lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_543_; 
v_a_536_ = lean_ctor_get(v___x_523_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_523_);
if (v_isSharedCheck_543_ == 0)
{
v___x_538_ = v___x_523_;
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_dec(v___x_523_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
if (v_isShared_539_ == 0)
{
v___x_541_ = v___x_538_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_a_536_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_liftBuilderM___boxed(lean_object* v_00_u03b1_544_, lean_object* v_k_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Meta_Sym_Internal_liftBuilderM(v_00_u03b1_544_, v_k_545_, v_a_546_, v_a_547_, v_a_548_, v_a_549_, v_a_550_, v_a_551_);
lean_dec(v_a_551_);
lean_dec_ref(v_a_550_);
lean_dec(v_a_549_);
lean_dec_ref(v_a_548_);
lean_dec(v_a_547_);
lean_dec_ref(v_a_546_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object* v_e_554_, lean_object* v_a_555_){
_start:
{
lean_object* v___x_556_; uint64_t v___x_557_; size_t v___x_558_; lean_object* v___x_559_; size_t v___x_560_; size_t v___x_561_; uint8_t v___x_562_; 
v___x_556_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_dummy;
v___x_557_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_554_);
v___x_558_ = lean_uint64_to_usize(v___x_557_);
v___x_559_ = l_Lean_PersistentHashMap_findKeyDAux___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__0___redArg(v_a_555_, v___x_558_, v_e_554_, v___x_556_);
v___x_560_ = lean_ptr_addr(v___x_559_);
v___x_561_ = lean_ptr_addr(v___x_556_);
v___x_562_ = lean_usize_dec_eq(v___x_560_, v___x_561_);
if (v___x_562_ == 0)
{
lean_object* v___x_563_; 
lean_dec_ref(v_e_554_);
v___x_563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_563_, 0, v___x_559_);
lean_ctor_set(v___x_563_, 1, v_a_555_);
return v___x_563_;
}
else
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
lean_dec_ref(v___x_559_);
v___x_564_ = lean_box(0);
lean_inc_ref(v_e_554_);
v___x_565_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Internal_Sym_share1_spec__1___redArg(v_a_555_, v_e_554_, v___x_564_);
v___x_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_566_, 0, v_e_554_);
lean_ctor_set(v___x_566_, 1, v___x_565_);
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1(lean_object* v_e_567_, uint8_t v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v_e_567_, v_a_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___boxed(lean_object* v_e_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_){
_start:
{
uint8_t v_a_boxed_576_; lean_object* v_res_577_; 
v_a_boxed_576_ = lean_unbox(v_a_573_);
v_res_577_ = l_Lean_Meta_Sym_Internal_Builder_share1(v_e_572_, v_a_boxed_576_, v_a_574_, v_a_575_);
lean_dec_ref(v_a_574_);
return v_res_577_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0(void){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_Std_HashMap_instInhabited___redArg();
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1(lean_object* v_msg_579_, uint8_t v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
lean_object* v___x_583_; lean_object* v___f_584_; lean_object* v___f_585_; lean_object* v___f_586_; lean_object* v___x_310__overap_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_583_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0, &l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___closed__0);
v___f_584_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_584_, 0, v___x_583_);
v___f_585_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_585_, 0, v___f_584_);
v___f_586_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_586_, 0, v___f_585_);
v___x_310__overap_587_ = lean_panic_fn_borrowed(v___f_586_, v_msg_579_);
lean_dec_ref(v___f_586_);
v___x_588_ = lean_box(v___y_580_);
lean_inc_ref(v___y_581_);
v___x_589_ = lean_apply_3(v___x_310__overap_587_, v___x_588_, v___y_581_, v___y_582_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1___boxed(lean_object* v_msg_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
uint8_t v___y_441__boxed_594_; lean_object* v_res_595_; 
v___y_441__boxed_594_ = lean_unbox(v___y_591_);
v_res_595_ = l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1(v_msg_590_, v___y_441__boxed_594_, v___y_592_, v___y_593_);
lean_dec_ref(v___y_592_);
return v_res_595_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_596_, lean_object* v_k_597_, uint8_t v_miss_598_, size_t v_i_599_){
_start:
{
size_t v___x_600_; uint8_t v___x_601_; 
v___x_600_ = lean_array_size(v_keys_596_);
v___x_601_ = lean_usize_dec_lt(v_i_599_, v___x_600_);
if (v___x_601_ == 0)
{
return v_miss_598_;
}
else
{
lean_object* v_key_602_; uint8_t v___x_603_; 
v_key_602_ = lean_array_uget_borrowed(v_keys_596_, v_i_599_);
v___x_603_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_597_, v_key_602_);
if (v___x_603_ == 0)
{
size_t v___x_604_; size_t v___x_605_; 
v___x_604_ = ((size_t)1ULL);
v___x_605_ = lean_usize_add(v_i_599_, v___x_604_);
v_i_599_ = v___x_605_;
goto _start;
}
else
{
return v___x_603_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_607_, lean_object* v_k_608_, lean_object* v_miss_609_, lean_object* v_i_610_){
_start:
{
uint8_t v_miss_boxed_611_; size_t v_i_boxed_612_; uint8_t v_res_613_; lean_object* v_r_614_; 
v_miss_boxed_611_ = lean_unbox(v_miss_609_);
v_i_boxed_612_ = lean_unbox_usize(v_i_610_);
lean_dec(v_i_610_);
v_res_613_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(v_keys_607_, v_k_608_, v_miss_boxed_611_, v_i_boxed_612_);
lean_dec_ref(v_k_608_);
lean_dec_ref(v_keys_607_);
v_r_614_ = lean_box(v_res_613_);
return v_r_614_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(lean_object* v_x_615_, size_t v_x_616_, lean_object* v_x_617_){
_start:
{
if (lean_ptr_tag(v_x_615_) == 0)
{
lean_object* v_es_618_; lean_object* v___x_619_; size_t v___x_620_; size_t v___x_621_; lean_object* v_j_622_; lean_object* v___x_623_; 
v_es_618_ = lean_ctor_get(v_x_615_, 0);
v___x_619_ = lean_box(2);
v___x_620_ = ((size_t)31ULL);
v___x_621_ = lean_usize_land(v_x_616_, v___x_620_);
v_j_622_ = lean_usize_to_nat(v___x_621_);
v___x_623_ = lean_array_get_borrowed(v___x_619_, v_es_618_, v_j_622_);
lean_dec(v_j_622_);
switch(lean_obj_tag(v___x_623_))
{
case 0:
{
lean_object* v_key_624_; uint8_t v___x_625_; 
v_key_624_ = lean_ctor_get(v___x_623_, 0);
v___x_625_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_617_, v_key_624_);
return v___x_625_;
}
case 1:
{
lean_object* v_node_626_; size_t v___x_627_; size_t v___x_628_; 
v_node_626_ = lean_ctor_get(v___x_623_, 0);
v___x_627_ = ((size_t)5ULL);
v___x_628_ = lean_usize_shift_right(v_x_616_, v___x_627_);
v_x_615_ = v_node_626_;
v_x_616_ = v___x_628_;
goto _start;
}
case 2:
{
uint8_t v___x_630_; 
v___x_630_ = 0;
return v___x_630_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_631_; uint8_t v___x_632_; size_t v_i_633_; uint8_t v___x_634_; 
v_ks_631_ = lean_ctor_get(v_x_615_, 0);
v___x_632_ = 0;
v_i_633_ = ((size_t)0ULL);
v___x_634_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(v_ks_631_, v_x_617_, v___x_632_, v_i_633_);
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg___boxed(lean_object* v_x_635_, lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
size_t v_x_476__boxed_638_; uint8_t v_res_639_; lean_object* v_r_640_; 
v_x_476__boxed_638_ = lean_unbox_usize(v_x_636_);
lean_dec(v_x_636_);
v_res_639_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(v_x_635_, v_x_476__boxed_638_, v_x_637_);
lean_dec_ref(v_x_637_);
lean_dec_ref(v_x_635_);
v_r_640_ = lean_box(v_res_639_);
return v_r_640_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(lean_object* v_x_641_, lean_object* v_x_642_){
_start:
{
uint64_t v___x_643_; size_t v___x_644_; uint8_t v___x_645_; 
v___x_643_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_642_);
v___x_644_ = lean_uint64_to_usize(v___x_643_);
v___x_645_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(v_x_641_, v___x_644_, v_x_642_);
return v___x_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg___boxed(lean_object* v_x_646_, lean_object* v_x_647_){
_start:
{
uint8_t v_res_648_; lean_object* v_r_649_; 
v_res_648_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(v_x_646_, v_x_647_);
lean_dec_ref(v_x_647_);
lean_dec_ref(v_x_646_);
v_r_649_ = lean_box(v_res_648_);
return v_r_649_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2(void){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_652_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__1));
v___x_653_ = lean_unsigned_to_nat(2u);
v___x_654_ = lean_unsigned_to_nat(74u);
v___x_655_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__0));
v___x_656_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_657_ = l_mkPanicMessageWithDecl(v___x_656_, v___x_655_, v___x_654_, v___x_653_, v___x_652_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object* v_e_658_, uint8_t v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_){
_start:
{
uint8_t v___x_662_; 
v___x_662_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(v_a_661_, v_e_658_);
if (v___x_662_ == 0)
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2, &l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2_once, _init_l_Lean_Meta_Sym_Internal_Builder_assertShared___closed__2);
v___x_664_ = l_panic___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__1(v___x_663_, v_a_659_, v_a_660_, v_a_661_);
return v___x_664_;
}
else
{
lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_665_ = lean_box(0);
v___x_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_665_);
lean_ctor_set(v___x_666_, 1, v_a_661_);
return v___x_666_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared___boxed(lean_object* v_e_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
uint8_t v_a_boxed_671_; lean_object* v_res_672_; 
v_a_boxed_671_ = lean_unbox(v_a_668_);
v_res_672_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_667_, v_a_boxed_671_, v_a_669_, v_a_670_);
lean_dec_ref(v_a_669_);
lean_dec_ref(v_e_667_);
return v_res_672_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0(lean_object* v_00_u03b2_673_, lean_object* v_x_674_, lean_object* v_x_675_){
_start:
{
uint8_t v___x_676_; 
v___x_676_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___redArg(v_x_674_, v_x_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0___boxed(lean_object* v_00_u03b2_677_, lean_object* v_x_678_, lean_object* v_x_679_){
_start:
{
uint8_t v_res_680_; lean_object* v_r_681_; 
v_res_680_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0(v_00_u03b2_677_, v_x_678_, v_x_679_);
lean_dec_ref(v_x_679_);
lean_dec_ref(v_x_678_);
v_r_681_ = lean_box(v_res_680_);
return v_r_681_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0(lean_object* v_00_u03b2_682_, lean_object* v_x_683_, size_t v_x_684_, lean_object* v_x_685_){
_start:
{
uint8_t v___x_686_; 
v___x_686_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___redArg(v_x_683_, v_x_684_, v_x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0___boxed(lean_object* v_00_u03b2_687_, lean_object* v_x_688_, lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
size_t v_x_575__boxed_691_; uint8_t v_res_692_; lean_object* v_r_693_; 
v_x_575__boxed_691_ = lean_unbox_usize(v_x_689_);
lean_dec(v_x_689_);
v_res_692_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0(v_00_u03b2_687_, v_x_688_, v_x_575__boxed_691_, v_x_690_);
lean_dec_ref(v_x_690_);
lean_dec_ref(v_x_688_);
v_r_693_ = lean_box(v_res_692_);
return v_r_693_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_694_, lean_object* v_keys_695_, lean_object* v_vals_696_, lean_object* v_heq_697_, lean_object* v_k_698_, uint8_t v_miss_699_, size_t v_i_700_){
_start:
{
uint8_t v___x_701_; 
v___x_701_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___redArg(v_keys_695_, v_k_698_, v_miss_699_, v_i_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_702_, lean_object* v_keys_703_, lean_object* v_vals_704_, lean_object* v_heq_705_, lean_object* v_k_706_, lean_object* v_miss_707_, lean_object* v_i_708_){
_start:
{
uint8_t v_miss_boxed_709_; size_t v_i_boxed_710_; uint8_t v_res_711_; lean_object* v_r_712_; 
v_miss_boxed_709_ = lean_unbox(v_miss_707_);
v_i_boxed_710_ = lean_unbox_usize(v_i_708_);
lean_dec(v_i_708_);
v_res_711_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Sym_Internal_Builder_assertShared_spec__0_spec__0_spec__2(v_00_u03b2_702_, v_keys_703_, v_vals_704_, v_heq_705_, v_k_706_, v_miss_boxed_709_, v_i_boxed_710_);
lean_dec_ref(v_k_706_);
lean_dec_ref(v_vals_704_);
lean_dec_ref(v_keys_703_);
v_r_712_ = lean_box(v_res_711_);
return v_r_712_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10(void){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__9));
v___x_733_ = l_ReaderT_instMonad___redArg(v___x_732_);
return v___x_733_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13(void){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10, &l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10_once, _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__10);
v___x_737_ = lean_alloc_closure((void*)(l_ReaderT_read___boxed), 4, 3);
lean_closure_set(v___x_737_, 0, lean_box(0));
lean_closure_set(v___x_737_, 1, lean_box(0));
lean_closure_set(v___x_737_, 2, v___x_736_);
return v___x_737_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
v___x_738_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13, &l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13_once, _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__13);
v___x_739_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__12));
v___x_740_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__11));
v___x_741_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_741_, 0, v___x_740_);
lean_ctor_set(v___x_741_, 1, v___x_739_);
lean_ctor_set(v___x_741_, 2, v___x_738_);
return v___x_741_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM(void){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = lean_obj_once(&l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14, &l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14_once, _init_l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM___closed__14);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLitS___redArg(lean_object* v_inst_743_, lean_object* v_l_744_){
_start:
{
lean_object* v_share1_745_; lean_object* v___x_746_; lean_object* v___x_747_; 
v_share1_745_ = lean_ctor_get(v_inst_743_, 0);
lean_inc(v_share1_745_);
lean_dec_ref(v_inst_743_);
v___x_746_ = l_Lean_Expr_lit___override(v_l_744_);
v___x_747_ = lean_apply_1(v_share1_745_, v___x_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLitS(lean_object* v_m_748_, lean_object* v_inst_749_, lean_object* v_l_750_){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_Lean_Meta_Sym_Internal_mkLitS___redArg(v_inst_749_, v_l_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS___redArg(lean_object* v_inst_752_, lean_object* v_declName_753_, lean_object* v_us_754_){
_start:
{
lean_object* v_share1_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v_share1_755_ = lean_ctor_get(v_inst_752_, 0);
lean_inc(v_share1_755_);
lean_dec_ref(v_inst_752_);
v___x_756_ = l_Lean_Expr_const___override(v_declName_753_, v_us_754_);
v___x_757_ = lean_apply_1(v_share1_755_, v___x_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkConstS(lean_object* v_m_758_, lean_object* v_inst_759_, lean_object* v_declName_760_, lean_object* v_us_761_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l_Lean_Meta_Sym_Internal_mkConstS___redArg(v_inst_759_, v_declName_760_, v_us_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___redArg(lean_object* v_inst_763_, lean_object* v_idx_764_){
_start:
{
lean_object* v_share1_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v_share1_765_ = lean_ctor_get(v_inst_763_, 0);
lean_inc(v_share1_765_);
lean_dec_ref(v_inst_763_);
v___x_766_ = l_Lean_Expr_bvar___override(v_idx_764_);
v___x_767_ = lean_apply_1(v_share1_765_, v___x_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS(lean_object* v_m_768_, lean_object* v_inst_769_, lean_object* v_idx_770_){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = l_Lean_Meta_Sym_Internal_mkBVarS___redArg(v_inst_769_, v_idx_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS___redArg(lean_object* v_inst_772_, lean_object* v_u_773_){
_start:
{
lean_object* v_share1_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
v_share1_774_ = lean_ctor_get(v_inst_772_, 0);
lean_inc(v_share1_774_);
lean_dec_ref(v_inst_772_);
v___x_775_ = l_Lean_Expr_sort___override(v_u_773_);
v___x_776_ = lean_apply_1(v_share1_774_, v___x_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkSortS(lean_object* v_m_777_, lean_object* v_inst_778_, lean_object* v_u_779_){
_start:
{
lean_object* v___x_780_; 
v___x_780_ = l_Lean_Meta_Sym_Internal_mkSortS___redArg(v_inst_778_, v_u_779_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___redArg(lean_object* v_inst_781_, lean_object* v_fvarId_782_){
_start:
{
lean_object* v_share1_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v_share1_783_ = lean_ctor_get(v_inst_781_, 0);
lean_inc(v_share1_783_);
lean_dec_ref(v_inst_781_);
v___x_784_ = l_Lean_Expr_fvar___override(v_fvarId_782_);
v___x_785_ = lean_apply_1(v_share1_783_, v___x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS(lean_object* v_m_786_, lean_object* v_inst_787_, lean_object* v_fvarId_788_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = l_Lean_Meta_Sym_Internal_mkFVarS___redArg(v_inst_787_, v_fvarId_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMVarS___redArg(lean_object* v_inst_790_, lean_object* v_mvarId_791_){
_start:
{
lean_object* v_share1_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v_share1_792_ = lean_ctor_get(v_inst_790_, 0);
lean_inc(v_share1_792_);
lean_dec_ref(v_inst_790_);
v___x_793_ = l_Lean_Expr_mvar___override(v_mvarId_791_);
v___x_794_ = lean_apply_1(v_share1_792_, v___x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMVarS(lean_object* v_m_795_, lean_object* v_inst_796_, lean_object* v_mvarId_797_){
_start:
{
lean_object* v___x_798_; 
v___x_798_ = l_Lean_Meta_Sym_Internal_mkMVarS___redArg(v_inst_796_, v_mvarId_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__0(lean_object* v_d_799_, lean_object* v_e_800_, lean_object* v_share1_801_, lean_object* v_____r_802_){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = l_Lean_Expr_mdata___override(v_d_799_, v_e_800_);
v___x_804_ = lean_apply_1(v_share1_801_, v___x_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1(lean_object* v___f_805_, lean_object* v_____r_806_){
_start:
{
lean_object* v___x_807_; 
v___x_807_ = lean_apply_1(v___f_805_, v_____r_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2(lean_object* v___f_808_, lean_object* v_assertShared_809_, lean_object* v_e_810_, lean_object* v_toBind_811_, lean_object* v___f_812_, uint8_t v_____do__lift_813_){
_start:
{
if (v_____do__lift_813_ == 0)
{
lean_object* v___x_814_; lean_object* v___x_815_; 
lean_dec(v___f_812_);
lean_dec(v_toBind_811_);
lean_dec_ref(v_e_810_);
lean_dec(v_assertShared_809_);
v___x_814_ = lean_box(0);
v___x_815_ = lean_apply_1(v___f_808_, v___x_814_);
return v___x_815_;
}
else
{
lean_object* v___x_816_; lean_object* v___x_817_; 
lean_dec(v___f_808_);
v___x_816_ = lean_apply_1(v_assertShared_809_, v_e_810_);
v___x_817_ = lean_apply_4(v_toBind_811_, lean_box(0), lean_box(0), v___x_816_, v___f_812_);
return v___x_817_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2___boxed(lean_object* v___f_818_, lean_object* v_assertShared_819_, lean_object* v_e_820_, lean_object* v_toBind_821_, lean_object* v___f_822_, lean_object* v_____do__lift_823_){
_start:
{
uint8_t v_____do__lift_63__boxed_824_; lean_object* v_res_825_; 
v_____do__lift_63__boxed_824_ = lean_unbox(v_____do__lift_823_);
v_res_825_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2(v___f_818_, v_assertShared_819_, v_e_820_, v_toBind_821_, v___f_822_, v_____do__lift_63__boxed_824_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___redArg(lean_object* v_inst_826_, lean_object* v_inst_827_, lean_object* v_d_828_, lean_object* v_e_829_){
_start:
{
lean_object* v_toBind_830_; lean_object* v_share1_831_; lean_object* v_assertShared_832_; lean_object* v_isDebugEnabled_833_; lean_object* v___f_834_; lean_object* v___f_835_; lean_object* v___f_836_; lean_object* v___x_837_; 
v_toBind_830_ = lean_ctor_get(v_inst_827_, 1);
lean_inc_n(v_toBind_830_, 2);
lean_dec_ref(v_inst_827_);
v_share1_831_ = lean_ctor_get(v_inst_826_, 0);
lean_inc(v_share1_831_);
v_assertShared_832_ = lean_ctor_get(v_inst_826_, 1);
lean_inc(v_assertShared_832_);
v_isDebugEnabled_833_ = lean_ctor_get(v_inst_826_, 2);
lean_inc(v_isDebugEnabled_833_);
lean_dec_ref(v_inst_826_);
lean_inc_ref(v_e_829_);
v___f_834_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__0), 4, 3);
lean_closure_set(v___f_834_, 0, v_d_828_);
lean_closure_set(v___f_834_, 1, v_e_829_);
lean_closure_set(v___f_834_, 2, v_share1_831_);
lean_inc_ref(v___f_834_);
v___f_835_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_835_, 0, v___f_834_);
v___f_836_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_836_, 0, v___f_834_);
lean_closure_set(v___f_836_, 1, v_assertShared_832_);
lean_closure_set(v___f_836_, 2, v_e_829_);
lean_closure_set(v___f_836_, 3, v_toBind_830_);
lean_closure_set(v___f_836_, 4, v___f_835_);
v___x_837_ = lean_apply_4(v_toBind_830_, lean_box(0), lean_box(0), v_isDebugEnabled_833_, v___f_836_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS(lean_object* v_m_838_, lean_object* v_inst_839_, lean_object* v_inst_840_, lean_object* v_d_841_, lean_object* v_e_842_){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg(v_inst_839_, v_inst_840_, v_d_841_, v_e_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__0(lean_object* v_structName_844_, lean_object* v_idx_845_, lean_object* v_struct_846_, lean_object* v_share1_847_, lean_object* v_____r_848_){
_start:
{
lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_849_ = l_Lean_Expr_proj___override(v_structName_844_, v_idx_845_, v_struct_846_);
v___x_850_ = lean_apply_1(v_share1_847_, v___x_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2(lean_object* v___f_851_, lean_object* v_assertShared_852_, lean_object* v_struct_853_, lean_object* v_toBind_854_, lean_object* v___f_855_, uint8_t v_____do__lift_856_){
_start:
{
if (v_____do__lift_856_ == 0)
{
lean_object* v___x_857_; lean_object* v___x_858_; 
lean_dec(v___f_855_);
lean_dec(v_toBind_854_);
lean_dec_ref(v_struct_853_);
lean_dec(v_assertShared_852_);
v___x_857_ = lean_box(0);
v___x_858_ = lean_apply_1(v___f_851_, v___x_857_);
return v___x_858_;
}
else
{
lean_object* v___x_859_; lean_object* v___x_860_; 
lean_dec(v___f_851_);
v___x_859_ = lean_apply_1(v_assertShared_852_, v_struct_853_);
v___x_860_ = lean_apply_4(v_toBind_854_, lean_box(0), lean_box(0), v___x_859_, v___f_855_);
return v___x_860_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2___boxed(lean_object* v___f_861_, lean_object* v_assertShared_862_, lean_object* v_struct_863_, lean_object* v_toBind_864_, lean_object* v___f_865_, lean_object* v_____do__lift_866_){
_start:
{
uint8_t v_____do__lift_57__boxed_867_; lean_object* v_res_868_; 
v_____do__lift_57__boxed_867_ = lean_unbox(v_____do__lift_866_);
v_res_868_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2(v___f_861_, v_assertShared_862_, v_struct_863_, v_toBind_864_, v___f_865_, v_____do__lift_57__boxed_867_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___redArg(lean_object* v_inst_869_, lean_object* v_inst_870_, lean_object* v_structName_871_, lean_object* v_idx_872_, lean_object* v_struct_873_){
_start:
{
lean_object* v_toBind_874_; lean_object* v_share1_875_; lean_object* v_assertShared_876_; lean_object* v_isDebugEnabled_877_; lean_object* v___f_878_; lean_object* v___f_879_; lean_object* v___f_880_; lean_object* v___x_881_; 
v_toBind_874_ = lean_ctor_get(v_inst_870_, 1);
lean_inc_n(v_toBind_874_, 2);
lean_dec_ref(v_inst_870_);
v_share1_875_ = lean_ctor_get(v_inst_869_, 0);
lean_inc(v_share1_875_);
v_assertShared_876_ = lean_ctor_get(v_inst_869_, 1);
lean_inc(v_assertShared_876_);
v_isDebugEnabled_877_ = lean_ctor_get(v_inst_869_, 2);
lean_inc(v_isDebugEnabled_877_);
lean_dec_ref(v_inst_869_);
lean_inc_ref(v_struct_873_);
v___f_878_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__0), 5, 4);
lean_closure_set(v___f_878_, 0, v_structName_871_);
lean_closure_set(v___f_878_, 1, v_idx_872_);
lean_closure_set(v___f_878_, 2, v_struct_873_);
lean_closure_set(v___f_878_, 3, v_share1_875_);
lean_inc_ref(v___f_878_);
v___f_879_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_879_, 0, v___f_878_);
v___f_880_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkProjS___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_880_, 0, v___f_878_);
lean_closure_set(v___f_880_, 1, v_assertShared_876_);
lean_closure_set(v___f_880_, 2, v_struct_873_);
lean_closure_set(v___f_880_, 3, v_toBind_874_);
lean_closure_set(v___f_880_, 4, v___f_879_);
v___x_881_ = lean_apply_4(v_toBind_874_, lean_box(0), lean_box(0), v_isDebugEnabled_877_, v___f_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS(lean_object* v_m_882_, lean_object* v_inst_883_, lean_object* v_inst_884_, lean_object* v_structName_885_, lean_object* v_idx_886_, lean_object* v_struct_887_){
_start:
{
lean_object* v___x_888_; 
v___x_888_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg(v_inst_883_, v_inst_884_, v_structName_885_, v_idx_886_, v_struct_887_);
return v___x_888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__0(lean_object* v_f_889_, lean_object* v_a_890_, lean_object* v_share1_891_, lean_object* v_____r_892_){
_start:
{
lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_893_ = l_Lean_Expr_app___override(v_f_889_, v_a_890_);
v___x_894_ = lean_apply_1(v_share1_891_, v___x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__2(lean_object* v_assertShared_895_, lean_object* v_a_896_, lean_object* v_toBind_897_, lean_object* v___f_898_, lean_object* v_____r_899_){
_start:
{
lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_900_ = lean_apply_1(v_assertShared_895_, v_a_896_);
v___x_901_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_900_, v___f_898_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1(lean_object* v___f_902_, lean_object* v_assertShared_903_, lean_object* v_a_904_, lean_object* v_toBind_905_, lean_object* v___f_906_, lean_object* v_f_907_, uint8_t v_____do__lift_908_){
_start:
{
if (v_____do__lift_908_ == 0)
{
lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec_ref(v_f_907_);
lean_dec(v___f_906_);
lean_dec(v_toBind_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_assertShared_903_);
v___x_909_ = lean_box(0);
v___x_910_ = lean_apply_1(v___f_902_, v___x_909_);
return v___x_910_;
}
else
{
lean_object* v___f_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
lean_dec(v___f_902_);
lean_inc(v_toBind_905_);
lean_inc(v_assertShared_903_);
v___f_911_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__2), 5, 4);
lean_closure_set(v___f_911_, 0, v_assertShared_903_);
lean_closure_set(v___f_911_, 1, v_a_904_);
lean_closure_set(v___f_911_, 2, v_toBind_905_);
lean_closure_set(v___f_911_, 3, v___f_906_);
v___x_912_ = lean_apply_1(v_assertShared_903_, v_f_907_);
v___x_913_ = lean_apply_4(v_toBind_905_, lean_box(0), lean_box(0), v___x_912_, v___f_911_);
return v___x_913_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1___boxed(lean_object* v___f_914_, lean_object* v_assertShared_915_, lean_object* v_a_916_, lean_object* v_toBind_917_, lean_object* v___f_918_, lean_object* v_f_919_, lean_object* v_____do__lift_920_){
_start:
{
uint8_t v_____do__lift_74__boxed_921_; lean_object* v_res_922_; 
v_____do__lift_74__boxed_921_ = lean_unbox(v_____do__lift_920_);
v_res_922_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1(v___f_914_, v_assertShared_915_, v_a_916_, v_toBind_917_, v___f_918_, v_f_919_, v_____do__lift_74__boxed_921_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___redArg(lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_f_925_, lean_object* v_a_926_){
_start:
{
lean_object* v_toBind_927_; lean_object* v_share1_928_; lean_object* v_assertShared_929_; lean_object* v_isDebugEnabled_930_; lean_object* v___f_931_; lean_object* v___f_932_; lean_object* v___f_933_; lean_object* v___x_934_; 
v_toBind_927_ = lean_ctor_get(v_inst_924_, 1);
lean_inc_n(v_toBind_927_, 2);
lean_dec_ref(v_inst_924_);
v_share1_928_ = lean_ctor_get(v_inst_923_, 0);
lean_inc(v_share1_928_);
v_assertShared_929_ = lean_ctor_get(v_inst_923_, 1);
lean_inc(v_assertShared_929_);
v_isDebugEnabled_930_ = lean_ctor_get(v_inst_923_, 2);
lean_inc(v_isDebugEnabled_930_);
lean_dec_ref(v_inst_923_);
lean_inc_ref(v_a_926_);
lean_inc_ref(v_f_925_);
v___f_931_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__0), 4, 3);
lean_closure_set(v___f_931_, 0, v_f_925_);
lean_closure_set(v___f_931_, 1, v_a_926_);
lean_closure_set(v___f_931_, 2, v_share1_928_);
lean_inc_ref(v___f_931_);
v___f_932_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_932_, 0, v___f_931_);
v___f_933_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_933_, 0, v___f_931_);
lean_closure_set(v___f_933_, 1, v_assertShared_929_);
lean_closure_set(v___f_933_, 2, v_a_926_);
lean_closure_set(v___f_933_, 3, v_toBind_927_);
lean_closure_set(v___f_933_, 4, v___f_932_);
lean_closure_set(v___f_933_, 5, v_f_925_);
v___x_934_ = lean_apply_4(v_toBind_927_, lean_box(0), lean_box(0), v_isDebugEnabled_930_, v___f_933_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS(lean_object* v_m_935_, lean_object* v_inst_936_, lean_object* v_inst_937_, lean_object* v_f_938_, lean_object* v_a_939_){
_start:
{
lean_object* v___x_940_; 
v___x_940_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_936_, v_inst_937_, v_f_938_, v_a_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0(lean_object* v_x_941_, lean_object* v_t_942_, lean_object* v_b_943_, uint8_t v_bi_944_, lean_object* v_share1_945_, lean_object* v_____r_946_){
_start:
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = l_Lean_Expr_lam___override(v_x_941_, v_t_942_, v_b_943_, v_bi_944_);
v___x_948_ = lean_apply_1(v_share1_945_, v___x_947_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0___boxed(lean_object* v_x_949_, lean_object* v_t_950_, lean_object* v_b_951_, lean_object* v_bi_952_, lean_object* v_share1_953_, lean_object* v_____r_954_){
_start:
{
uint8_t v_bi_boxed_955_; lean_object* v_res_956_; 
v_bi_boxed_955_ = lean_unbox(v_bi_952_);
v_res_956_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0(v_x_949_, v_t_950_, v_b_951_, v_bi_boxed_955_, v_share1_953_, v_____r_954_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2(lean_object* v_assertShared_957_, lean_object* v_b_958_, lean_object* v_toBind_959_, lean_object* v___f_960_, lean_object* v_____r_961_){
_start:
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_apply_1(v_assertShared_957_, v_b_958_);
v___x_963_ = lean_apply_4(v_toBind_959_, lean_box(0), lean_box(0), v___x_962_, v___f_960_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1(lean_object* v___f_964_, lean_object* v_assertShared_965_, lean_object* v_b_966_, lean_object* v_toBind_967_, lean_object* v___f_968_, lean_object* v_t_969_, uint8_t v_____do__lift_970_){
_start:
{
if (v_____do__lift_970_ == 0)
{
lean_object* v___x_971_; lean_object* v___x_972_; 
lean_dec_ref(v_t_969_);
lean_dec(v___f_968_);
lean_dec(v_toBind_967_);
lean_dec_ref(v_b_966_);
lean_dec(v_assertShared_965_);
v___x_971_ = lean_box(0);
v___x_972_ = lean_apply_1(v___f_964_, v___x_971_);
return v___x_972_;
}
else
{
lean_object* v___f_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
lean_dec(v___f_964_);
lean_inc(v_toBind_967_);
lean_inc(v_assertShared_965_);
v___f_973_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2), 5, 4);
lean_closure_set(v___f_973_, 0, v_assertShared_965_);
lean_closure_set(v___f_973_, 1, v_b_966_);
lean_closure_set(v___f_973_, 2, v_toBind_967_);
lean_closure_set(v___f_973_, 3, v___f_968_);
v___x_974_ = lean_apply_1(v_assertShared_965_, v_t_969_);
v___x_975_ = lean_apply_4(v_toBind_967_, lean_box(0), lean_box(0), v___x_974_, v___f_973_);
return v___x_975_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed(lean_object* v___f_976_, lean_object* v_assertShared_977_, lean_object* v_b_978_, lean_object* v_toBind_979_, lean_object* v___f_980_, lean_object* v_t_981_, lean_object* v_____do__lift_982_){
_start:
{
uint8_t v_____do__lift_75__boxed_983_; lean_object* v_res_984_; 
v_____do__lift_75__boxed_983_ = lean_unbox(v_____do__lift_982_);
v_res_984_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1(v___f_976_, v_assertShared_977_, v_b_978_, v_toBind_979_, v___f_980_, v_t_981_, v_____do__lift_75__boxed_983_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(lean_object* v_inst_985_, lean_object* v_inst_986_, lean_object* v_x_987_, uint8_t v_bi_988_, lean_object* v_t_989_, lean_object* v_b_990_){
_start:
{
lean_object* v_toBind_991_; lean_object* v_share1_992_; lean_object* v_assertShared_993_; lean_object* v_isDebugEnabled_994_; lean_object* v___x_995_; lean_object* v___f_996_; lean_object* v___f_997_; lean_object* v___f_998_; lean_object* v___x_999_; 
v_toBind_991_ = lean_ctor_get(v_inst_986_, 1);
lean_inc_n(v_toBind_991_, 2);
lean_dec_ref(v_inst_986_);
v_share1_992_ = lean_ctor_get(v_inst_985_, 0);
lean_inc(v_share1_992_);
v_assertShared_993_ = lean_ctor_get(v_inst_985_, 1);
lean_inc(v_assertShared_993_);
v_isDebugEnabled_994_ = lean_ctor_get(v_inst_985_, 2);
lean_inc(v_isDebugEnabled_994_);
lean_dec_ref(v_inst_985_);
v___x_995_ = lean_box(v_bi_988_);
lean_inc_ref(v_b_990_);
lean_inc_ref(v_t_989_);
v___f_996_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_996_, 0, v_x_987_);
lean_closure_set(v___f_996_, 1, v_t_989_);
lean_closure_set(v___f_996_, 2, v_b_990_);
lean_closure_set(v___f_996_, 3, v___x_995_);
lean_closure_set(v___f_996_, 4, v_share1_992_);
lean_inc_ref(v___f_996_);
v___f_997_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_997_, 0, v___f_996_);
v___f_998_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_998_, 0, v___f_996_);
lean_closure_set(v___f_998_, 1, v_assertShared_993_);
lean_closure_set(v___f_998_, 2, v_b_990_);
lean_closure_set(v___f_998_, 3, v_toBind_991_);
lean_closure_set(v___f_998_, 4, v___f_997_);
lean_closure_set(v___f_998_, 5, v_t_989_);
v___x_999_ = lean_apply_4(v_toBind_991_, lean_box(0), lean_box(0), v_isDebugEnabled_994_, v___f_998_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___boxed(lean_object* v_inst_1000_, lean_object* v_inst_1001_, lean_object* v_x_1002_, lean_object* v_bi_1003_, lean_object* v_t_1004_, lean_object* v_b_1005_){
_start:
{
uint8_t v_bi_boxed_1006_; lean_object* v_res_1007_; 
v_bi_boxed_1006_ = lean_unbox(v_bi_1003_);
v_res_1007_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1000_, v_inst_1001_, v_x_1002_, v_bi_boxed_1006_, v_t_1004_, v_b_1005_);
return v_res_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS(lean_object* v_m_1008_, lean_object* v_inst_1009_, lean_object* v_inst_1010_, lean_object* v_x_1011_, uint8_t v_bi_1012_, lean_object* v_t_1013_, lean_object* v_b_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1009_, v_inst_1010_, v_x_1011_, v_bi_1012_, v_t_1013_, v_b_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___boxed(lean_object* v_m_1016_, lean_object* v_inst_1017_, lean_object* v_inst_1018_, lean_object* v_x_1019_, lean_object* v_bi_1020_, lean_object* v_t_1021_, lean_object* v_b_1022_){
_start:
{
uint8_t v_bi_boxed_1023_; lean_object* v_res_1024_; 
v_bi_boxed_1023_ = lean_unbox(v_bi_1020_);
v_res_1024_ = l_Lean_Meta_Sym_Internal_mkLambdaS(v_m_1016_, v_inst_1017_, v_inst_1018_, v_x_1019_, v_bi_boxed_1023_, v_t_1021_, v_b_1022_);
return v_res_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0(lean_object* v_x_1025_, lean_object* v_t_1026_, lean_object* v_b_1027_, uint8_t v_bi_1028_, lean_object* v_share1_1029_, lean_object* v_____r_1030_){
_start:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = l_Lean_Expr_forallE___override(v_x_1025_, v_t_1026_, v_b_1027_, v_bi_1028_);
v___x_1032_ = lean_apply_1(v_share1_1029_, v___x_1031_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0___boxed(lean_object* v_x_1033_, lean_object* v_t_1034_, lean_object* v_b_1035_, lean_object* v_bi_1036_, lean_object* v_share1_1037_, lean_object* v_____r_1038_){
_start:
{
uint8_t v_bi_boxed_1039_; lean_object* v_res_1040_; 
v_bi_boxed_1039_ = lean_unbox(v_bi_1036_);
v_res_1040_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0(v_x_1033_, v_t_1034_, v_b_1035_, v_bi_boxed_1039_, v_share1_1037_, v_____r_1038_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg(lean_object* v_inst_1041_, lean_object* v_inst_1042_, lean_object* v_x_1043_, uint8_t v_bi_1044_, lean_object* v_t_1045_, lean_object* v_b_1046_){
_start:
{
lean_object* v_toBind_1047_; lean_object* v_share1_1048_; lean_object* v_assertShared_1049_; lean_object* v_isDebugEnabled_1050_; lean_object* v___x_1051_; lean_object* v___f_1052_; lean_object* v___f_1053_; lean_object* v___f_1054_; lean_object* v___x_1055_; 
v_toBind_1047_ = lean_ctor_get(v_inst_1042_, 1);
lean_inc_n(v_toBind_1047_, 2);
lean_dec_ref(v_inst_1042_);
v_share1_1048_ = lean_ctor_get(v_inst_1041_, 0);
lean_inc(v_share1_1048_);
v_assertShared_1049_ = lean_ctor_get(v_inst_1041_, 1);
lean_inc(v_assertShared_1049_);
v_isDebugEnabled_1050_ = lean_ctor_get(v_inst_1041_, 2);
lean_inc(v_isDebugEnabled_1050_);
lean_dec_ref(v_inst_1041_);
v___x_1051_ = lean_box(v_bi_1044_);
lean_inc_ref(v_b_1046_);
lean_inc_ref(v_t_1045_);
v___f_1052_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkForallS___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1052_, 0, v_x_1043_);
lean_closure_set(v___f_1052_, 1, v_t_1045_);
lean_closure_set(v___f_1052_, 2, v_b_1046_);
lean_closure_set(v___f_1052_, 3, v___x_1051_);
lean_closure_set(v___f_1052_, 4, v_share1_1048_);
lean_inc_ref(v___f_1052_);
v___f_1053_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1053_, 0, v___f_1052_);
v___f_1054_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_1054_, 0, v___f_1052_);
lean_closure_set(v___f_1054_, 1, v_assertShared_1049_);
lean_closure_set(v___f_1054_, 2, v_b_1046_);
lean_closure_set(v___f_1054_, 3, v_toBind_1047_);
lean_closure_set(v___f_1054_, 4, v___f_1053_);
lean_closure_set(v___f_1054_, 5, v_t_1045_);
v___x_1055_ = lean_apply_4(v_toBind_1047_, lean_box(0), lean_box(0), v_isDebugEnabled_1050_, v___f_1054_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___redArg___boxed(lean_object* v_inst_1056_, lean_object* v_inst_1057_, lean_object* v_x_1058_, lean_object* v_bi_1059_, lean_object* v_t_1060_, lean_object* v_b_1061_){
_start:
{
uint8_t v_bi_boxed_1062_; lean_object* v_res_1063_; 
v_bi_boxed_1062_ = lean_unbox(v_bi_1059_);
v_res_1063_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1056_, v_inst_1057_, v_x_1058_, v_bi_boxed_1062_, v_t_1060_, v_b_1061_);
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS(lean_object* v_m_1064_, lean_object* v_inst_1065_, lean_object* v_inst_1066_, lean_object* v_x_1067_, uint8_t v_bi_1068_, lean_object* v_t_1069_, lean_object* v_b_1070_){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1065_, v_inst_1066_, v_x_1067_, v_bi_1068_, v_t_1069_, v_b_1070_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___boxed(lean_object* v_m_1072_, lean_object* v_inst_1073_, lean_object* v_inst_1074_, lean_object* v_x_1075_, lean_object* v_bi_1076_, lean_object* v_t_1077_, lean_object* v_b_1078_){
_start:
{
uint8_t v_bi_boxed_1079_; lean_object* v_res_1080_; 
v_bi_boxed_1079_ = lean_unbox(v_bi_1076_);
v_res_1080_ = l_Lean_Meta_Sym_Internal_mkForallS(v_m_1072_, v_inst_1073_, v_inst_1074_, v_x_1075_, v_bi_boxed_1079_, v_t_1077_, v_b_1078_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0(lean_object* v_x_1081_, lean_object* v_t_1082_, lean_object* v_v_1083_, lean_object* v_b_1084_, uint8_t v_nondep_1085_, lean_object* v_share1_1086_, lean_object* v_____r_1087_){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = l_Lean_Expr_letE___override(v_x_1081_, v_t_1082_, v_v_1083_, v_b_1084_, v_nondep_1085_);
v___x_1089_ = lean_apply_1(v_share1_1086_, v___x_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0___boxed(lean_object* v_x_1090_, lean_object* v_t_1091_, lean_object* v_v_1092_, lean_object* v_b_1093_, lean_object* v_nondep_1094_, lean_object* v_share1_1095_, lean_object* v_____r_1096_){
_start:
{
uint8_t v_nondep_boxed_1097_; lean_object* v_res_1098_; 
v_nondep_boxed_1097_ = lean_unbox(v_nondep_1094_);
v_res_1098_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0(v_x_1090_, v_t_1091_, v_v_1092_, v_b_1093_, v_nondep_boxed_1097_, v_share1_1095_, v_____r_1096_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__3(lean_object* v_assertShared_1099_, lean_object* v_v_1100_, lean_object* v_toBind_1101_, lean_object* v___f_1102_, lean_object* v_____r_1103_){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1104_ = lean_apply_1(v_assertShared_1099_, v_v_1100_);
v___x_1105_ = lean_apply_4(v_toBind_1101_, lean_box(0), lean_box(0), v___x_1104_, v___f_1102_);
return v___x_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1(lean_object* v___f_1106_, lean_object* v_assertShared_1107_, lean_object* v_b_1108_, lean_object* v_toBind_1109_, lean_object* v___f_1110_, lean_object* v_v_1111_, lean_object* v_t_1112_, uint8_t v_____do__lift_1113_){
_start:
{
if (v_____do__lift_1113_ == 0)
{
lean_object* v___x_1114_; lean_object* v___x_1115_; 
lean_dec_ref(v_t_1112_);
lean_dec_ref(v_v_1111_);
lean_dec(v___f_1110_);
lean_dec(v_toBind_1109_);
lean_dec_ref(v_b_1108_);
lean_dec(v_assertShared_1107_);
v___x_1114_ = lean_box(0);
v___x_1115_ = lean_apply_1(v___f_1106_, v___x_1114_);
return v___x_1115_;
}
else
{
lean_object* v___f_1116_; lean_object* v___f_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
lean_dec(v___f_1106_);
lean_inc_n(v_toBind_1109_, 2);
lean_inc_n(v_assertShared_1107_, 2);
v___f_1116_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLambdaS___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1116_, 0, v_assertShared_1107_);
lean_closure_set(v___f_1116_, 1, v_b_1108_);
lean_closure_set(v___f_1116_, 2, v_toBind_1109_);
lean_closure_set(v___f_1116_, 3, v___f_1110_);
v___f_1117_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1117_, 0, v_assertShared_1107_);
lean_closure_set(v___f_1117_, 1, v_v_1111_);
lean_closure_set(v___f_1117_, 2, v_toBind_1109_);
lean_closure_set(v___f_1117_, 3, v___f_1116_);
v___x_1118_ = lean_apply_1(v_assertShared_1107_, v_t_1112_);
v___x_1119_ = lean_apply_4(v_toBind_1109_, lean_box(0), lean_box(0), v___x_1118_, v___f_1117_);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed(lean_object* v___f_1120_, lean_object* v_assertShared_1121_, lean_object* v_b_1122_, lean_object* v_toBind_1123_, lean_object* v___f_1124_, lean_object* v_v_1125_, lean_object* v_t_1126_, lean_object* v_____do__lift_1127_){
_start:
{
uint8_t v_____do__lift_84__boxed_1128_; lean_object* v_res_1129_; 
v_____do__lift_84__boxed_1128_ = lean_unbox(v_____do__lift_1127_);
v_res_1129_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1(v___f_1120_, v_assertShared_1121_, v_b_1122_, v_toBind_1123_, v___f_1124_, v_v_1125_, v_t_1126_, v_____do__lift_84__boxed_1128_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg(lean_object* v_inst_1130_, lean_object* v_inst_1131_, lean_object* v_x_1132_, lean_object* v_t_1133_, lean_object* v_v_1134_, lean_object* v_b_1135_, uint8_t v_nondep_1136_){
_start:
{
lean_object* v_toBind_1137_; lean_object* v_share1_1138_; lean_object* v_assertShared_1139_; lean_object* v_isDebugEnabled_1140_; lean_object* v___x_1141_; lean_object* v___f_1142_; lean_object* v___f_1143_; lean_object* v___f_1144_; lean_object* v___x_1145_; 
v_toBind_1137_ = lean_ctor_get(v_inst_1131_, 1);
lean_inc_n(v_toBind_1137_, 2);
lean_dec_ref(v_inst_1131_);
v_share1_1138_ = lean_ctor_get(v_inst_1130_, 0);
lean_inc(v_share1_1138_);
v_assertShared_1139_ = lean_ctor_get(v_inst_1130_, 1);
lean_inc(v_assertShared_1139_);
v_isDebugEnabled_1140_ = lean_ctor_get(v_inst_1130_, 2);
lean_inc(v_isDebugEnabled_1140_);
lean_dec_ref(v_inst_1130_);
v___x_1141_ = lean_box(v_nondep_1136_);
lean_inc_ref(v_b_1135_);
lean_inc_ref(v_v_1134_);
lean_inc_ref(v_t_1133_);
v___f_1142_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1142_, 0, v_x_1132_);
lean_closure_set(v___f_1142_, 1, v_t_1133_);
lean_closure_set(v___f_1142_, 2, v_v_1134_);
lean_closure_set(v___f_1142_, 3, v_b_1135_);
lean_closure_set(v___f_1142_, 4, v___x_1141_);
lean_closure_set(v___f_1142_, 5, v_share1_1138_);
lean_inc_ref(v___f_1142_);
v___f_1143_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1143_, 0, v___f_1142_);
v___f_1144_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_1144_, 0, v___f_1142_);
lean_closure_set(v___f_1144_, 1, v_assertShared_1139_);
lean_closure_set(v___f_1144_, 2, v_b_1135_);
lean_closure_set(v___f_1144_, 3, v_toBind_1137_);
lean_closure_set(v___f_1144_, 4, v___f_1143_);
lean_closure_set(v___f_1144_, 5, v_v_1134_);
lean_closure_set(v___f_1144_, 6, v_t_1133_);
v___x_1145_ = lean_apply_4(v_toBind_1137_, lean_box(0), lean_box(0), v_isDebugEnabled_1140_, v___f_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___redArg___boxed(lean_object* v_inst_1146_, lean_object* v_inst_1147_, lean_object* v_x_1148_, lean_object* v_t_1149_, lean_object* v_v_1150_, lean_object* v_b_1151_, lean_object* v_nondep_1152_){
_start:
{
uint8_t v_nondep_boxed_1153_; lean_object* v_res_1154_; 
v_nondep_boxed_1153_ = lean_unbox(v_nondep_1152_);
v_res_1154_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1146_, v_inst_1147_, v_x_1148_, v_t_1149_, v_v_1150_, v_b_1151_, v_nondep_boxed_1153_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS(lean_object* v_m_1155_, lean_object* v_inst_1156_, lean_object* v_inst_1157_, lean_object* v_x_1158_, lean_object* v_t_1159_, lean_object* v_v_1160_, lean_object* v_b_1161_, uint8_t v_nondep_1162_){
_start:
{
lean_object* v___x_1163_; 
v___x_1163_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1156_, v_inst_1157_, v_x_1158_, v_t_1159_, v_v_1160_, v_b_1161_, v_nondep_1162_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___boxed(lean_object* v_m_1164_, lean_object* v_inst_1165_, lean_object* v_inst_1166_, lean_object* v_x_1167_, lean_object* v_t_1168_, lean_object* v_v_1169_, lean_object* v_b_1170_, lean_object* v_nondep_1171_){
_start:
{
uint8_t v_nondep_boxed_1172_; lean_object* v_res_1173_; 
v_nondep_boxed_1172_ = lean_unbox(v_nondep_1171_);
v_res_1173_ = l_Lean_Meta_Sym_Internal_mkLetS(v_m_1164_, v_inst_1165_, v_inst_1166_, v_x_1167_, v_t_1168_, v_v_1169_, v_b_1170_, v_nondep_boxed_1172_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS___redArg___lam__0(lean_object* v_x_1174_, lean_object* v_t_1175_, lean_object* v_v_1176_, lean_object* v_b_1177_, lean_object* v_share1_1178_, lean_object* v_____r_1179_){
_start:
{
uint8_t v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1180_ = 1;
v___x_1181_ = l_Lean_Expr_letE___override(v_x_1174_, v_t_1175_, v_v_1176_, v_b_1177_, v___x_1180_);
v___x_1182_ = lean_apply_1(v_share1_1178_, v___x_1181_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS___redArg(lean_object* v_inst_1183_, lean_object* v_inst_1184_, lean_object* v_x_1185_, lean_object* v_t_1186_, lean_object* v_v_1187_, lean_object* v_b_1188_){
_start:
{
lean_object* v_toBind_1189_; lean_object* v_share1_1190_; lean_object* v_assertShared_1191_; lean_object* v_isDebugEnabled_1192_; lean_object* v___f_1193_; lean_object* v___f_1194_; lean_object* v___f_1195_; lean_object* v___x_1196_; 
v_toBind_1189_ = lean_ctor_get(v_inst_1184_, 1);
lean_inc_n(v_toBind_1189_, 2);
lean_dec_ref(v_inst_1184_);
v_share1_1190_ = lean_ctor_get(v_inst_1183_, 0);
lean_inc(v_share1_1190_);
v_assertShared_1191_ = lean_ctor_get(v_inst_1183_, 1);
lean_inc(v_assertShared_1191_);
v_isDebugEnabled_1192_ = lean_ctor_get(v_inst_1183_, 2);
lean_inc(v_isDebugEnabled_1192_);
lean_dec_ref(v_inst_1183_);
lean_inc_ref(v_b_1188_);
lean_inc_ref(v_v_1187_);
lean_inc_ref(v_t_1186_);
v___f_1193_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkHaveS___redArg___lam__0), 6, 5);
lean_closure_set(v___f_1193_, 0, v_x_1185_);
lean_closure_set(v___f_1193_, 1, v_t_1186_);
lean_closure_set(v___f_1193_, 2, v_v_1187_);
lean_closure_set(v___f_1193_, 3, v_b_1188_);
lean_closure_set(v___f_1193_, 4, v_share1_1190_);
lean_inc_ref(v___f_1193_);
v___f_1194_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkMDataS___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1194_, 0, v___f_1193_);
v___f_1195_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkLetS___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_1195_, 0, v___f_1193_);
lean_closure_set(v___f_1195_, 1, v_assertShared_1191_);
lean_closure_set(v___f_1195_, 2, v_b_1188_);
lean_closure_set(v___f_1195_, 3, v_toBind_1189_);
lean_closure_set(v___f_1195_, 4, v___f_1194_);
lean_closure_set(v___f_1195_, 5, v_v_1187_);
lean_closure_set(v___f_1195_, 6, v_t_1186_);
v___x_1196_ = lean_apply_4(v_toBind_1189_, lean_box(0), lean_box(0), v_isDebugEnabled_1192_, v___f_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkHaveS(lean_object* v_m_1197_, lean_object* v_inst_1198_, lean_object* v_inst_1199_, lean_object* v_x_1200_, lean_object* v_t_1201_, lean_object* v_v_1202_, lean_object* v_b_1203_){
_start:
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_Meta_Sym_Internal_mkHaveS___redArg(v_inst_1198_, v_inst_1199_, v_x_1200_, v_t_1201_, v_v_1202_, v_b_1203_);
return v___x_1204_;
}
}
static lean_object* _init_l_Lean_Expr_updateAppS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1207_ = ((lean_object*)(l_Lean_Expr_updateAppS_x21___redArg___closed__1));
v___x_1208_ = lean_unsigned_to_nat(25u);
v___x_1209_ = lean_unsigned_to_nat(148u);
v___x_1210_ = ((lean_object*)(l_Lean_Expr_updateAppS_x21___redArg___closed__0));
v___x_1211_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1212_ = l_mkPanicMessageWithDecl(v___x_1211_, v___x_1210_, v___x_1209_, v___x_1208_, v___x_1207_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppS_x21___redArg(lean_object* v_inst_1213_, lean_object* v_inst_1214_, lean_object* v_e_1215_, lean_object* v_newFn_1216_, lean_object* v_newArg_1217_){
_start:
{
if (lean_ptr_tag(v_e_1215_) == 5)
{
lean_object* v_toApplicative_1218_; lean_object* v_toPure_1219_; lean_object* v_fn_1220_; lean_object* v_arg_1221_; size_t v___x_1222_; size_t v___x_1223_; uint8_t v___x_1224_; 
v_toApplicative_1218_ = lean_ctor_get(v_inst_1214_, 0);
v_toPure_1219_ = lean_ctor_get(v_toApplicative_1218_, 1);
v_fn_1220_ = lean_ctor_get(v_e_1215_, 0);
v_arg_1221_ = lean_ctor_get(v_e_1215_, 1);
v___x_1222_ = lean_ptr_addr(v_fn_1220_);
v___x_1223_ = lean_ptr_addr(v_newFn_1216_);
v___x_1224_ = lean_usize_dec_eq(v___x_1222_, v___x_1223_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; 
lean_dec_ref_known(v_e_1215_, 2);
v___x_1225_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1213_, v_inst_1214_, v_newFn_1216_, v_newArg_1217_);
return v___x_1225_;
}
else
{
size_t v___x_1226_; size_t v___x_1227_; uint8_t v___x_1228_; 
v___x_1226_ = lean_ptr_addr(v_arg_1221_);
v___x_1227_ = lean_ptr_addr(v_newArg_1217_);
v___x_1228_ = lean_usize_dec_eq(v___x_1226_, v___x_1227_);
if (v___x_1228_ == 0)
{
lean_object* v___x_1229_; 
lean_dec_ref_known(v_e_1215_, 2);
v___x_1229_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1213_, v_inst_1214_, v_newFn_1216_, v_newArg_1217_);
return v___x_1229_;
}
else
{
lean_object* v___x_1230_; 
lean_inc(v_toPure_1219_);
lean_dec_ref(v_newArg_1217_);
lean_dec_ref(v_newFn_1216_);
lean_dec_ref(v_inst_1214_);
lean_dec_ref(v_inst_1213_);
v___x_1230_ = lean_apply_2(v_toPure_1219_, lean_box(0), v_e_1215_);
return v___x_1230_;
}
}
}
else
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
lean_dec_ref(v_newArg_1217_);
lean_dec_ref(v_newFn_1216_);
lean_dec_ref(v_e_1215_);
lean_dec_ref(v_inst_1213_);
v___x_1231_ = l_Lean_instInhabitedExpr;
v___x_1232_ = l_instInhabitedOfMonad___redArg(v_inst_1214_, v___x_1231_);
v___x_1233_ = lean_obj_once(&l_Lean_Expr_updateAppS_x21___redArg___closed__2, &l_Lean_Expr_updateAppS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateAppS_x21___redArg___closed__2);
v___x_1234_ = l_panic___redArg(v___x_1232_, v___x_1233_);
lean_dec(v___x_1232_);
return v___x_1234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateAppS_x21(lean_object* v_m_1235_, lean_object* v_inst_1236_, lean_object* v_inst_1237_, lean_object* v_e_1238_, lean_object* v_newFn_1239_, lean_object* v_newArg_1240_){
_start:
{
if (lean_ptr_tag(v_e_1238_) == 5)
{
lean_object* v_toApplicative_1241_; lean_object* v_toPure_1242_; lean_object* v_fn_1243_; lean_object* v_arg_1244_; size_t v___x_1245_; size_t v___x_1246_; uint8_t v___x_1247_; 
v_toApplicative_1241_ = lean_ctor_get(v_inst_1237_, 0);
v_toPure_1242_ = lean_ctor_get(v_toApplicative_1241_, 1);
v_fn_1243_ = lean_ctor_get(v_e_1238_, 0);
v_arg_1244_ = lean_ctor_get(v_e_1238_, 1);
v___x_1245_ = lean_ptr_addr(v_fn_1243_);
v___x_1246_ = lean_ptr_addr(v_newFn_1239_);
v___x_1247_ = lean_usize_dec_eq(v___x_1245_, v___x_1246_);
if (v___x_1247_ == 0)
{
lean_object* v___x_1248_; 
lean_dec_ref_known(v_e_1238_, 2);
v___x_1248_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1236_, v_inst_1237_, v_newFn_1239_, v_newArg_1240_);
return v___x_1248_;
}
else
{
size_t v___x_1249_; size_t v___x_1250_; uint8_t v___x_1251_; 
v___x_1249_ = lean_ptr_addr(v_arg_1244_);
v___x_1250_ = lean_ptr_addr(v_newArg_1240_);
v___x_1251_ = lean_usize_dec_eq(v___x_1249_, v___x_1250_);
if (v___x_1251_ == 0)
{
lean_object* v___x_1252_; 
lean_dec_ref_known(v_e_1238_, 2);
v___x_1252_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1236_, v_inst_1237_, v_newFn_1239_, v_newArg_1240_);
return v___x_1252_;
}
else
{
lean_object* v___x_1253_; 
lean_inc(v_toPure_1242_);
lean_dec_ref(v_newArg_1240_);
lean_dec_ref(v_newFn_1239_);
lean_dec_ref(v_inst_1237_);
lean_dec_ref(v_inst_1236_);
v___x_1253_ = lean_apply_2(v_toPure_1242_, lean_box(0), v_e_1238_);
return v___x_1253_;
}
}
}
else
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
lean_dec_ref(v_newArg_1240_);
lean_dec_ref(v_newFn_1239_);
lean_dec_ref(v_e_1238_);
lean_dec_ref(v_inst_1236_);
v___x_1254_ = l_Lean_instInhabitedExpr;
v___x_1255_ = l_instInhabitedOfMonad___redArg(v_inst_1237_, v___x_1254_);
v___x_1256_ = lean_obj_once(&l_Lean_Expr_updateAppS_x21___redArg___closed__2, &l_Lean_Expr_updateAppS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateAppS_x21___redArg___closed__2);
v___x_1257_ = l_panic___redArg(v___x_1255_, v___x_1256_);
lean_dec(v___x_1255_);
return v___x_1257_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateMDataS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1260_ = ((lean_object*)(l_Lean_Expr_updateMDataS_x21___redArg___closed__1));
v___x_1261_ = lean_unsigned_to_nat(24u);
v___x_1262_ = lean_unsigned_to_nat(152u);
v___x_1263_ = ((lean_object*)(l_Lean_Expr_updateMDataS_x21___redArg___closed__0));
v___x_1264_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1265_ = l_mkPanicMessageWithDecl(v___x_1264_, v___x_1263_, v___x_1262_, v___x_1261_, v___x_1260_);
return v___x_1265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateMDataS_x21___redArg(lean_object* v_inst_1266_, lean_object* v_inst_1267_, lean_object* v_e_1268_, lean_object* v_newExpr_1269_){
_start:
{
if (lean_ptr_tag(v_e_1268_) == 10)
{
lean_object* v_toApplicative_1270_; lean_object* v_toPure_1271_; lean_object* v_data_1272_; lean_object* v_expr_1273_; size_t v___x_1274_; size_t v___x_1275_; uint8_t v___x_1276_; 
v_toApplicative_1270_ = lean_ctor_get(v_inst_1267_, 0);
v_toPure_1271_ = lean_ctor_get(v_toApplicative_1270_, 1);
v_data_1272_ = lean_ctor_get(v_e_1268_, 0);
v_expr_1273_ = lean_ctor_get(v_e_1268_, 1);
v___x_1274_ = lean_ptr_addr(v_expr_1273_);
v___x_1275_ = lean_ptr_addr(v_newExpr_1269_);
v___x_1276_ = lean_usize_dec_eq(v___x_1274_, v___x_1275_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; 
lean_inc(v_data_1272_);
lean_dec_ref_known(v_e_1268_, 2);
v___x_1277_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg(v_inst_1266_, v_inst_1267_, v_data_1272_, v_newExpr_1269_);
return v___x_1277_;
}
else
{
lean_object* v___x_1278_; 
lean_inc(v_toPure_1271_);
lean_dec_ref(v_newExpr_1269_);
lean_dec_ref(v_inst_1267_);
lean_dec_ref(v_inst_1266_);
v___x_1278_ = lean_apply_2(v_toPure_1271_, lean_box(0), v_e_1268_);
return v___x_1278_;
}
}
else
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
lean_dec_ref(v_newExpr_1269_);
lean_dec_ref(v_e_1268_);
lean_dec_ref(v_inst_1266_);
v___x_1279_ = l_Lean_instInhabitedExpr;
v___x_1280_ = l_instInhabitedOfMonad___redArg(v_inst_1267_, v___x_1279_);
v___x_1281_ = lean_obj_once(&l_Lean_Expr_updateMDataS_x21___redArg___closed__2, &l_Lean_Expr_updateMDataS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateMDataS_x21___redArg___closed__2);
v___x_1282_ = l_panic___redArg(v___x_1280_, v___x_1281_);
lean_dec(v___x_1280_);
return v___x_1282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateMDataS_x21(lean_object* v_m_1283_, lean_object* v_inst_1284_, lean_object* v_inst_1285_, lean_object* v_e_1286_, lean_object* v_newExpr_1287_){
_start:
{
if (lean_ptr_tag(v_e_1286_) == 10)
{
lean_object* v_toApplicative_1288_; lean_object* v_toPure_1289_; lean_object* v_data_1290_; lean_object* v_expr_1291_; size_t v___x_1292_; size_t v___x_1293_; uint8_t v___x_1294_; 
v_toApplicative_1288_ = lean_ctor_get(v_inst_1285_, 0);
v_toPure_1289_ = lean_ctor_get(v_toApplicative_1288_, 1);
v_data_1290_ = lean_ctor_get(v_e_1286_, 0);
v_expr_1291_ = lean_ctor_get(v_e_1286_, 1);
v___x_1292_ = lean_ptr_addr(v_expr_1291_);
v___x_1293_ = lean_ptr_addr(v_newExpr_1287_);
v___x_1294_ = lean_usize_dec_eq(v___x_1292_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; 
lean_inc(v_data_1290_);
lean_dec_ref_known(v_e_1286_, 2);
v___x_1295_ = l_Lean_Meta_Sym_Internal_mkMDataS___redArg(v_inst_1284_, v_inst_1285_, v_data_1290_, v_newExpr_1287_);
return v___x_1295_;
}
else
{
lean_object* v___x_1296_; 
lean_inc(v_toPure_1289_);
lean_dec_ref(v_newExpr_1287_);
lean_dec_ref(v_inst_1285_);
lean_dec_ref(v_inst_1284_);
v___x_1296_ = lean_apply_2(v_toPure_1289_, lean_box(0), v_e_1286_);
return v___x_1296_;
}
}
else
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
lean_dec_ref(v_newExpr_1287_);
lean_dec_ref(v_e_1286_);
lean_dec_ref(v_inst_1284_);
v___x_1297_ = l_Lean_instInhabitedExpr;
v___x_1298_ = l_instInhabitedOfMonad___redArg(v_inst_1285_, v___x_1297_);
v___x_1299_ = lean_obj_once(&l_Lean_Expr_updateMDataS_x21___redArg___closed__2, &l_Lean_Expr_updateMDataS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateMDataS_x21___redArg___closed__2);
v___x_1300_ = l_panic___redArg(v___x_1298_, v___x_1299_);
lean_dec(v___x_1298_);
return v___x_1300_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateProjS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; 
v___x_1303_ = ((lean_object*)(l_Lean_Expr_updateProjS_x21___redArg___closed__1));
v___x_1304_ = lean_unsigned_to_nat(25u);
v___x_1305_ = lean_unsigned_to_nat(156u);
v___x_1306_ = ((lean_object*)(l_Lean_Expr_updateProjS_x21___redArg___closed__0));
v___x_1307_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1308_ = l_mkPanicMessageWithDecl(v___x_1307_, v___x_1306_, v___x_1305_, v___x_1304_, v___x_1303_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateProjS_x21___redArg(lean_object* v_inst_1309_, lean_object* v_inst_1310_, lean_object* v_e_1311_, lean_object* v_newExpr_1312_){
_start:
{
if (lean_ptr_tag(v_e_1311_) == 11)
{
lean_object* v_toApplicative_1313_; lean_object* v_toPure_1314_; lean_object* v_typeName_1315_; lean_object* v_idx_1316_; lean_object* v_struct_1317_; size_t v___x_1318_; size_t v___x_1319_; uint8_t v___x_1320_; 
v_toApplicative_1313_ = lean_ctor_get(v_inst_1310_, 0);
v_toPure_1314_ = lean_ctor_get(v_toApplicative_1313_, 1);
v_typeName_1315_ = lean_ctor_get(v_e_1311_, 0);
v_idx_1316_ = lean_ctor_get(v_e_1311_, 1);
v_struct_1317_ = lean_ctor_get(v_e_1311_, 2);
v___x_1318_ = lean_ptr_addr(v_struct_1317_);
v___x_1319_ = lean_ptr_addr(v_newExpr_1312_);
v___x_1320_ = lean_usize_dec_eq(v___x_1318_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_object* v___x_1321_; 
lean_inc(v_idx_1316_);
lean_inc(v_typeName_1315_);
lean_dec_ref_known(v_e_1311_, 3);
v___x_1321_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg(v_inst_1309_, v_inst_1310_, v_typeName_1315_, v_idx_1316_, v_newExpr_1312_);
return v___x_1321_;
}
else
{
lean_object* v___x_1322_; 
lean_inc(v_toPure_1314_);
lean_dec_ref(v_newExpr_1312_);
lean_dec_ref(v_inst_1310_);
lean_dec_ref(v_inst_1309_);
v___x_1322_ = lean_apply_2(v_toPure_1314_, lean_box(0), v_e_1311_);
return v___x_1322_;
}
}
else
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
lean_dec_ref(v_newExpr_1312_);
lean_dec_ref(v_e_1311_);
lean_dec_ref(v_inst_1309_);
v___x_1323_ = l_Lean_instInhabitedExpr;
v___x_1324_ = l_instInhabitedOfMonad___redArg(v_inst_1310_, v___x_1323_);
v___x_1325_ = lean_obj_once(&l_Lean_Expr_updateProjS_x21___redArg___closed__2, &l_Lean_Expr_updateProjS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateProjS_x21___redArg___closed__2);
v___x_1326_ = l_panic___redArg(v___x_1324_, v___x_1325_);
lean_dec(v___x_1324_);
return v___x_1326_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateProjS_x21(lean_object* v_m_1327_, lean_object* v_inst_1328_, lean_object* v_inst_1329_, lean_object* v_e_1330_, lean_object* v_newExpr_1331_){
_start:
{
if (lean_ptr_tag(v_e_1330_) == 11)
{
lean_object* v_toApplicative_1332_; lean_object* v_toPure_1333_; lean_object* v_typeName_1334_; lean_object* v_idx_1335_; lean_object* v_struct_1336_; size_t v___x_1337_; size_t v___x_1338_; uint8_t v___x_1339_; 
v_toApplicative_1332_ = lean_ctor_get(v_inst_1329_, 0);
v_toPure_1333_ = lean_ctor_get(v_toApplicative_1332_, 1);
v_typeName_1334_ = lean_ctor_get(v_e_1330_, 0);
v_idx_1335_ = lean_ctor_get(v_e_1330_, 1);
v_struct_1336_ = lean_ctor_get(v_e_1330_, 2);
v___x_1337_ = lean_ptr_addr(v_struct_1336_);
v___x_1338_ = lean_ptr_addr(v_newExpr_1331_);
v___x_1339_ = lean_usize_dec_eq(v___x_1337_, v___x_1338_);
if (v___x_1339_ == 0)
{
lean_object* v___x_1340_; 
lean_inc(v_idx_1335_);
lean_inc(v_typeName_1334_);
lean_dec_ref_known(v_e_1330_, 3);
v___x_1340_ = l_Lean_Meta_Sym_Internal_mkProjS___redArg(v_inst_1328_, v_inst_1329_, v_typeName_1334_, v_idx_1335_, v_newExpr_1331_);
return v___x_1340_;
}
else
{
lean_object* v___x_1341_; 
lean_inc(v_toPure_1333_);
lean_dec_ref(v_newExpr_1331_);
lean_dec_ref(v_inst_1329_);
lean_dec_ref(v_inst_1328_);
v___x_1341_ = lean_apply_2(v_toPure_1333_, lean_box(0), v_e_1330_);
return v___x_1341_;
}
}
else
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
lean_dec_ref(v_newExpr_1331_);
lean_dec_ref(v_e_1330_);
lean_dec_ref(v_inst_1328_);
v___x_1342_ = l_Lean_instInhabitedExpr;
v___x_1343_ = l_instInhabitedOfMonad___redArg(v_inst_1329_, v___x_1342_);
v___x_1344_ = lean_obj_once(&l_Lean_Expr_updateProjS_x21___redArg___closed__2, &l_Lean_Expr_updateProjS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateProjS_x21___redArg___closed__2);
v___x_1345_ = l_panic___redArg(v___x_1343_, v___x_1344_);
lean_dec(v___x_1343_);
return v___x_1345_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateForallS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1348_ = ((lean_object*)(l_Lean_Expr_updateForallS_x21___redArg___closed__1));
v___x_1349_ = lean_unsigned_to_nat(31u);
v___x_1350_ = lean_unsigned_to_nat(160u);
v___x_1351_ = ((lean_object*)(l_Lean_Expr_updateForallS_x21___redArg___closed__0));
v___x_1352_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1353_ = l_mkPanicMessageWithDecl(v___x_1352_, v___x_1351_, v___x_1350_, v___x_1349_, v___x_1348_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallS_x21___redArg(lean_object* v_inst_1354_, lean_object* v_inst_1355_, lean_object* v_e_1356_, lean_object* v_newDomain_1357_, lean_object* v_newBody_1358_){
_start:
{
if (lean_ptr_tag(v_e_1356_) == 7)
{
lean_object* v_toApplicative_1359_; lean_object* v_toPure_1360_; lean_object* v_binderName_1361_; lean_object* v_binderType_1362_; lean_object* v_body_1363_; uint8_t v_binderInfo_1364_; size_t v___x_1365_; size_t v___x_1366_; uint8_t v___x_1367_; 
v_toApplicative_1359_ = lean_ctor_get(v_inst_1355_, 0);
v_toPure_1360_ = lean_ctor_get(v_toApplicative_1359_, 1);
v_binderName_1361_ = lean_ctor_get(v_e_1356_, 0);
v_binderType_1362_ = lean_ctor_get(v_e_1356_, 1);
v_body_1363_ = lean_ctor_get(v_e_1356_, 2);
v_binderInfo_1364_ = lean_ctor_get_uint8(v_e_1356_, sizeof(void*)*3 + 8);
v___x_1365_ = lean_ptr_addr(v_binderType_1362_);
v___x_1366_ = lean_ptr_addr(v_newDomain_1357_);
v___x_1367_ = lean_usize_dec_eq(v___x_1365_, v___x_1366_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; 
lean_inc(v_binderName_1361_);
lean_dec_ref_known(v_e_1356_, 3);
v___x_1368_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1354_, v_inst_1355_, v_binderName_1361_, v_binderInfo_1364_, v_newDomain_1357_, v_newBody_1358_);
return v___x_1368_;
}
else
{
size_t v___x_1369_; size_t v___x_1370_; uint8_t v___x_1371_; 
v___x_1369_ = lean_ptr_addr(v_body_1363_);
v___x_1370_ = lean_ptr_addr(v_newBody_1358_);
v___x_1371_ = lean_usize_dec_eq(v___x_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; 
lean_inc(v_binderName_1361_);
lean_dec_ref_known(v_e_1356_, 3);
v___x_1372_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1354_, v_inst_1355_, v_binderName_1361_, v_binderInfo_1364_, v_newDomain_1357_, v_newBody_1358_);
return v___x_1372_;
}
else
{
lean_object* v___x_1373_; 
lean_inc(v_toPure_1360_);
lean_dec_ref(v_newBody_1358_);
lean_dec_ref(v_newDomain_1357_);
lean_dec_ref(v_inst_1355_);
lean_dec_ref(v_inst_1354_);
v___x_1373_ = lean_apply_2(v_toPure_1360_, lean_box(0), v_e_1356_);
return v___x_1373_;
}
}
}
else
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; 
lean_dec_ref(v_newBody_1358_);
lean_dec_ref(v_newDomain_1357_);
lean_dec_ref(v_e_1356_);
lean_dec_ref(v_inst_1354_);
v___x_1374_ = l_Lean_instInhabitedExpr;
v___x_1375_ = l_instInhabitedOfMonad___redArg(v_inst_1355_, v___x_1374_);
v___x_1376_ = lean_obj_once(&l_Lean_Expr_updateForallS_x21___redArg___closed__2, &l_Lean_Expr_updateForallS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateForallS_x21___redArg___closed__2);
v___x_1377_ = l_panic___redArg(v___x_1375_, v___x_1376_);
lean_dec(v___x_1375_);
return v___x_1377_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateForallS_x21(lean_object* v_m_1378_, lean_object* v_inst_1379_, lean_object* v_inst_1380_, lean_object* v_e_1381_, lean_object* v_newDomain_1382_, lean_object* v_newBody_1383_){
_start:
{
if (lean_ptr_tag(v_e_1381_) == 7)
{
lean_object* v_toApplicative_1384_; lean_object* v_toPure_1385_; lean_object* v_binderName_1386_; lean_object* v_binderType_1387_; lean_object* v_body_1388_; uint8_t v_binderInfo_1389_; size_t v___x_1390_; size_t v___x_1391_; uint8_t v___x_1392_; 
v_toApplicative_1384_ = lean_ctor_get(v_inst_1380_, 0);
v_toPure_1385_ = lean_ctor_get(v_toApplicative_1384_, 1);
v_binderName_1386_ = lean_ctor_get(v_e_1381_, 0);
v_binderType_1387_ = lean_ctor_get(v_e_1381_, 1);
v_body_1388_ = lean_ctor_get(v_e_1381_, 2);
v_binderInfo_1389_ = lean_ctor_get_uint8(v_e_1381_, sizeof(void*)*3 + 8);
v___x_1390_ = lean_ptr_addr(v_binderType_1387_);
v___x_1391_ = lean_ptr_addr(v_newDomain_1382_);
v___x_1392_ = lean_usize_dec_eq(v___x_1390_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; 
lean_inc(v_binderName_1386_);
lean_dec_ref_known(v_e_1381_, 3);
v___x_1393_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1379_, v_inst_1380_, v_binderName_1386_, v_binderInfo_1389_, v_newDomain_1382_, v_newBody_1383_);
return v___x_1393_;
}
else
{
size_t v___x_1394_; size_t v___x_1395_; uint8_t v___x_1396_; 
v___x_1394_ = lean_ptr_addr(v_body_1388_);
v___x_1395_ = lean_ptr_addr(v_newBody_1383_);
v___x_1396_ = lean_usize_dec_eq(v___x_1394_, v___x_1395_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; 
lean_inc(v_binderName_1386_);
lean_dec_ref_known(v_e_1381_, 3);
v___x_1397_ = l_Lean_Meta_Sym_Internal_mkForallS___redArg(v_inst_1379_, v_inst_1380_, v_binderName_1386_, v_binderInfo_1389_, v_newDomain_1382_, v_newBody_1383_);
return v___x_1397_;
}
else
{
lean_object* v___x_1398_; 
lean_inc(v_toPure_1385_);
lean_dec_ref(v_newBody_1383_);
lean_dec_ref(v_newDomain_1382_);
lean_dec_ref(v_inst_1380_);
lean_dec_ref(v_inst_1379_);
v___x_1398_ = lean_apply_2(v_toPure_1385_, lean_box(0), v_e_1381_);
return v___x_1398_;
}
}
}
else
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; 
lean_dec_ref(v_newBody_1383_);
lean_dec_ref(v_newDomain_1382_);
lean_dec_ref(v_e_1381_);
lean_dec_ref(v_inst_1379_);
v___x_1399_ = l_Lean_instInhabitedExpr;
v___x_1400_ = l_instInhabitedOfMonad___redArg(v_inst_1380_, v___x_1399_);
v___x_1401_ = lean_obj_once(&l_Lean_Expr_updateForallS_x21___redArg___closed__2, &l_Lean_Expr_updateForallS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateForallS_x21___redArg___closed__2);
v___x_1402_ = l_panic___redArg(v___x_1400_, v___x_1401_);
lean_dec(v___x_1400_);
return v___x_1402_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateLambdaS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1405_ = ((lean_object*)(l_Lean_Expr_updateLambdaS_x21___redArg___closed__1));
v___x_1406_ = lean_unsigned_to_nat(27u);
v___x_1407_ = lean_unsigned_to_nat(167u);
v___x_1408_ = ((lean_object*)(l_Lean_Expr_updateLambdaS_x21___redArg___closed__0));
v___x_1409_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1410_ = l_mkPanicMessageWithDecl(v___x_1409_, v___x_1408_, v___x_1407_, v___x_1406_, v___x_1405_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaS_x21___redArg(lean_object* v_inst_1411_, lean_object* v_inst_1412_, lean_object* v_e_1413_, lean_object* v_newDomain_1414_, lean_object* v_newBody_1415_){
_start:
{
if (lean_ptr_tag(v_e_1413_) == 6)
{
lean_object* v_toApplicative_1416_; lean_object* v_toPure_1417_; lean_object* v_binderName_1418_; lean_object* v_binderType_1419_; lean_object* v_body_1420_; uint8_t v_binderInfo_1421_; size_t v___x_1422_; size_t v___x_1423_; uint8_t v___x_1424_; 
v_toApplicative_1416_ = lean_ctor_get(v_inst_1412_, 0);
v_toPure_1417_ = lean_ctor_get(v_toApplicative_1416_, 1);
v_binderName_1418_ = lean_ctor_get(v_e_1413_, 0);
v_binderType_1419_ = lean_ctor_get(v_e_1413_, 1);
v_body_1420_ = lean_ctor_get(v_e_1413_, 2);
v_binderInfo_1421_ = lean_ctor_get_uint8(v_e_1413_, sizeof(void*)*3 + 8);
v___x_1422_ = lean_ptr_addr(v_binderType_1419_);
v___x_1423_ = lean_ptr_addr(v_newDomain_1414_);
v___x_1424_ = lean_usize_dec_eq(v___x_1422_, v___x_1423_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; 
lean_inc(v_binderName_1418_);
lean_dec_ref_known(v_e_1413_, 3);
v___x_1425_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1411_, v_inst_1412_, v_binderName_1418_, v_binderInfo_1421_, v_newDomain_1414_, v_newBody_1415_);
return v___x_1425_;
}
else
{
size_t v___x_1426_; size_t v___x_1427_; uint8_t v___x_1428_; 
v___x_1426_ = lean_ptr_addr(v_body_1420_);
v___x_1427_ = lean_ptr_addr(v_newBody_1415_);
v___x_1428_ = lean_usize_dec_eq(v___x_1426_, v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; 
lean_inc(v_binderName_1418_);
lean_dec_ref_known(v_e_1413_, 3);
v___x_1429_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1411_, v_inst_1412_, v_binderName_1418_, v_binderInfo_1421_, v_newDomain_1414_, v_newBody_1415_);
return v___x_1429_;
}
else
{
lean_object* v___x_1430_; 
lean_inc(v_toPure_1417_);
lean_dec_ref(v_newBody_1415_);
lean_dec_ref(v_newDomain_1414_);
lean_dec_ref(v_inst_1412_);
lean_dec_ref(v_inst_1411_);
v___x_1430_ = lean_apply_2(v_toPure_1417_, lean_box(0), v_e_1413_);
return v___x_1430_;
}
}
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
lean_dec_ref(v_newBody_1415_);
lean_dec_ref(v_newDomain_1414_);
lean_dec_ref(v_e_1413_);
lean_dec_ref(v_inst_1411_);
v___x_1431_ = l_Lean_instInhabitedExpr;
v___x_1432_ = l_instInhabitedOfMonad___redArg(v_inst_1412_, v___x_1431_);
v___x_1433_ = lean_obj_once(&l_Lean_Expr_updateLambdaS_x21___redArg___closed__2, &l_Lean_Expr_updateLambdaS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLambdaS_x21___redArg___closed__2);
v___x_1434_ = l_panic___redArg(v___x_1432_, v___x_1433_);
lean_dec(v___x_1432_);
return v___x_1434_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLambdaS_x21(lean_object* v_m_1435_, lean_object* v_inst_1436_, lean_object* v_inst_1437_, lean_object* v_e_1438_, lean_object* v_newDomain_1439_, lean_object* v_newBody_1440_){
_start:
{
if (lean_ptr_tag(v_e_1438_) == 6)
{
lean_object* v_toApplicative_1441_; lean_object* v_toPure_1442_; lean_object* v_binderName_1443_; lean_object* v_binderType_1444_; lean_object* v_body_1445_; uint8_t v_binderInfo_1446_; size_t v___x_1447_; size_t v___x_1448_; uint8_t v___x_1449_; 
v_toApplicative_1441_ = lean_ctor_get(v_inst_1437_, 0);
v_toPure_1442_ = lean_ctor_get(v_toApplicative_1441_, 1);
v_binderName_1443_ = lean_ctor_get(v_e_1438_, 0);
v_binderType_1444_ = lean_ctor_get(v_e_1438_, 1);
v_body_1445_ = lean_ctor_get(v_e_1438_, 2);
v_binderInfo_1446_ = lean_ctor_get_uint8(v_e_1438_, sizeof(void*)*3 + 8);
v___x_1447_ = lean_ptr_addr(v_binderType_1444_);
v___x_1448_ = lean_ptr_addr(v_newDomain_1439_);
v___x_1449_ = lean_usize_dec_eq(v___x_1447_, v___x_1448_);
if (v___x_1449_ == 0)
{
lean_object* v___x_1450_; 
lean_inc(v_binderName_1443_);
lean_dec_ref_known(v_e_1438_, 3);
v___x_1450_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1436_, v_inst_1437_, v_binderName_1443_, v_binderInfo_1446_, v_newDomain_1439_, v_newBody_1440_);
return v___x_1450_;
}
else
{
size_t v___x_1451_; size_t v___x_1452_; uint8_t v___x_1453_; 
v___x_1451_ = lean_ptr_addr(v_body_1445_);
v___x_1452_ = lean_ptr_addr(v_newBody_1440_);
v___x_1453_ = lean_usize_dec_eq(v___x_1451_, v___x_1452_);
if (v___x_1453_ == 0)
{
lean_object* v___x_1454_; 
lean_inc(v_binderName_1443_);
lean_dec_ref_known(v_e_1438_, 3);
v___x_1454_ = l_Lean_Meta_Sym_Internal_mkLambdaS___redArg(v_inst_1436_, v_inst_1437_, v_binderName_1443_, v_binderInfo_1446_, v_newDomain_1439_, v_newBody_1440_);
return v___x_1454_;
}
else
{
lean_object* v___x_1455_; 
lean_inc(v_toPure_1442_);
lean_dec_ref(v_newBody_1440_);
lean_dec_ref(v_newDomain_1439_);
lean_dec_ref(v_inst_1437_);
lean_dec_ref(v_inst_1436_);
v___x_1455_ = lean_apply_2(v_toPure_1442_, lean_box(0), v_e_1438_);
return v___x_1455_;
}
}
}
else
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_dec_ref(v_newBody_1440_);
lean_dec_ref(v_newDomain_1439_);
lean_dec_ref(v_e_1438_);
lean_dec_ref(v_inst_1436_);
v___x_1456_ = l_Lean_instInhabitedExpr;
v___x_1457_ = l_instInhabitedOfMonad___redArg(v_inst_1437_, v___x_1456_);
v___x_1458_ = lean_obj_once(&l_Lean_Expr_updateLambdaS_x21___redArg___closed__2, &l_Lean_Expr_updateLambdaS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLambdaS_x21___redArg___closed__2);
v___x_1459_ = l_panic___redArg(v___x_1457_, v___x_1458_);
lean_dec(v___x_1457_);
return v___x_1459_;
}
}
}
static lean_object* _init_l_Lean_Expr_updateLetS_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1462_ = ((lean_object*)(l_Lean_Expr_updateLetS_x21___redArg___closed__1));
v___x_1463_ = lean_unsigned_to_nat(34u);
v___x_1464_ = lean_unsigned_to_nat(174u);
v___x_1465_ = ((lean_object*)(l_Lean_Expr_updateLetS_x21___redArg___closed__0));
v___x_1466_ = ((lean_object*)(l_Lean_Meta_Sym_Internal_Sym_assertShared___closed__0));
v___x_1467_ = l_mkPanicMessageWithDecl(v___x_1466_, v___x_1465_, v___x_1464_, v___x_1463_, v___x_1462_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetS_x21___redArg(lean_object* v_inst_1468_, lean_object* v_inst_1469_, lean_object* v_e_1470_, lean_object* v_newType_1471_, lean_object* v_newVal_1472_, lean_object* v_newBody_1473_){
_start:
{
if (lean_ptr_tag(v_e_1470_) == 8)
{
lean_object* v_toApplicative_1474_; lean_object* v_toPure_1475_; lean_object* v_declName_1476_; lean_object* v_type_1477_; lean_object* v_value_1478_; lean_object* v_body_1479_; uint8_t v_nondep_1480_; size_t v___x_1481_; size_t v___x_1482_; uint8_t v___x_1483_; 
v_toApplicative_1474_ = lean_ctor_get(v_inst_1469_, 0);
v_toPure_1475_ = lean_ctor_get(v_toApplicative_1474_, 1);
v_declName_1476_ = lean_ctor_get(v_e_1470_, 0);
v_type_1477_ = lean_ctor_get(v_e_1470_, 1);
v_value_1478_ = lean_ctor_get(v_e_1470_, 2);
v_body_1479_ = lean_ctor_get(v_e_1470_, 3);
v_nondep_1480_ = lean_ctor_get_uint8(v_e_1470_, sizeof(void*)*4 + 8);
v___x_1481_ = lean_ptr_addr(v_type_1477_);
v___x_1482_ = lean_ptr_addr(v_newType_1471_);
v___x_1483_ = lean_usize_dec_eq(v___x_1481_, v___x_1482_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; 
lean_inc(v_declName_1476_);
lean_dec_ref_known(v_e_1470_, 4);
v___x_1484_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1468_, v_inst_1469_, v_declName_1476_, v_newType_1471_, v_newVal_1472_, v_newBody_1473_, v_nondep_1480_);
return v___x_1484_;
}
else
{
size_t v___x_1485_; size_t v___x_1486_; uint8_t v___x_1487_; 
v___x_1485_ = lean_ptr_addr(v_value_1478_);
v___x_1486_ = lean_ptr_addr(v_newVal_1472_);
v___x_1487_ = lean_usize_dec_eq(v___x_1485_, v___x_1486_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; 
lean_inc(v_declName_1476_);
lean_dec_ref_known(v_e_1470_, 4);
v___x_1488_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1468_, v_inst_1469_, v_declName_1476_, v_newType_1471_, v_newVal_1472_, v_newBody_1473_, v_nondep_1480_);
return v___x_1488_;
}
else
{
size_t v___x_1489_; size_t v___x_1490_; uint8_t v___x_1491_; 
v___x_1489_ = lean_ptr_addr(v_body_1479_);
v___x_1490_ = lean_ptr_addr(v_newBody_1473_);
v___x_1491_ = lean_usize_dec_eq(v___x_1489_, v___x_1490_);
if (v___x_1491_ == 0)
{
lean_object* v___x_1492_; 
lean_inc(v_declName_1476_);
lean_dec_ref_known(v_e_1470_, 4);
v___x_1492_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1468_, v_inst_1469_, v_declName_1476_, v_newType_1471_, v_newVal_1472_, v_newBody_1473_, v_nondep_1480_);
return v___x_1492_;
}
else
{
lean_object* v___x_1493_; 
lean_inc(v_toPure_1475_);
lean_dec_ref(v_newBody_1473_);
lean_dec_ref(v_newVal_1472_);
lean_dec_ref(v_newType_1471_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1493_ = lean_apply_2(v_toPure_1475_, lean_box(0), v_e_1470_);
return v___x_1493_;
}
}
}
}
else
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
lean_dec_ref(v_newBody_1473_);
lean_dec_ref(v_newVal_1472_);
lean_dec_ref(v_newType_1471_);
lean_dec_ref(v_e_1470_);
lean_dec_ref(v_inst_1468_);
v___x_1494_ = l_Lean_instInhabitedExpr;
v___x_1495_ = l_instInhabitedOfMonad___redArg(v_inst_1469_, v___x_1494_);
v___x_1496_ = lean_obj_once(&l_Lean_Expr_updateLetS_x21___redArg___closed__2, &l_Lean_Expr_updateLetS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLetS_x21___redArg___closed__2);
v___x_1497_ = l_panic___redArg(v___x_1495_, v___x_1496_);
lean_dec(v___x_1495_);
return v___x_1497_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_updateLetS_x21(lean_object* v_m_1498_, lean_object* v_inst_1499_, lean_object* v_inst_1500_, lean_object* v_e_1501_, lean_object* v_newType_1502_, lean_object* v_newVal_1503_, lean_object* v_newBody_1504_){
_start:
{
if (lean_ptr_tag(v_e_1501_) == 8)
{
lean_object* v_toApplicative_1505_; lean_object* v_toPure_1506_; lean_object* v_declName_1507_; lean_object* v_type_1508_; lean_object* v_value_1509_; lean_object* v_body_1510_; uint8_t v_nondep_1511_; size_t v___x_1512_; size_t v___x_1513_; uint8_t v___x_1514_; 
v_toApplicative_1505_ = lean_ctor_get(v_inst_1500_, 0);
v_toPure_1506_ = lean_ctor_get(v_toApplicative_1505_, 1);
v_declName_1507_ = lean_ctor_get(v_e_1501_, 0);
v_type_1508_ = lean_ctor_get(v_e_1501_, 1);
v_value_1509_ = lean_ctor_get(v_e_1501_, 2);
v_body_1510_ = lean_ctor_get(v_e_1501_, 3);
v_nondep_1511_ = lean_ctor_get_uint8(v_e_1501_, sizeof(void*)*4 + 8);
v___x_1512_ = lean_ptr_addr(v_type_1508_);
v___x_1513_ = lean_ptr_addr(v_newType_1502_);
v___x_1514_ = lean_usize_dec_eq(v___x_1512_, v___x_1513_);
if (v___x_1514_ == 0)
{
lean_object* v___x_1515_; 
lean_inc(v_declName_1507_);
lean_dec_ref_known(v_e_1501_, 4);
v___x_1515_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1499_, v_inst_1500_, v_declName_1507_, v_newType_1502_, v_newVal_1503_, v_newBody_1504_, v_nondep_1511_);
return v___x_1515_;
}
else
{
size_t v___x_1516_; size_t v___x_1517_; uint8_t v___x_1518_; 
v___x_1516_ = lean_ptr_addr(v_value_1509_);
v___x_1517_ = lean_ptr_addr(v_newVal_1503_);
v___x_1518_ = lean_usize_dec_eq(v___x_1516_, v___x_1517_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; 
lean_inc(v_declName_1507_);
lean_dec_ref_known(v_e_1501_, 4);
v___x_1519_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1499_, v_inst_1500_, v_declName_1507_, v_newType_1502_, v_newVal_1503_, v_newBody_1504_, v_nondep_1511_);
return v___x_1519_;
}
else
{
size_t v___x_1520_; size_t v___x_1521_; uint8_t v___x_1522_; 
v___x_1520_ = lean_ptr_addr(v_body_1510_);
v___x_1521_ = lean_ptr_addr(v_newBody_1504_);
v___x_1522_ = lean_usize_dec_eq(v___x_1520_, v___x_1521_);
if (v___x_1522_ == 0)
{
lean_object* v___x_1523_; 
lean_inc(v_declName_1507_);
lean_dec_ref_known(v_e_1501_, 4);
v___x_1523_ = l_Lean_Meta_Sym_Internal_mkLetS___redArg(v_inst_1499_, v_inst_1500_, v_declName_1507_, v_newType_1502_, v_newVal_1503_, v_newBody_1504_, v_nondep_1511_);
return v___x_1523_;
}
else
{
lean_object* v___x_1524_; 
lean_inc(v_toPure_1506_);
lean_dec_ref(v_newBody_1504_);
lean_dec_ref(v_newVal_1503_);
lean_dec_ref(v_newType_1502_);
lean_dec_ref(v_inst_1500_);
lean_dec_ref(v_inst_1499_);
v___x_1524_ = lean_apply_2(v_toPure_1506_, lean_box(0), v_e_1501_);
return v___x_1524_;
}
}
}
}
else
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
lean_dec_ref(v_newBody_1504_);
lean_dec_ref(v_newVal_1503_);
lean_dec_ref(v_newType_1502_);
lean_dec_ref(v_e_1501_);
lean_dec_ref(v_inst_1499_);
v___x_1525_ = l_Lean_instInhabitedExpr;
v___x_1526_ = l_instInhabitedOfMonad___redArg(v_inst_1500_, v___x_1525_);
v___x_1527_ = lean_obj_once(&l_Lean_Expr_updateLetS_x21___redArg___closed__2, &l_Lean_Expr_updateLetS_x21___redArg___closed__2_once, _init_l_Lean_Expr_updateLetS_x21___redArg___closed__2);
v___x_1528_ = l_panic___redArg(v___x_1526_, v___x_1527_);
lean_dec(v___x_1526_);
return v___x_1528_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg___lam__0(lean_object* v_inst_1529_, lean_object* v_inst_1530_, lean_object* v_a_u2082_1531_, lean_object* v_____do__lift_1532_){
_start:
{
lean_object* v___x_1533_; 
v___x_1533_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1529_, v_inst_1530_, v_____do__lift_1532_, v_a_u2082_1531_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg(lean_object* v_inst_1534_, lean_object* v_inst_1535_, lean_object* v_f_1536_, lean_object* v_a_u2081_1537_, lean_object* v_a_u2082_1538_){
_start:
{
lean_object* v_toBind_1539_; lean_object* v___f_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; 
v_toBind_1539_ = lean_ctor_get(v_inst_1535_, 1);
lean_inc(v_toBind_1539_);
lean_inc_ref(v_inst_1535_);
lean_inc_ref(v_inst_1534_);
v___f_1540_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1540_, 0, v_inst_1534_);
lean_closure_set(v___f_1540_, 1, v_inst_1535_);
lean_closure_set(v___f_1540_, 2, v_a_u2082_1538_);
v___x_1541_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1534_, v_inst_1535_, v_f_1536_, v_a_u2081_1537_);
v___x_1542_ = lean_apply_4(v_toBind_1539_, lean_box(0), lean_box(0), v___x_1541_, v___f_1540_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2082(lean_object* v_m_1543_, lean_object* v_inst_1544_, lean_object* v_inst_1545_, lean_object* v_f_1546_, lean_object* v_a_u2081_1547_, lean_object* v_a_u2082_1548_){
_start:
{
lean_object* v___x_1549_; 
v___x_1549_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg(v_inst_1544_, v_inst_1545_, v_f_1546_, v_a_u2081_1547_, v_a_u2082_1548_);
return v___x_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg___lam__0(lean_object* v_inst_1550_, lean_object* v_inst_1551_, lean_object* v_a_u2083_1552_, lean_object* v_____do__lift_1553_){
_start:
{
lean_object* v___x_1554_; 
v___x_1554_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1550_, v_inst_1551_, v_____do__lift_1553_, v_a_u2083_1552_);
return v___x_1554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg(lean_object* v_inst_1555_, lean_object* v_inst_1556_, lean_object* v_f_1557_, lean_object* v_a_u2081_1558_, lean_object* v_a_u2082_1559_, lean_object* v_a_u2083_1560_){
_start:
{
lean_object* v_toBind_1561_; lean_object* v___f_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; 
v_toBind_1561_ = lean_ctor_get(v_inst_1556_, 1);
lean_inc(v_toBind_1561_);
lean_inc_ref(v_inst_1556_);
lean_inc_ref(v_inst_1555_);
v___f_1562_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1562_, 0, v_inst_1555_);
lean_closure_set(v___f_1562_, 1, v_inst_1556_);
lean_closure_set(v___f_1562_, 2, v_a_u2083_1560_);
v___x_1563_ = l_Lean_Meta_Sym_Internal_mkAppS_u2082___redArg(v_inst_1555_, v_inst_1556_, v_f_1557_, v_a_u2081_1558_, v_a_u2082_1559_);
v___x_1564_ = lean_apply_4(v_toBind_1561_, lean_box(0), lean_box(0), v___x_1563_, v___f_1562_);
return v___x_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2083(lean_object* v_m_1565_, lean_object* v_inst_1566_, lean_object* v_inst_1567_, lean_object* v_f_1568_, lean_object* v_a_u2081_1569_, lean_object* v_a_u2082_1570_, lean_object* v_a_u2083_1571_){
_start:
{
lean_object* v___x_1572_; 
v___x_1572_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg(v_inst_1566_, v_inst_1567_, v_f_1568_, v_a_u2081_1569_, v_a_u2082_1570_, v_a_u2083_1571_);
return v___x_1572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg___lam__0(lean_object* v_inst_1573_, lean_object* v_inst_1574_, lean_object* v_a_u2084_1575_, lean_object* v_____do__lift_1576_){
_start:
{
lean_object* v___x_1577_; 
v___x_1577_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1573_, v_inst_1574_, v_____do__lift_1576_, v_a_u2084_1575_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg(lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_f_1580_, lean_object* v_a_u2081_1581_, lean_object* v_a_u2082_1582_, lean_object* v_a_u2083_1583_, lean_object* v_a_u2084_1584_){
_start:
{
lean_object* v_toBind_1585_; lean_object* v___f_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v_toBind_1585_ = lean_ctor_get(v_inst_1579_, 1);
lean_inc(v_toBind_1585_);
lean_inc_ref(v_inst_1579_);
lean_inc_ref(v_inst_1578_);
v___f_1586_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1586_, 0, v_inst_1578_);
lean_closure_set(v___f_1586_, 1, v_inst_1579_);
lean_closure_set(v___f_1586_, 2, v_a_u2084_1584_);
v___x_1587_ = l_Lean_Meta_Sym_Internal_mkAppS_u2083___redArg(v_inst_1578_, v_inst_1579_, v_f_1580_, v_a_u2081_1581_, v_a_u2082_1582_, v_a_u2083_1583_);
v___x_1588_ = lean_apply_4(v_toBind_1585_, lean_box(0), lean_box(0), v___x_1587_, v___f_1586_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2084(lean_object* v_m_1589_, lean_object* v_inst_1590_, lean_object* v_inst_1591_, lean_object* v_f_1592_, lean_object* v_a_u2081_1593_, lean_object* v_a_u2082_1594_, lean_object* v_a_u2083_1595_, lean_object* v_a_u2084_1596_){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg(v_inst_1590_, v_inst_1591_, v_f_1592_, v_a_u2081_1593_, v_a_u2082_1594_, v_a_u2083_1595_, v_a_u2084_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg___lam__0(lean_object* v_inst_1598_, lean_object* v_inst_1599_, lean_object* v_a_u2085_1600_, lean_object* v_____do__lift_1601_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1598_, v_inst_1599_, v_____do__lift_1601_, v_a_u2085_1600_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg(lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_f_1605_, lean_object* v_a_u2081_1606_, lean_object* v_a_u2082_1607_, lean_object* v_a_u2083_1608_, lean_object* v_a_u2084_1609_, lean_object* v_a_u2085_1610_){
_start:
{
lean_object* v_toBind_1611_; lean_object* v___f_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v_toBind_1611_ = lean_ctor_get(v_inst_1604_, 1);
lean_inc(v_toBind_1611_);
lean_inc_ref(v_inst_1604_);
lean_inc_ref(v_inst_1603_);
v___f_1612_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1612_, 0, v_inst_1603_);
lean_closure_set(v___f_1612_, 1, v_inst_1604_);
lean_closure_set(v___f_1612_, 2, v_a_u2085_1610_);
v___x_1613_ = l_Lean_Meta_Sym_Internal_mkAppS_u2084___redArg(v_inst_1603_, v_inst_1604_, v_f_1605_, v_a_u2081_1606_, v_a_u2082_1607_, v_a_u2083_1608_, v_a_u2084_1609_);
v___x_1614_ = lean_apply_4(v_toBind_1611_, lean_box(0), lean_box(0), v___x_1613_, v___f_1612_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2085(lean_object* v_m_1615_, lean_object* v_inst_1616_, lean_object* v_inst_1617_, lean_object* v_f_1618_, lean_object* v_a_u2081_1619_, lean_object* v_a_u2082_1620_, lean_object* v_a_u2083_1621_, lean_object* v_a_u2084_1622_, lean_object* v_a_u2085_1623_){
_start:
{
lean_object* v___x_1624_; 
v___x_1624_ = l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg(v_inst_1616_, v_inst_1617_, v_f_1618_, v_a_u2081_1619_, v_a_u2082_1620_, v_a_u2083_1621_, v_a_u2084_1622_, v_a_u2085_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg___lam__0(lean_object* v_inst_1625_, lean_object* v_inst_1626_, lean_object* v_a_u2086_1627_, lean_object* v_____do__lift_1628_){
_start:
{
lean_object* v___x_1629_; 
v___x_1629_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1625_, v_inst_1626_, v_____do__lift_1628_, v_a_u2086_1627_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg(lean_object* v_inst_1630_, lean_object* v_inst_1631_, lean_object* v_f_1632_, lean_object* v_a_u2081_1633_, lean_object* v_a_u2082_1634_, lean_object* v_a_u2083_1635_, lean_object* v_a_u2084_1636_, lean_object* v_a_u2085_1637_, lean_object* v_a_u2086_1638_){
_start:
{
lean_object* v_toBind_1639_; lean_object* v___f_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; 
v_toBind_1639_ = lean_ctor_get(v_inst_1631_, 1);
lean_inc(v_toBind_1639_);
lean_inc_ref(v_inst_1631_);
lean_inc_ref(v_inst_1630_);
v___f_1640_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1640_, 0, v_inst_1630_);
lean_closure_set(v___f_1640_, 1, v_inst_1631_);
lean_closure_set(v___f_1640_, 2, v_a_u2086_1638_);
v___x_1641_ = l_Lean_Meta_Sym_Internal_mkAppS_u2085___redArg(v_inst_1630_, v_inst_1631_, v_f_1632_, v_a_u2081_1633_, v_a_u2082_1634_, v_a_u2083_1635_, v_a_u2084_1636_, v_a_u2085_1637_);
v___x_1642_ = lean_apply_4(v_toBind_1639_, lean_box(0), lean_box(0), v___x_1641_, v___f_1640_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2086(lean_object* v_m_1643_, lean_object* v_inst_1644_, lean_object* v_inst_1645_, lean_object* v_f_1646_, lean_object* v_a_u2081_1647_, lean_object* v_a_u2082_1648_, lean_object* v_a_u2083_1649_, lean_object* v_a_u2084_1650_, lean_object* v_a_u2085_1651_, lean_object* v_a_u2086_1652_){
_start:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg(v_inst_1644_, v_inst_1645_, v_f_1646_, v_a_u2081_1647_, v_a_u2082_1648_, v_a_u2083_1649_, v_a_u2084_1650_, v_a_u2085_1651_, v_a_u2086_1652_);
return v___x_1653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg___lam__0(lean_object* v_inst_1654_, lean_object* v_inst_1655_, lean_object* v_a_u2087_1656_, lean_object* v_____do__lift_1657_){
_start:
{
lean_object* v___x_1658_; 
v___x_1658_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1654_, v_inst_1655_, v_____do__lift_1657_, v_a_u2087_1656_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg(lean_object* v_inst_1659_, lean_object* v_inst_1660_, lean_object* v_f_1661_, lean_object* v_a_u2081_1662_, lean_object* v_a_u2082_1663_, lean_object* v_a_u2083_1664_, lean_object* v_a_u2084_1665_, lean_object* v_a_u2085_1666_, lean_object* v_a_u2086_1667_, lean_object* v_a_u2087_1668_){
_start:
{
lean_object* v_toBind_1669_; lean_object* v___f_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
v_toBind_1669_ = lean_ctor_get(v_inst_1660_, 1);
lean_inc(v_toBind_1669_);
lean_inc_ref(v_inst_1660_);
lean_inc_ref(v_inst_1659_);
v___f_1670_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1670_, 0, v_inst_1659_);
lean_closure_set(v___f_1670_, 1, v_inst_1660_);
lean_closure_set(v___f_1670_, 2, v_a_u2087_1668_);
v___x_1671_ = l_Lean_Meta_Sym_Internal_mkAppS_u2086___redArg(v_inst_1659_, v_inst_1660_, v_f_1661_, v_a_u2081_1662_, v_a_u2082_1663_, v_a_u2083_1664_, v_a_u2084_1665_, v_a_u2085_1666_, v_a_u2086_1667_);
v___x_1672_ = lean_apply_4(v_toBind_1669_, lean_box(0), lean_box(0), v___x_1671_, v___f_1670_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2087(lean_object* v_m_1673_, lean_object* v_inst_1674_, lean_object* v_inst_1675_, lean_object* v_f_1676_, lean_object* v_a_u2081_1677_, lean_object* v_a_u2082_1678_, lean_object* v_a_u2083_1679_, lean_object* v_a_u2084_1680_, lean_object* v_a_u2085_1681_, lean_object* v_a_u2086_1682_, lean_object* v_a_u2087_1683_){
_start:
{
lean_object* v___x_1684_; 
v___x_1684_ = l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg(v_inst_1674_, v_inst_1675_, v_f_1676_, v_a_u2081_1677_, v_a_u2082_1678_, v_a_u2083_1679_, v_a_u2084_1680_, v_a_u2085_1681_, v_a_u2086_1682_, v_a_u2087_1683_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg___lam__0(lean_object* v_inst_1685_, lean_object* v_inst_1686_, lean_object* v_a_u2088_1687_, lean_object* v_____do__lift_1688_){
_start:
{
lean_object* v___x_1689_; 
v___x_1689_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1685_, v_inst_1686_, v_____do__lift_1688_, v_a_u2088_1687_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg(lean_object* v_inst_1690_, lean_object* v_inst_1691_, lean_object* v_f_1692_, lean_object* v_a_u2081_1693_, lean_object* v_a_u2082_1694_, lean_object* v_a_u2083_1695_, lean_object* v_a_u2084_1696_, lean_object* v_a_u2085_1697_, lean_object* v_a_u2086_1698_, lean_object* v_a_u2087_1699_, lean_object* v_a_u2088_1700_){
_start:
{
lean_object* v_toBind_1701_; lean_object* v___f_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
v_toBind_1701_ = lean_ctor_get(v_inst_1691_, 1);
lean_inc(v_toBind_1701_);
lean_inc_ref(v_inst_1691_);
lean_inc_ref(v_inst_1690_);
v___f_1702_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1702_, 0, v_inst_1690_);
lean_closure_set(v___f_1702_, 1, v_inst_1691_);
lean_closure_set(v___f_1702_, 2, v_a_u2088_1700_);
v___x_1703_ = l_Lean_Meta_Sym_Internal_mkAppS_u2087___redArg(v_inst_1690_, v_inst_1691_, v_f_1692_, v_a_u2081_1693_, v_a_u2082_1694_, v_a_u2083_1695_, v_a_u2084_1696_, v_a_u2085_1697_, v_a_u2086_1698_, v_a_u2087_1699_);
v___x_1704_ = lean_apply_4(v_toBind_1701_, lean_box(0), lean_box(0), v___x_1703_, v___f_1702_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2088(lean_object* v_m_1705_, lean_object* v_inst_1706_, lean_object* v_inst_1707_, lean_object* v_f_1708_, lean_object* v_a_u2081_1709_, lean_object* v_a_u2082_1710_, lean_object* v_a_u2083_1711_, lean_object* v_a_u2084_1712_, lean_object* v_a_u2085_1713_, lean_object* v_a_u2086_1714_, lean_object* v_a_u2087_1715_, lean_object* v_a_u2088_1716_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg(v_inst_1706_, v_inst_1707_, v_f_1708_, v_a_u2081_1709_, v_a_u2082_1710_, v_a_u2083_1711_, v_a_u2084_1712_, v_a_u2085_1713_, v_a_u2086_1714_, v_a_u2087_1715_, v_a_u2088_1716_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg___lam__0(lean_object* v_inst_1718_, lean_object* v_inst_1719_, lean_object* v_a_u2089_1720_, lean_object* v_____do__lift_1721_){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1718_, v_inst_1719_, v_____do__lift_1721_, v_a_u2089_1720_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg(lean_object* v_inst_1723_, lean_object* v_inst_1724_, lean_object* v_f_1725_, lean_object* v_a_u2081_1726_, lean_object* v_a_u2082_1727_, lean_object* v_a_u2083_1728_, lean_object* v_a_u2084_1729_, lean_object* v_a_u2085_1730_, lean_object* v_a_u2086_1731_, lean_object* v_a_u2087_1732_, lean_object* v_a_u2088_1733_, lean_object* v_a_u2089_1734_){
_start:
{
lean_object* v_toBind_1735_; lean_object* v___f_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v_toBind_1735_ = lean_ctor_get(v_inst_1724_, 1);
lean_inc(v_toBind_1735_);
lean_inc_ref(v_inst_1724_);
lean_inc_ref(v_inst_1723_);
v___f_1736_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1736_, 0, v_inst_1723_);
lean_closure_set(v___f_1736_, 1, v_inst_1724_);
lean_closure_set(v___f_1736_, 2, v_a_u2089_1734_);
v___x_1737_ = l_Lean_Meta_Sym_Internal_mkAppS_u2088___redArg(v_inst_1723_, v_inst_1724_, v_f_1725_, v_a_u2081_1726_, v_a_u2082_1727_, v_a_u2083_1728_, v_a_u2084_1729_, v_a_u2085_1730_, v_a_u2086_1731_, v_a_u2087_1732_, v_a_u2088_1733_);
v___x_1738_ = lean_apply_4(v_toBind_1735_, lean_box(0), lean_box(0), v___x_1737_, v___f_1736_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2089(lean_object* v_m_1739_, lean_object* v_inst_1740_, lean_object* v_inst_1741_, lean_object* v_f_1742_, lean_object* v_a_u2081_1743_, lean_object* v_a_u2082_1744_, lean_object* v_a_u2083_1745_, lean_object* v_a_u2084_1746_, lean_object* v_a_u2085_1747_, lean_object* v_a_u2086_1748_, lean_object* v_a_u2087_1749_, lean_object* v_a_u2088_1750_, lean_object* v_a_u2089_1751_){
_start:
{
lean_object* v___x_1752_; 
v___x_1752_ = l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg(v_inst_1740_, v_inst_1741_, v_f_1742_, v_a_u2081_1743_, v_a_u2082_1744_, v_a_u2083_1745_, v_a_u2084_1746_, v_a_u2085_1747_, v_a_u2086_1748_, v_a_u2087_1749_, v_a_u2088_1750_, v_a_u2089_1751_);
return v___x_1752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg___lam__0(lean_object* v_inst_1753_, lean_object* v_inst_1754_, lean_object* v_a_u2081_u2080_1755_, lean_object* v_____do__lift_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1753_, v_inst_1754_, v_____do__lift_1756_, v_a_u2081_u2080_1755_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg(lean_object* v_inst_1758_, lean_object* v_inst_1759_, lean_object* v_f_1760_, lean_object* v_a_u2081_1761_, lean_object* v_a_u2082_1762_, lean_object* v_a_u2083_1763_, lean_object* v_a_u2084_1764_, lean_object* v_a_u2085_1765_, lean_object* v_a_u2086_1766_, lean_object* v_a_u2087_1767_, lean_object* v_a_u2088_1768_, lean_object* v_a_u2089_1769_, lean_object* v_a_u2081_u2080_1770_){
_start:
{
lean_object* v_toBind_1771_; lean_object* v___f_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v_toBind_1771_ = lean_ctor_get(v_inst_1759_, 1);
lean_inc(v_toBind_1771_);
lean_inc_ref(v_inst_1759_);
lean_inc_ref(v_inst_1758_);
v___f_1772_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1772_, 0, v_inst_1758_);
lean_closure_set(v___f_1772_, 1, v_inst_1759_);
lean_closure_set(v___f_1772_, 2, v_a_u2081_u2080_1770_);
v___x_1773_ = l_Lean_Meta_Sym_Internal_mkAppS_u2089___redArg(v_inst_1758_, v_inst_1759_, v_f_1760_, v_a_u2081_1761_, v_a_u2082_1762_, v_a_u2083_1763_, v_a_u2084_1764_, v_a_u2085_1765_, v_a_u2086_1766_, v_a_u2087_1767_, v_a_u2088_1768_, v_a_u2089_1769_);
v___x_1774_ = lean_apply_4(v_toBind_1771_, lean_box(0), lean_box(0), v___x_1773_, v___f_1772_);
return v___x_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080(lean_object* v_m_1775_, lean_object* v_inst_1776_, lean_object* v_inst_1777_, lean_object* v_f_1778_, lean_object* v_a_u2081_1779_, lean_object* v_a_u2082_1780_, lean_object* v_a_u2083_1781_, lean_object* v_a_u2084_1782_, lean_object* v_a_u2085_1783_, lean_object* v_a_u2086_1784_, lean_object* v_a_u2087_1785_, lean_object* v_a_u2088_1786_, lean_object* v_a_u2089_1787_, lean_object* v_a_u2081_u2080_1788_){
_start:
{
lean_object* v___x_1789_; 
v___x_1789_ = l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg(v_inst_1776_, v_inst_1777_, v_f_1778_, v_a_u2081_1779_, v_a_u2082_1780_, v_a_u2083_1781_, v_a_u2084_1782_, v_a_u2085_1783_, v_a_u2086_1784_, v_a_u2087_1785_, v_a_u2088_1786_, v_a_u2089_1787_, v_a_u2081_u2080_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg___lam__0(lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_a_u2081_u2081_1792_, lean_object* v_____do__lift_1793_){
_start:
{
lean_object* v___x_1794_; 
v___x_1794_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1790_, v_inst_1791_, v_____do__lift_1793_, v_a_u2081_u2081_1792_);
return v___x_1794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg(lean_object* v_inst_1795_, lean_object* v_inst_1796_, lean_object* v_f_1797_, lean_object* v_a_u2081_1798_, lean_object* v_a_u2082_1799_, lean_object* v_a_u2083_1800_, lean_object* v_a_u2084_1801_, lean_object* v_a_u2085_1802_, lean_object* v_a_u2086_1803_, lean_object* v_a_u2087_1804_, lean_object* v_a_u2088_1805_, lean_object* v_a_u2089_1806_, lean_object* v_a_u2081_u2080_1807_, lean_object* v_a_u2081_u2081_1808_){
_start:
{
lean_object* v_toBind_1809_; lean_object* v___f_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; 
v_toBind_1809_ = lean_ctor_get(v_inst_1796_, 1);
lean_inc(v_toBind_1809_);
lean_inc_ref(v_inst_1796_);
lean_inc_ref(v_inst_1795_);
v___f_1810_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1810_, 0, v_inst_1795_);
lean_closure_set(v___f_1810_, 1, v_inst_1796_);
lean_closure_set(v___f_1810_, 2, v_a_u2081_u2081_1808_);
v___x_1811_ = l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2080___redArg(v_inst_1795_, v_inst_1796_, v_f_1797_, v_a_u2081_1798_, v_a_u2082_1799_, v_a_u2083_1800_, v_a_u2084_1801_, v_a_u2085_1802_, v_a_u2086_1803_, v_a_u2087_1804_, v_a_u2088_1805_, v_a_u2089_1806_, v_a_u2081_u2080_1807_);
v___x_1812_ = lean_apply_4(v_toBind_1809_, lean_box(0), lean_box(0), v___x_1811_, v___f_1810_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081(lean_object* v_m_1813_, lean_object* v_inst_1814_, lean_object* v_inst_1815_, lean_object* v_f_1816_, lean_object* v_a_u2081_1817_, lean_object* v_a_u2082_1818_, lean_object* v_a_u2083_1819_, lean_object* v_a_u2084_1820_, lean_object* v_a_u2085_1821_, lean_object* v_a_u2086_1822_, lean_object* v_a_u2087_1823_, lean_object* v_a_u2088_1824_, lean_object* v_a_u2089_1825_, lean_object* v_a_u2081_u2080_1826_, lean_object* v_a_u2081_u2081_1827_){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_Meta_Sym_Internal_mkAppS_u2081_u2081___redArg(v_inst_1814_, v_inst_1815_, v_f_1816_, v_a_u2081_1817_, v_a_u2082_1818_, v_a_u2083_1819_, v_a_u2084_1820_, v_a_u2085_1821_, v_a_u2086_1822_, v_a_u2087_1823_, v_a_u2088_1824_, v_a_u2089_1825_, v_a_u2081_u2080_1826_, v_a_u2081_u2081_1827_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0___boxed(lean_object* v_i_1829_, lean_object* v_inst_1830_, lean_object* v_inst_1831_, lean_object* v_args_1832_, lean_object* v_endIdx_1833_, lean_object* v_____do__lift_1834_){
_start:
{
lean_object* v_res_1835_; 
v_res_1835_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0(v_i_1829_, v_inst_1830_, v_inst_1831_, v_args_1832_, v_endIdx_1833_, v_____do__lift_1834_);
lean_dec(v_i_1829_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(lean_object* v_inst_1836_, lean_object* v_inst_1837_, lean_object* v_args_1838_, lean_object* v_endIdx_1839_, lean_object* v_b_1840_, lean_object* v_i_1841_){
_start:
{
lean_object* v_toApplicative_1842_; lean_object* v_toBind_1843_; lean_object* v_toPure_1844_; uint8_t v___x_1845_; 
v_toApplicative_1842_ = lean_ctor_get(v_inst_1837_, 0);
v_toBind_1843_ = lean_ctor_get(v_inst_1837_, 1);
lean_inc(v_toBind_1843_);
v_toPure_1844_ = lean_ctor_get(v_toApplicative_1842_, 1);
v___x_1845_ = lean_nat_dec_le(v_endIdx_1839_, v_i_1841_);
if (v___x_1845_ == 0)
{
lean_object* v___f_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
lean_inc_ref(v_args_1838_);
lean_inc_ref(v_inst_1837_);
lean_inc_ref(v_inst_1836_);
lean_inc(v_i_1841_);
v___f_1846_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1846_, 0, v_i_1841_);
lean_closure_set(v___f_1846_, 1, v_inst_1836_);
lean_closure_set(v___f_1846_, 2, v_inst_1837_);
lean_closure_set(v___f_1846_, 3, v_args_1838_);
lean_closure_set(v___f_1846_, 4, v_endIdx_1839_);
v___x_1847_ = l_Lean_instInhabitedExpr;
v___x_1848_ = lean_array_get(v___x_1847_, v_args_1838_, v_i_1841_);
lean_dec(v_i_1841_);
lean_dec_ref(v_args_1838_);
v___x_1849_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1836_, v_inst_1837_, v_b_1840_, v___x_1848_);
v___x_1850_ = lean_apply_4(v_toBind_1843_, lean_box(0), lean_box(0), v___x_1849_, v___f_1846_);
return v___x_1850_;
}
else
{
lean_object* v___x_1851_; 
lean_inc(v_toPure_1844_);
lean_dec(v_toBind_1843_);
lean_dec(v_i_1841_);
lean_dec(v_endIdx_1839_);
lean_dec_ref(v_args_1838_);
lean_dec_ref(v_inst_1837_);
lean_dec_ref(v_inst_1836_);
v___x_1851_ = lean_apply_2(v_toPure_1844_, lean_box(0), v_b_1840_);
return v___x_1851_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg___lam__0(lean_object* v_i_1852_, lean_object* v_inst_1853_, lean_object* v_inst_1854_, lean_object* v_args_1855_, lean_object* v_endIdx_1856_, lean_object* v_____do__lift_1857_){
_start:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1858_ = lean_unsigned_to_nat(1u);
v___x_1859_ = lean_nat_add(v_i_1852_, v___x_1858_);
v___x_1860_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1853_, v_inst_1854_, v_args_1855_, v_endIdx_1856_, v_____do__lift_1857_, v___x_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go(lean_object* v_m_1861_, lean_object* v_inst_1862_, lean_object* v_inst_1863_, lean_object* v_args_1864_, lean_object* v_endIdx_1865_, lean_object* v_b_1866_, lean_object* v_i_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1862_, v_inst_1863_, v_args_1864_, v_endIdx_1865_, v_b_1866_, v_i_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRangeS___redArg(lean_object* v_inst_1869_, lean_object* v_inst_1870_, lean_object* v_f_1871_, lean_object* v_beginIdx_1872_, lean_object* v_endIdx_1873_, lean_object* v_args_1874_){
_start:
{
lean_object* v___x_1875_; 
v___x_1875_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1869_, v_inst_1870_, v_args_1874_, v_endIdx_1873_, v_f_1871_, v_beginIdx_1872_);
return v___x_1875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRangeS(lean_object* v_m_1876_, lean_object* v_inst_1877_, lean_object* v_inst_1878_, lean_object* v_f_1879_, lean_object* v_beginIdx_1880_, lean_object* v_endIdx_1881_, lean_object* v_args_1882_){
_start:
{
lean_object* v___x_1883_; 
v___x_1883_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1877_, v_inst_1878_, v_args_1882_, v_endIdx_1881_, v_f_1879_, v_beginIdx_1880_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___redArg(lean_object* v_inst_1884_, lean_object* v_inst_1885_, lean_object* v_f_1886_, lean_object* v_args_1887_){
_start:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1888_ = lean_unsigned_to_nat(0u);
v___x_1889_ = lean_array_get_size(v_args_1887_);
v___x_1890_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___redArg(v_inst_1884_, v_inst_1885_, v_args_1887_, v___x_1889_, v_f_1886_, v___x_1888_);
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS(lean_object* v_m_1891_, lean_object* v_inst_1892_, lean_object* v_inst_1893_, lean_object* v_f_1894_, lean_object* v_args_1895_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Lean_Meta_Sym_Internal_mkAppNS___redArg(v_inst_1892_, v_inst_1893_, v_f_1894_, v_args_1895_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0___boxed(lean_object* v_inst_1897_, lean_object* v_inst_1898_, lean_object* v_revArgs_1899_, lean_object* v_start_1900_, lean_object* v_i_1901_, lean_object* v_____do__lift_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0(v_inst_1897_, v_inst_1898_, v_revArgs_1899_, v_start_1900_, v_i_1901_, v_____do__lift_1902_);
lean_dec(v_i_1901_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(lean_object* v_inst_1904_, lean_object* v_inst_1905_, lean_object* v_revArgs_1906_, lean_object* v_start_1907_, lean_object* v_b_1908_, lean_object* v_i_1909_){
_start:
{
lean_object* v_toApplicative_1910_; lean_object* v_toBind_1911_; lean_object* v_toPure_1912_; uint8_t v___x_1913_; 
v_toApplicative_1910_ = lean_ctor_get(v_inst_1905_, 0);
v_toBind_1911_ = lean_ctor_get(v_inst_1905_, 1);
lean_inc(v_toBind_1911_);
v_toPure_1912_ = lean_ctor_get(v_toApplicative_1910_, 1);
v___x_1913_ = lean_nat_dec_le(v_i_1909_, v_start_1907_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v_i_1916_; lean_object* v___f_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1914_ = l_Lean_instInhabitedExpr;
v___x_1915_ = lean_unsigned_to_nat(1u);
v_i_1916_ = lean_nat_sub(v_i_1909_, v___x_1915_);
lean_inc(v_i_1916_);
lean_inc_ref(v_revArgs_1906_);
lean_inc_ref(v_inst_1905_);
lean_inc_ref(v_inst_1904_);
v___f_1917_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1917_, 0, v_inst_1904_);
lean_closure_set(v___f_1917_, 1, v_inst_1905_);
lean_closure_set(v___f_1917_, 2, v_revArgs_1906_);
lean_closure_set(v___f_1917_, 3, v_start_1907_);
lean_closure_set(v___f_1917_, 4, v_i_1916_);
v___x_1918_ = lean_array_get(v___x_1914_, v_revArgs_1906_, v_i_1916_);
lean_dec(v_i_1916_);
lean_dec_ref(v_revArgs_1906_);
v___x_1919_ = l_Lean_Meta_Sym_Internal_mkAppS___redArg(v_inst_1904_, v_inst_1905_, v_b_1908_, v___x_1918_);
v___x_1920_ = lean_apply_4(v_toBind_1911_, lean_box(0), lean_box(0), v___x_1919_, v___f_1917_);
return v___x_1920_;
}
else
{
lean_object* v___x_1921_; 
lean_inc(v_toPure_1912_);
lean_dec(v_toBind_1911_);
lean_dec(v_start_1907_);
lean_dec_ref(v_revArgs_1906_);
lean_dec_ref(v_inst_1905_);
lean_dec_ref(v_inst_1904_);
v___x_1921_ = lean_apply_2(v_toPure_1912_, lean_box(0), v_b_1908_);
return v___x_1921_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___lam__0(lean_object* v_inst_1922_, lean_object* v_inst_1923_, lean_object* v_revArgs_1924_, lean_object* v_start_1925_, lean_object* v_i_1926_, lean_object* v_____do__lift_1927_){
_start:
{
lean_object* v___x_1928_; 
v___x_1928_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1922_, v_inst_1923_, v_revArgs_1924_, v_start_1925_, v_____do__lift_1927_, v_i_1926_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg___boxed(lean_object* v_inst_1929_, lean_object* v_inst_1930_, lean_object* v_revArgs_1931_, lean_object* v_start_1932_, lean_object* v_b_1933_, lean_object* v_i_1934_){
_start:
{
lean_object* v_res_1935_; 
v_res_1935_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1929_, v_inst_1930_, v_revArgs_1931_, v_start_1932_, v_b_1933_, v_i_1934_);
lean_dec(v_i_1934_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go(lean_object* v_m_1936_, lean_object* v_inst_1937_, lean_object* v_inst_1938_, lean_object* v_revArgs_1939_, lean_object* v_start_1940_, lean_object* v_b_1941_, lean_object* v_i_1942_){
_start:
{
lean_object* v___x_1943_; 
v___x_1943_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1937_, v_inst_1938_, v_revArgs_1939_, v_start_1940_, v_b_1941_, v_i_1942_);
return v___x_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___boxed(lean_object* v_m_1944_, lean_object* v_inst_1945_, lean_object* v_inst_1946_, lean_object* v_revArgs_1947_, lean_object* v_start_1948_, lean_object* v_b_1949_, lean_object* v_i_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go(v_m_1944_, v_inst_1945_, v_inst_1946_, v_revArgs_1947_, v_start_1948_, v_b_1949_, v_i_1950_);
lean_dec(v_i_1950_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg(lean_object* v_inst_1952_, lean_object* v_inst_1953_, lean_object* v_f_1954_, lean_object* v_beginIdx_1955_, lean_object* v_endIdx_1956_, lean_object* v_revArgs_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1952_, v_inst_1953_, v_revArgs_1957_, v_beginIdx_1955_, v_f_1954_, v_endIdx_1956_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg___boxed(lean_object* v_inst_1959_, lean_object* v_inst_1960_, lean_object* v_f_1961_, lean_object* v_beginIdx_1962_, lean_object* v_endIdx_1963_, lean_object* v_revArgs_1964_){
_start:
{
lean_object* v_res_1965_; 
v_res_1965_ = l_Lean_Meta_Sym_Internal_mkAppRevRangeS___redArg(v_inst_1959_, v_inst_1960_, v_f_1961_, v_beginIdx_1962_, v_endIdx_1963_, v_revArgs_1964_);
lean_dec(v_endIdx_1963_);
return v_res_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS(lean_object* v_m_1966_, lean_object* v_inst_1967_, lean_object* v_inst_1968_, lean_object* v_f_1969_, lean_object* v_beginIdx_1970_, lean_object* v_endIdx_1971_, lean_object* v_revArgs_1972_){
_start:
{
lean_object* v___x_1973_; 
v___x_1973_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1967_, v_inst_1968_, v_revArgs_1972_, v_beginIdx_1970_, v_f_1969_, v_endIdx_1971_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevRangeS___boxed(lean_object* v_m_1974_, lean_object* v_inst_1975_, lean_object* v_inst_1976_, lean_object* v_f_1977_, lean_object* v_beginIdx_1978_, lean_object* v_endIdx_1979_, lean_object* v_revArgs_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l_Lean_Meta_Sym_Internal_mkAppRevRangeS(v_m_1974_, v_inst_1975_, v_inst_1976_, v_f_1977_, v_beginIdx_1978_, v_endIdx_1979_, v_revArgs_1980_);
lean_dec(v_endIdx_1979_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS___redArg(lean_object* v_inst_1982_, lean_object* v_inst_1983_, lean_object* v_f_1984_, lean_object* v_revArgs_1985_){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1986_ = lean_unsigned_to_nat(0u);
v___x_1987_ = lean_array_get_size(v_revArgs_1985_);
v___x_1988_ = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___redArg(v_inst_1982_, v_inst_1983_, v_revArgs_1985_, v___x_1986_, v_f_1984_, v___x_1987_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS(lean_object* v_m_1989_, lean_object* v_inst_1990_, lean_object* v_inst_1991_, lean_object* v_f_1992_, lean_object* v_revArgs_1993_){
_start:
{
lean_object* v___x_1994_; 
v___x_1994_ = l_Lean_Meta_Sym_Internal_mkAppRevS___redArg(v_inst_1990_, v_inst_1991_, v_f_1992_, v_revArgs_1993_);
return v___x_1994_;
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
