// Lean compiler output
// Module: Lean.Meta.BinderNameHint
// Imports: public import Lean.Meta.Basic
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
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MonadCacheT_instMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_Lean_Core_instInhabitedCoreM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_hasBinderNameHint___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "binderNameHint"};
static const lean_object* l_Lean_Expr_hasBinderNameHint___lam__0___closed__0 = (const lean_object*)&l_Lean_Expr_hasBinderNameHint___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Expr_hasBinderNameHint___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_hasBinderNameHint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 69, 86, 160, 190, 96, 121, 153)}};
static const lean_object* l_Lean_Expr_hasBinderNameHint___lam__0___closed__1 = (const lean_object*)&l_Lean_Expr_hasBinderNameHint___lam__0___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_hasBinderNameHint___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasBinderNameHint___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Expr_hasBinderNameHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hasBinderNameHint___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Expr_hasBinderNameHint___closed__0 = (const lean_object*)&l_Lean_Expr_hasBinderNameHint___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Expr_hasBinderNameHint(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_hasBinderNameHint___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_enterScope(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Meta.BinderNameHint"};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__0 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__0_value;
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "_private.Lean.Meta.BinderNameHint.0.Lean.exitScope"};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__1 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__1_value;
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "assertion violation: xs.size > 0\n    "};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__2 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_rememberName_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "_private.Lean.Meta.BinderNameHint.0.Lean.rememberName"};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__0 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__0_value;
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "assertion violation: xs.size > bidx\n    "};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__1 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instInhabitedCoreM___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "_private.Lean.Meta.BinderNameHint.0.Lean.makeFresh"};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__0 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.BinderNameHint.0.Lean.Expr.resolveBinderNameHint.go"};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "assertion violation: xs.size > bidx\n          "};
static const lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_resolveBinderNameHint___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_resolveBinderNameHint___closed__0;
static lean_once_cell_t l_Lean_Expr_resolveBinderNameHint___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_resolveBinderNameHint___closed__1;
static const lean_array_object l_Lean_Expr_resolveBinderNameHint___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Expr_resolveBinderNameHint___closed__2 = (const lean_object*)&l_Lean_Expr_resolveBinderNameHint___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_resolveBinderNameHint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_resolveBinderNameHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_hasBinderNameHint___lam__0(lean_object* v_e_4_){
_start:
{
lean_object* v___x_5_; uint8_t v___x_6_; 
v___x_5_ = ((lean_object*)(l_Lean_Expr_hasBinderNameHint___lam__0___closed__1));
v___x_6_ = l_Lean_Expr_isConstOf(v_e_4_, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasBinderNameHint___lam__0___boxed(lean_object* v_e_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_Lean_Expr_hasBinderNameHint___lam__0(v_e_7_);
lean_dec_ref(v_e_7_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_hasBinderNameHint(lean_object* v_e_11_){
_start:
{
lean_object* v___f_12_; lean_object* v___x_13_; 
v___f_12_ = ((lean_object*)(l_Lean_Expr_hasBinderNameHint___closed__0));
v___x_13_ = lean_find_expr(v___f_12_, v_e_11_);
if (!lean_is_scalar(v___x_13_))
{
uint8_t v___x_15_; 
lean_dec_ref_known(v___x_13_, 1);
v___x_15_ = 1;
return v___x_15_;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = 0;
return v___x_14_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_hasBinderNameHint___boxed(lean_object* v_e_16_){
_start:
{
uint8_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_Lean_Expr_hasBinderNameHint(v_e_16_);
lean_dec_ref(v_e_16_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_enterScope(lean_object* v_name_19_, lean_object* v_xs_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lean_array_push(v_xs_20_, v_name_19_);
return v___x_21_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0(void){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = l_Array_instInhabited___redArg();
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0(lean_object* v_msg_23_){
_start:
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_24_ = lean_box(0);
v___x_25_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0);
v___x_26_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_26_, 0, v___x_24_);
lean_ctor_set(v___x_26_, 1, v___x_25_);
v___x_27_ = lean_panic_fn_borrowed(v___x_26_, v_msg_23_);
lean_dec_ref_known(v___x_26_, 2);
return v___x_27_;
}
}
static lean_object* _init_l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__3(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_31_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__2));
v___x_32_ = lean_unsigned_to_nat(4u);
v___x_33_ = lean_unsigned_to_nat(26u);
v___x_34_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__1));
v___x_35_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__0));
v___x_36_ = l_mkPanicMessageWithDecl(v___x_35_, v___x_34_, v___x_33_, v___x_32_, v___x_31_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope(lean_object* v_xs_37_){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_38_ = lean_unsigned_to_nat(0u);
v___x_39_ = lean_array_get_size(v_xs_37_);
v___x_40_ = lean_nat_dec_lt(v___x_38_, v___x_39_);
if (v___x_40_ == 0)
{
lean_object* v___x_41_; lean_object* v___x_42_; 
lean_dec_ref(v_xs_37_);
v___x_41_ = lean_obj_once(&l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__3, &l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__3_once, _init_l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__3);
v___x_42_ = l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0(v___x_41_);
return v___x_42_;
}
else
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_43_ = lean_box(0);
v___x_44_ = lean_unsigned_to_nat(1u);
v___x_45_ = lean_nat_sub(v___x_39_, v___x_44_);
v___x_46_ = lean_array_get(v___x_43_, v_xs_37_, v___x_45_);
lean_dec(v___x_45_);
v___x_47_ = lean_array_pop(v_xs_37_);
v___x_48_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_48_, 0, v___x_46_);
lean_ctor_set(v___x_48_, 1, v___x_47_);
return v___x_48_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_rememberName_spec__0(lean_object* v_msg_49_){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_exitScope_spec__0___closed__0);
v___x_51_ = lean_panic_fn_borrowed(v___x_50_, v_msg_49_);
return v___x_51_;
}
}
static lean_object* _init_l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__2(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_54_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__1));
v___x_55_ = lean_unsigned_to_nat(4u);
v___x_56_ = lean_unsigned_to_nat(30u);
v___x_57_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__0));
v___x_58_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__0));
v___x_59_ = l_mkPanicMessageWithDecl(v___x_58_, v___x_57_, v___x_56_, v___x_55_, v___x_54_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName(lean_object* v_bidx_60_, lean_object* v_name_61_, lean_object* v_xs_62_){
_start:
{
lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_63_ = lean_array_get_size(v_xs_62_);
v___x_64_ = lean_nat_dec_lt(v_bidx_60_, v___x_63_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; lean_object* v___x_66_; 
lean_dec_ref(v_xs_62_);
lean_dec(v_name_61_);
v___x_65_ = lean_obj_once(&l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__2, &l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__2_once, _init_l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__2);
v___x_66_ = l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_rememberName_spec__0(v___x_65_);
return v___x_66_;
}
else
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_67_ = lean_nat_sub(v___x_63_, v_bidx_60_);
v___x_68_ = lean_unsigned_to_nat(1u);
v___x_69_ = lean_nat_sub(v___x_67_, v___x_68_);
lean_dec(v___x_67_);
v___x_70_ = lean_array_set(v_xs_62_, v___x_69_, v_name_61_);
lean_dec(v___x_69_);
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___boxed(lean_object* v_bidx_71_, lean_object* v_name_72_, lean_object* v_xs_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName(v_bidx_71_, v_name_72_, v_xs_73_);
lean_dec(v_bidx_71_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0(lean_object* v_msg_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
lean_object* v___f_80_; lean_object* v___x_189__overap_81_; lean_object* v___x_82_; 
v___f_80_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0___closed__0));
v___x_189__overap_81_ = lean_panic_fn_borrowed(v___f_80_, v_msg_76_);
lean_inc(v___y_78_);
lean_inc_ref(v___y_77_);
v___x_82_ = lean_apply_3(v___x_189__overap_81_, v___y_77_, v___y_78_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_82_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_82_);
lean_dec_ref(v___x_82_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0___boxed(lean_object* v_msg_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v_res_87_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0(v_msg_83_, v___y_84_, v___y_85_);
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
return v_res_87_;
}
}
static lean_object* _init_l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__1(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_89_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName___closed__1));
v___x_90_ = lean_unsigned_to_nat(4u);
v___x_91_ = lean_unsigned_to_nat(34u);
v___x_92_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__0));
v___x_93_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__0));
v___x_94_ = l_mkPanicMessageWithDecl(v___x_93_, v___x_92_, v___x_91_, v___x_90_, v___x_89_);
return v___x_94_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh(lean_object* v_bidx_95_, lean_object* v_xs_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v___x_100_; uint8_t v___x_101_; 
v___x_100_ = lean_array_get_size(v_xs_96_);
v___x_101_ = lean_nat_dec_lt(v_bidx_95_, v___x_100_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; 
lean_dec_ref(v_xs_96_);
v___x_102_ = lean_obj_once(&l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__1, &l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__1_once, _init_l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___closed__1);
return l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_makeFresh_spec__0(v___x_102_, v_a_97_, v_a_98_);
}
else
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v_name_109_; lean_object* v___y_110_; uint8_t v___y_111_; 
v___x_105_ = lean_box(0);
v___x_106_ = lean_nat_sub(v___x_100_, v_bidx_95_);
v___x_107_ = lean_unsigned_to_nat(1u);
v___x_108_ = lean_nat_sub(v___x_106_, v___x_107_);
lean_dec(v___x_106_);
v_name_109_ = lean_array_get_borrowed(v___x_105_, v_xs_96_, v___x_108_);
lean_inc(v_name_109_);
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v_name_109_, v_a_97_, v_a_98_);
v___y_110_ = _res.v0;
v___y_111_ = _res.v1;
}
if (v___y_111_ == 0)
{
lean_object* v___x_112_; uint8_t v_tag_113_; 
v___x_112_ = lean_array_set(v_xs_96_, v___x_108_, v___y_110_);
lean_dec(v___x_108_);
v_tag_113_ = 0;
struct lean_results_1 _res = {v___x_112_, v_tag_113_};
return _res;
}
else
{
uint8_t v_tag_114_; 
lean_dec(v___x_108_);
lean_dec_ref(v_xs_96_);
v_tag_114_ = 1;
struct lean_results_1 _res = {v___y_110_, v_tag_114_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh___boxed(lean_object* v_bidx_115_, lean_object* v_xs_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_makeFresh(v_bidx_115_, v_xs_116_, v_a_117_, v_a_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_bidx_115_);
return v_res_120_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__0(void){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = l_instMonadEIO___redArg();
return v___x_121_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2(lean_object* v_msg_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v_toApplicative_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_179_; 
v___x_132_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__0, &l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__0);
v___x_133_ = l_StateRefT_x27_instMonad___redArg(v___x_132_);
v_toApplicative_134_ = lean_ctor_get(v___x_133_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v___x_133_);
if (v_isSharedCheck_179_ == 0)
{
lean_object* v_unused_180_; 
v_unused_180_ = lean_ctor_get(v___x_133_, 1);
lean_dec(v_unused_180_);
v___x_136_ = v___x_133_;
v_isShared_137_ = v_isSharedCheck_179_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_toApplicative_134_);
lean_dec(v___x_133_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_179_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v_toFunctor_138_; lean_object* v_toSeq_139_; lean_object* v_toSeqLeft_140_; lean_object* v_toSeqRight_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_177_; 
v_toFunctor_138_ = lean_ctor_get(v_toApplicative_134_, 0);
v_toSeq_139_ = lean_ctor_get(v_toApplicative_134_, 2);
v_toSeqLeft_140_ = lean_ctor_get(v_toApplicative_134_, 3);
v_toSeqRight_141_ = lean_ctor_get(v_toApplicative_134_, 4);
v_isSharedCheck_177_ = !lean_is_exclusive(v_toApplicative_134_);
if (v_isSharedCheck_177_ == 0)
{
lean_object* v_unused_178_; 
v_unused_178_ = lean_ctor_get(v_toApplicative_134_, 1);
lean_dec(v_unused_178_);
v___x_143_ = v_toApplicative_134_;
v_isShared_144_ = v_isSharedCheck_177_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_toSeqRight_141_);
lean_inc(v_toSeqLeft_140_);
lean_inc(v_toSeq_139_);
lean_inc(v_toFunctor_138_);
lean_dec(v_toApplicative_134_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_177_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___f_145_; lean_object* v___f_146_; lean_object* v___f_147_; lean_object* v___f_148_; lean_object* v___x_149_; lean_object* v___f_150_; lean_object* v___f_151_; lean_object* v___f_152_; lean_object* v___x_154_; 
v___f_145_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__1));
v___f_146_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__2));
lean_inc_ref(v_toFunctor_138_);
v___f_147_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_147_, 0, v_toFunctor_138_);
v___f_148_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_148_, 0, v_toFunctor_138_);
v___x_149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_149_, 0, v___f_147_);
lean_ctor_set(v___x_149_, 1, v___f_148_);
v___f_150_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_150_, 0, v_toSeqRight_141_);
v___f_151_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_151_, 0, v_toSeqLeft_140_);
v___f_152_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_152_, 0, v_toSeq_139_);
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 4, v___f_150_);
lean_ctor_set(v___x_143_, 3, v___f_151_);
lean_ctor_set(v___x_143_, 2, v___f_152_);
lean_ctor_set(v___x_143_, 1, v___f_145_);
lean_ctor_set(v___x_143_, 0, v___x_149_);
v___x_154_ = v___x_143_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_149_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v___f_145_);
lean_ctor_set(v_reuseFailAlloc_176_, 2, v___f_152_);
lean_ctor_set(v_reuseFailAlloc_176_, 3, v___f_151_);
lean_ctor_set(v_reuseFailAlloc_176_, 4, v___f_150_);
v___x_154_ = v_reuseFailAlloc_176_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
lean_object* v___x_156_; 
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 1, v___f_146_);
lean_ctor_set(v___x_136_, 0, v___x_154_);
v___x_156_ = v___x_136_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_154_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v___f_146_);
v___x_156_ = v_reuseFailAlloc_175_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___f_160_; lean_object* v___f_161_; lean_object* v___f_162_; lean_object* v___f_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_8179__overap_173_; lean_object* v___x_174_; 
v___x_157_ = lean_box(0);
v___x_158_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__3));
v___x_159_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___closed__4));
lean_inc_ref_n(v___x_156_, 6);
v___f_160_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_160_, 0, v___x_156_);
v___f_161_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_161_, 0, v___x_156_);
v___f_162_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_162_, 0, v___x_156_);
v___f_163_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_163_, 0, v___x_156_);
v___x_164_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_164_, 0, lean_box(0));
lean_closure_set(v___x_164_, 1, lean_box(0));
lean_closure_set(v___x_164_, 2, v___x_156_);
v___x_165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
lean_ctor_set(v___x_165_, 1, v___f_160_);
v___x_166_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_166_, 0, lean_box(0));
lean_closure_set(v___x_166_, 1, lean_box(0));
lean_closure_set(v___x_166_, 2, v___x_156_);
v___x_167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_167_, 0, v___x_165_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
lean_ctor_set(v___x_167_, 2, v___f_161_);
lean_ctor_set(v___x_167_, 3, v___f_162_);
lean_ctor_set(v___x_167_, 4, v___f_163_);
v___x_168_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_168_, 0, lean_box(0));
lean_closure_set(v___x_168_, 1, lean_box(0));
lean_closure_set(v___x_168_, 2, v___x_156_);
v___x_169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_169_, 0, v___x_167_);
lean_ctor_set(v___x_169_, 1, v___x_168_);
v___x_170_ = l_Lean_MonadCacheT_instMonad___redArg(v___x_157_, v___x_158_, v___x_159_, v___x_169_);
v___x_171_ = l_Lean_instInhabitedExpr;
v___x_172_ = l_instInhabitedOfMonad___redArg(v___x_170_, v___x_171_);
v___x_8179__overap_173_ = lean_panic_fn_borrowed(v___x_172_, v_msg_126_);
lean_dec(v___x_172_);
lean_inc(v___y_130_);
lean_inc_ref(v___y_129_);
lean_inc(v___y_127_);
v___x_174_ = lean_apply_5(v___x_8179__overap_173_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_174_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_174_);
lean_dec_ref(v___x_174_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2___boxed(lean_object* v_msg_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2(v_msg_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
lean_dec(v___y_182_);
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0(lean_object* v_fst_188_, lean_object* v_____r_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v___x_195_; uint8_t v_tag_196_; 
v___x_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_195_, 0, v_fst_188_);
lean_ctor_set(v___x_195_, 1, v___y_191_);
v_tag_196_ = 0;
struct lean_results_1 _res = {v___x_195_, v_tag_196_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0___boxed(lean_object* v_fst_197_, lean_object* v_____r_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0(v_fst_197_, v_____r_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v___y_199_);
return v_res_204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__1(lean_object* v___f_205_, lean_object* v_bidx_206_, lean_object* v_n_207_, lean_object* v_binderType_208_, lean_object* v_body_209_, uint8_t v_binderInfo_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_216_ = lean_box(0);
v___x_217_ = l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName(v_bidx_206_, v_n_207_, v___y_212_);
lean_inc(v___y_214_);
lean_inc_ref(v___y_213_);
lean_inc(v___y_211_);
v___x_218_ = lean_apply_6(v___f_205_, v___x_216_, v___y_211_, v___x_217_, v___y_213_, v___y_214_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_218_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_218_);
lean_dec_ref(v___x_218_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__1___boxed(lean_object* v___f_219_, lean_object* v_bidx_220_, lean_object* v_n_221_, lean_object* v_binderType_222_, lean_object* v_body_223_, lean_object* v_binderInfo_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
uint8_t v_binderInfo_8658__boxed_230_; lean_object* v_res_231_; 
v_binderInfo_8658__boxed_230_ = lean_unbox(v_binderInfo_224_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__1(v___f_219_, v_bidx_220_, v_n_221_, v_binderType_222_, v_body_223_, v_binderInfo_8658__boxed_230_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_225_);
lean_dec_ref(v_body_223_);
lean_dec_ref(v_binderType_222_);
lean_dec(v_bidx_220_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_232_, lean_object* v_x_233_){
_start:
{
if (!lean_is_scalar(v_x_233_))
{
lean_object* v_key_234_; lean_object* v_value_235_; lean_object* v_tail_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_259_; 
v_key_234_ = lean_ctor_get(v_x_233_, 0);
v_value_235_ = lean_ctor_get(v_x_233_, 1);
v_tail_236_ = lean_ctor_get(v_x_233_, 2);
v_isSharedCheck_259_ = !lean_is_exclusive(v_x_233_);
if (v_isSharedCheck_259_ == 0)
{
v___x_238_ = v_x_233_;
v_isShared_239_ = v_isSharedCheck_259_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_tail_236_);
lean_inc(v_value_235_);
lean_inc(v_key_234_);
lean_dec(v_x_233_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_259_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v___x_243_; uint64_t v_fold_244_; uint64_t v___x_245_; uint64_t v___x_246_; uint64_t v___x_247_; size_t v___x_248_; size_t v___x_249_; size_t v___x_250_; size_t v___x_251_; size_t v___x_252_; lean_object* v___x_253_; lean_object* v___x_255_; 
v___x_240_ = lean_array_get_size(v_x_232_);
v___x_241_ = l_Lean_ExprStructEq_hash(v_key_234_);
v___x_242_ = 32ULL;
v___x_243_ = lean_uint64_shift_right(v___x_241_, v___x_242_);
v_fold_244_ = lean_uint64_xor(v___x_241_, v___x_243_);
v___x_245_ = 16ULL;
v___x_246_ = lean_uint64_shift_right(v_fold_244_, v___x_245_);
v___x_247_ = lean_uint64_xor(v_fold_244_, v___x_246_);
v___x_248_ = lean_uint64_to_usize(v___x_247_);
v___x_249_ = lean_usize_of_nat(v___x_240_);
v___x_250_ = ((size_t)1ULL);
v___x_251_ = lean_usize_sub(v___x_249_, v___x_250_);
v___x_252_ = lean_usize_land(v___x_248_, v___x_251_);
v___x_253_ = lean_array_uget_borrowed(v_x_232_, v___x_252_);
lean_inc(v___x_253_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 2, v___x_253_);
v___x_255_ = v___x_238_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_key_234_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_value_235_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v___x_253_);
v___x_255_ = v_reuseFailAlloc_258_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
lean_object* v___x_256_; 
v___x_256_ = lean_array_uset(v_x_232_, v___x_252_, v___x_255_);
v_x_232_ = v___x_256_;
v_x_233_ = v_tail_236_;
goto _start;
}
}
}
else
{
return v_x_232_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3___redArg(lean_object* v_i_260_, lean_object* v_source_261_, lean_object* v_target_262_){
_start:
{
lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_263_ = lean_array_get_size(v_source_261_);
v___x_264_ = lean_nat_dec_lt(v_i_260_, v___x_263_);
if (v___x_264_ == 0)
{
lean_dec_ref(v_source_261_);
lean_dec(v_i_260_);
return v_target_262_;
}
else
{
lean_object* v_xs_265_; lean_object* v_es_266_; lean_object* v___x_267_; lean_object* v_source_268_; lean_object* v_target_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v_xs_265_ = lean_ensure_exclusive_array(v_source_261_);
v_es_266_ = lean_array_fget_borrowed(v_xs_265_, v_i_260_);
v___x_267_ = lean_box(0);
v_source_268_ = lean_array_fset_exclusive_no_dec(v_xs_265_, v_i_260_, v___x_267_);
v_target_269_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3_spec__5___redArg(v_target_262_, v_es_266_);
v___x_270_ = lean_unsigned_to_nat(1u);
v___x_271_ = lean_nat_add(v_i_260_, v___x_270_);
lean_dec(v_i_260_);
v_i_260_ = v___x_271_;
v_source_261_ = v_source_268_;
v_target_262_ = v_target_269_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1___redArg(lean_object* v_data_273_){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v_nbuckets_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_274_ = lean_array_get_size(v_data_273_);
v___x_275_ = lean_unsigned_to_nat(2u);
v_nbuckets_276_ = lean_nat_mul(v___x_274_, v___x_275_);
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_box(0);
v___x_279_ = lean_mk_array(v_nbuckets_276_, v___x_278_);
v___x_280_ = lean_array_propagate_mark(v_data_273_, v___x_279_);
v___x_281_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3___redArg(v___x_277_, v_data_273_, v___x_280_);
return v___x_281_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___redArg(lean_object* v_a_282_, lean_object* v_x_283_){
_start:
{
if (!lean_is_scalar(v_x_283_))
{
lean_object* v_key_285_; lean_object* v_tail_286_; uint8_t v___x_287_; 
v_key_285_ = lean_ctor_get(v_x_283_, 0);
v_tail_286_ = lean_ctor_get(v_x_283_, 2);
v___x_287_ = l_Lean_ExprStructEq_beq(v_key_285_, v_a_282_);
if (v___x_287_ == 0)
{
v_x_283_ = v_tail_286_;
goto _start;
}
else
{
return v___x_287_;
}
}
else
{
uint8_t v___x_284_; 
v___x_284_ = 0;
return v___x_284_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_289_, lean_object* v_x_290_){
_start:
{
uint8_t v_res_291_; lean_object* v_r_292_; 
v_res_291_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___redArg(v_a_289_, v_x_290_);
lean_dec(v_x_290_);
lean_dec_ref(v_a_289_);
v_r_292_ = lean_box(v_res_291_);
return v_r_292_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__2___redArg(lean_object* v_a_293_, lean_object* v_b_294_, lean_object* v_x_295_){
_start:
{
if (!lean_is_scalar(v_x_295_))
{
lean_object* v_key_296_; lean_object* v_value_297_; lean_object* v_tail_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_310_; 
v_key_296_ = lean_ctor_get(v_x_295_, 0);
v_value_297_ = lean_ctor_get(v_x_295_, 1);
v_tail_298_ = lean_ctor_get(v_x_295_, 2);
v_isSharedCheck_310_ = !lean_is_exclusive(v_x_295_);
if (v_isSharedCheck_310_ == 0)
{
v___x_300_ = v_x_295_;
v_isShared_301_ = v_isSharedCheck_310_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_tail_298_);
lean_inc(v_value_297_);
lean_inc(v_key_296_);
lean_dec(v_x_295_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_310_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
uint8_t v___x_302_; 
v___x_302_ = l_Lean_ExprStructEq_beq(v_key_296_, v_a_293_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_305_; 
v___x_303_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__2___redArg(v_a_293_, v_b_294_, v_tail_298_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 2, v___x_303_);
v___x_305_ = v___x_300_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v_key_296_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_value_297_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v___x_303_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
else
{
lean_object* v___x_308_; 
lean_dec(v_value_297_);
lean_dec(v_key_296_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 1, v_b_294_);
lean_ctor_set(v___x_300_, 0, v_a_293_);
v___x_308_ = v___x_300_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_a_293_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_b_294_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v_tail_298_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
else
{
lean_dec(v_b_294_);
lean_dec_ref(v_a_293_);
return v_x_295_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0___redArg(lean_object* v_m_311_, lean_object* v_a_312_, lean_object* v_b_313_){
_start:
{
lean_object* v_size_314_; lean_object* v_buckets_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_358_; 
v_size_314_ = lean_ctor_get(v_m_311_, 0);
v_buckets_315_ = lean_ctor_get(v_m_311_, 1);
v_isSharedCheck_358_ = !lean_is_exclusive(v_m_311_);
if (v_isSharedCheck_358_ == 0)
{
v___x_317_ = v_m_311_;
v_isShared_318_ = v_isSharedCheck_358_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_buckets_315_);
lean_inc(v_size_314_);
lean_dec(v_m_311_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_358_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_319_; uint64_t v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v_fold_323_; uint64_t v___x_324_; uint64_t v___x_325_; uint64_t v___x_326_; size_t v___x_327_; size_t v___x_328_; size_t v___x_329_; size_t v___x_330_; size_t v___x_331_; lean_object* v_bkt_332_; uint8_t v___x_333_; 
v___x_319_ = lean_array_get_size(v_buckets_315_);
v___x_320_ = l_Lean_ExprStructEq_hash(v_a_312_);
v___x_321_ = 32ULL;
v___x_322_ = lean_uint64_shift_right(v___x_320_, v___x_321_);
v_fold_323_ = lean_uint64_xor(v___x_320_, v___x_322_);
v___x_324_ = 16ULL;
v___x_325_ = lean_uint64_shift_right(v_fold_323_, v___x_324_);
v___x_326_ = lean_uint64_xor(v_fold_323_, v___x_325_);
v___x_327_ = lean_uint64_to_usize(v___x_326_);
v___x_328_ = lean_usize_of_nat(v___x_319_);
v___x_329_ = ((size_t)1ULL);
v___x_330_ = lean_usize_sub(v___x_328_, v___x_329_);
v___x_331_ = lean_usize_land(v___x_327_, v___x_330_);
v_bkt_332_ = lean_array_uget_borrowed(v_buckets_315_, v___x_331_);
v___x_333_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___redArg(v_a_312_, v_bkt_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; lean_object* v_size_x27_335_; lean_object* v___x_336_; lean_object* v_buckets_x27_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_334_ = lean_unsigned_to_nat(1u);
v_size_x27_335_ = lean_nat_add(v_size_314_, v___x_334_);
lean_dec(v_size_314_);
lean_inc(v_bkt_332_);
v___x_336_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_336_, 0, v_a_312_);
lean_ctor_set(v___x_336_, 1, v_b_313_);
lean_ctor_set(v___x_336_, 2, v_bkt_332_);
v_buckets_x27_337_ = lean_array_uset(v_buckets_315_, v___x_331_, v___x_336_);
v___x_338_ = lean_unsigned_to_nat(4u);
v___x_339_ = lean_nat_mul(v_size_x27_335_, v___x_338_);
v___x_340_ = lean_unsigned_to_nat(3u);
v___x_341_ = lean_nat_div(v___x_339_, v___x_340_);
lean_dec(v___x_339_);
v___x_342_ = lean_array_get_size(v_buckets_x27_337_);
v___x_343_ = lean_nat_dec_le(v___x_341_, v___x_342_);
lean_dec(v___x_341_);
if (v___x_343_ == 0)
{
lean_object* v_val_344_; lean_object* v___x_346_; 
v_val_344_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1___redArg(v_buckets_x27_337_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v_val_344_);
lean_ctor_set(v___x_317_, 0, v_size_x27_335_);
v___x_346_ = v___x_317_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_size_x27_335_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_val_344_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
return v___x_346_;
}
}
else
{
lean_object* v___x_349_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v_buckets_x27_337_);
lean_ctor_set(v___x_317_, 0, v_size_x27_335_);
v___x_349_ = v___x_317_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_size_x27_335_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_buckets_x27_337_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
else
{
lean_object* v___x_351_; lean_object* v_buckets_x27_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_356_; 
lean_inc(v_bkt_332_);
v___x_351_ = lean_box(0);
v_buckets_x27_352_ = lean_array_uset(v_buckets_315_, v___x_331_, v___x_351_);
v___x_353_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__2___redArg(v_a_312_, v_b_313_, v_bkt_332_);
v___x_354_ = lean_array_uset(v_buckets_x27_352_, v___x_331_, v___x_353_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v___x_354_);
v___x_356_ = v___x_317_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_size_314_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v___x_354_);
v___x_356_ = v_reuseFailAlloc_357_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
return v___x_356_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___redArg(lean_object* v_a_359_, lean_object* v_x_360_){
_start:
{
if (!lean_is_scalar(v_x_360_))
{
lean_object* v_key_362_; lean_object* v_value_363_; lean_object* v_tail_364_; uint8_t v___x_365_; 
v_key_362_ = lean_ctor_get(v_x_360_, 0);
v_value_363_ = lean_ctor_get(v_x_360_, 1);
v_tail_364_ = lean_ctor_get(v_x_360_, 2);
v___x_365_ = l_Lean_ExprStructEq_beq(v_key_362_, v_a_359_);
if (v___x_365_ == 0)
{
v_x_360_ = v_tail_364_;
goto _start;
}
else
{
lean_object* v___x_367_; 
lean_inc(v_value_363_);
v___x_367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_367_, 0, v_value_363_);
return v___x_367_;
}
}
else
{
lean_object* v___x_361_; 
v___x_361_ = lean_box(0);
return v___x_361_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___redArg___boxed(lean_object* v_a_368_, lean_object* v_x_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___redArg(v_a_368_, v_x_369_);
lean_dec(v_x_369_);
lean_dec_ref(v_a_368_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___redArg(lean_object* v_m_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_buckets_373_; lean_object* v___x_374_; uint64_t v___x_375_; uint64_t v___x_376_; uint64_t v___x_377_; uint64_t v_fold_378_; uint64_t v___x_379_; uint64_t v___x_380_; uint64_t v___x_381_; size_t v___x_382_; size_t v___x_383_; size_t v___x_384_; size_t v___x_385_; size_t v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_buckets_373_ = lean_ctor_get(v_m_371_, 1);
v___x_374_ = lean_array_get_size(v_buckets_373_);
v___x_375_ = l_Lean_ExprStructEq_hash(v_a_372_);
v___x_376_ = 32ULL;
v___x_377_ = lean_uint64_shift_right(v___x_375_, v___x_376_);
v_fold_378_ = lean_uint64_xor(v___x_375_, v___x_377_);
v___x_379_ = 16ULL;
v___x_380_ = lean_uint64_shift_right(v_fold_378_, v___x_379_);
v___x_381_ = lean_uint64_xor(v_fold_378_, v___x_380_);
v___x_382_ = lean_uint64_to_usize(v___x_381_);
v___x_383_ = lean_usize_of_nat(v___x_374_);
v___x_384_ = ((size_t)1ULL);
v___x_385_ = lean_usize_sub(v___x_383_, v___x_384_);
v___x_386_ = lean_usize_land(v___x_382_, v___x_385_);
v___x_387_ = lean_array_uget_borrowed(v_buckets_373_, v___x_386_);
v___x_388_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___redArg(v_a_372_, v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___redArg___boxed(lean_object* v_m_389_, lean_object* v_a_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___redArg(v_m_389_, v_a_390_);
lean_dec_ref(v_a_390_);
lean_dec_ref(v_m_389_);
return v_res_391_;
}
}
static lean_object* _init_l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__2(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_394_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__1));
v___x_395_ = lean_unsigned_to_nat(10u);
v___x_396_ = lean_unsigned_to_nat(72u);
v___x_397_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__0));
v___x_398_ = ((lean_object*)(l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope___closed__0));
v___x_399_ = l_mkPanicMessageWithDecl(v___x_398_, v___x_397_, v___x_396_, v___x_395_, v___x_394_);
return v___x_399_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(lean_object* v_e_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_a_407_; lean_object* v_fst_408_; lean_object* v___y_414_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_417_ = lean_box(0);
v___x_418_ = lean_st_ref_get(v_a_401_);
v___x_419_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___redArg(v___x_418_, v_e_400_);
lean_dec(v___x_418_);
if (!lean_is_scalar(v___x_419_))
{
lean_object* v_val_605_; lean_object* v___x_606_; uint8_t v_tag_607_; 
lean_dec_ref(v_e_400_);
v_val_605_ = lean_ctor_get(v___x_419_, 0);
lean_inc(v_val_605_);
lean_dec_ref_known(v___x_419_, 1);
v___x_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_606_, 0, v_val_605_);
lean_ctor_set(v___x_606_, 1, v_a_402_);
v_tag_607_ = 0;
struct lean_results_1 _res = {v___x_606_, v_tag_607_};
return _res;
}
else
{
lean_object* v___x_420_; lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_420_ = ((lean_object*)(l_Lean_Expr_hasBinderNameHint___lam__0___closed__1));
v___x_421_ = lean_unsigned_to_nat(6u);
v___x_422_ = l_Lean_Expr_isAppOfArity(v_e_400_, v___x_420_, v___x_421_);
if (v___x_422_ == 0)
{
switch(lean_ptr_tag(v_e_400_))
{
case 7:
{
lean_object* v_binderName_423_; lean_object* v_binderType_424_; lean_object* v_body_425_; uint8_t v_binderInfo_426_; lean_object* v___y_427_; uint8_t v___y_428_; 
v_binderName_423_ = lean_ctor_get(v_e_400_, 0);
v_binderType_424_ = lean_ctor_get(v_e_400_, 1);
v_body_425_ = lean_ctor_get(v_e_400_, 2);
v_binderInfo_426_ = lean_ctor_get_uint8(v_e_400_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_424_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_binderType_424_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_427_ = _res.v0;
v___y_428_ = _res.v1;
}
if (v___y_428_ == 0)
{
lean_object* v_fst_429_; lean_object* v_snd_430_; lean_object* v___x_431_; lean_object* v___y_432_; uint8_t v___y_433_; 
v_fst_429_ = lean_ctor_get(v___y_427_, 0);
lean_inc(v_fst_429_);
v_snd_430_ = lean_ctor_get(v___y_427_, 1);
lean_inc(v_snd_430_);
lean_dec(v___y_427_);
lean_inc(v_binderName_423_);
v___x_431_ = lean_array_push(v_snd_430_, v_binderName_423_);
lean_inc_ref(v_body_425_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_body_425_, v_a_401_, v___x_431_, v_a_403_, v_a_404_);
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
if (v___y_433_ == 0)
{
lean_object* v_fst_434_; lean_object* v_snd_435_; lean_object* v___x_436_; lean_object* v_fst_437_; lean_object* v_snd_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_446_; 
v_fst_434_ = lean_ctor_get(v___y_432_, 0);
lean_inc(v_fst_434_);
v_snd_435_ = lean_ctor_get(v___y_432_, 1);
lean_inc(v_snd_435_);
lean_dec(v___y_432_);
v___x_436_ = l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope(v_snd_435_);
v_fst_437_ = lean_ctor_get(v___x_436_, 0);
v_snd_438_ = lean_ctor_get(v___x_436_, 1);
v_isSharedCheck_446_ = !lean_is_exclusive(v___x_436_);
if (v_isSharedCheck_446_ == 0)
{
v___x_440_ = v___x_436_;
v_isShared_441_ = v_isSharedCheck_446_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_snd_438_);
lean_inc(v_fst_437_);
lean_dec(v___x_436_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_446_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_442_; lean_object* v___x_444_; 
v___x_442_ = l_Lean_Expr_forallE___override(v_fst_437_, v_fst_429_, v_fst_434_, v_binderInfo_426_);
lean_inc_ref(v___x_442_);
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 0, v___x_442_);
v___x_444_ = v___x_440_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_442_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_snd_438_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
v_a_407_ = v___x_444_;
v_fst_408_ = v___x_442_;
goto v___jp_406_;
}
}
}
else
{
lean_dec(v_fst_429_);
lean_dec_ref_known(v_e_400_, 3);
struct lean_results_1 _res = {v___y_432_, v___y_433_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_400_, 3);
struct lean_results_1 _res = {v___y_427_, v___y_428_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_447_; lean_object* v_binderType_448_; lean_object* v_body_449_; uint8_t v_binderInfo_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v_binderName_447_ = lean_ctor_get(v_e_400_, 0);
v_binderType_448_ = lean_ctor_get(v_e_400_, 1);
v_body_449_ = lean_ctor_get(v_e_400_, 2);
v_binderInfo_450_ = lean_ctor_get_uint8(v_e_400_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_448_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_binderType_448_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v_fst_453_; lean_object* v_snd_454_; lean_object* v___x_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
v_fst_453_ = lean_ctor_get(v___y_451_, 0);
lean_inc(v_fst_453_);
v_snd_454_ = lean_ctor_get(v___y_451_, 1);
lean_inc(v_snd_454_);
lean_dec(v___y_451_);
lean_inc(v_binderName_447_);
v___x_455_ = lean_array_push(v_snd_454_, v_binderName_447_);
lean_inc_ref(v_body_449_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_body_449_, v_a_401_, v___x_455_, v_a_403_, v_a_404_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
lean_object* v_fst_458_; lean_object* v_snd_459_; lean_object* v___x_460_; lean_object* v_fst_461_; lean_object* v_snd_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_470_; 
v_fst_458_ = lean_ctor_get(v___y_456_, 0);
lean_inc(v_fst_458_);
v_snd_459_ = lean_ctor_get(v___y_456_, 1);
lean_inc(v_snd_459_);
lean_dec(v___y_456_);
v___x_460_ = l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope(v_snd_459_);
v_fst_461_ = lean_ctor_get(v___x_460_, 0);
v_snd_462_ = lean_ctor_get(v___x_460_, 1);
v_isSharedCheck_470_ = !lean_is_exclusive(v___x_460_);
if (v_isSharedCheck_470_ == 0)
{
v___x_464_ = v___x_460_;
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_snd_462_);
lean_inc(v_fst_461_);
lean_dec(v___x_460_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_466_ = l_Lean_Expr_lam___override(v_fst_461_, v_fst_453_, v_fst_458_, v_binderInfo_450_);
lean_inc_ref(v___x_466_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 0, v___x_466_);
v___x_468_ = v___x_464_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v_snd_462_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
v_a_407_ = v___x_468_;
v_fst_408_ = v___x_466_;
goto v___jp_406_;
}
}
}
else
{
lean_dec(v_fst_453_);
lean_dec_ref_known(v_e_400_, 3);
struct lean_results_1 _res = {v___y_456_, v___y_457_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_400_, 3);
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
case 8:
{
lean_object* v_declName_471_; lean_object* v_type_472_; lean_object* v_value_473_; lean_object* v_body_474_; uint8_t v_nondep_475_; lean_object* v___y_476_; uint8_t v___y_477_; 
v_declName_471_ = lean_ctor_get(v_e_400_, 0);
v_type_472_ = lean_ctor_get(v_e_400_, 1);
v_value_473_ = lean_ctor_get(v_e_400_, 2);
v_body_474_ = lean_ctor_get(v_e_400_, 3);
v_nondep_475_ = lean_ctor_get_uint8(v_e_400_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_472_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_type_472_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
lean_object* v_fst_478_; lean_object* v_snd_479_; lean_object* v___y_480_; uint8_t v___y_481_; 
v_fst_478_ = lean_ctor_get(v___y_476_, 0);
lean_inc(v_fst_478_);
v_snd_479_ = lean_ctor_get(v___y_476_, 1);
lean_inc(v_snd_479_);
lean_dec(v___y_476_);
lean_inc_ref(v_value_473_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_value_473_, v_a_401_, v_snd_479_, v_a_403_, v_a_404_);
v___y_480_ = _res.v0;
v___y_481_ = _res.v1;
}
if (v___y_481_ == 0)
{
lean_object* v_fst_482_; lean_object* v_snd_483_; lean_object* v___x_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
v_fst_482_ = lean_ctor_get(v___y_480_, 0);
lean_inc(v_fst_482_);
v_snd_483_ = lean_ctor_get(v___y_480_, 1);
lean_inc(v_snd_483_);
lean_dec(v___y_480_);
lean_inc(v_declName_471_);
v___x_484_ = lean_array_push(v_snd_483_, v_declName_471_);
lean_inc_ref(v_body_474_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_body_474_, v_a_401_, v___x_484_, v_a_403_, v_a_404_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
lean_object* v_fst_487_; lean_object* v_snd_488_; lean_object* v___x_489_; lean_object* v_fst_490_; lean_object* v_snd_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_499_; 
v_fst_487_ = lean_ctor_get(v___y_485_, 0);
lean_inc(v_fst_487_);
v_snd_488_ = lean_ctor_get(v___y_485_, 1);
lean_inc(v_snd_488_);
lean_dec(v___y_485_);
v___x_489_ = l___private_Lean_Meta_BinderNameHint_0__Lean_exitScope(v_snd_488_);
v_fst_490_ = lean_ctor_get(v___x_489_, 0);
v_snd_491_ = lean_ctor_get(v___x_489_, 1);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_489_);
if (v_isSharedCheck_499_ == 0)
{
v___x_493_ = v___x_489_;
v_isShared_494_ = v_isSharedCheck_499_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_snd_491_);
lean_inc(v_fst_490_);
lean_dec(v___x_489_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_499_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v___x_497_; 
v___x_495_ = l_Lean_Expr_letE___override(v_fst_490_, v_fst_478_, v_fst_482_, v_fst_487_, v_nondep_475_);
lean_inc_ref(v___x_495_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_495_);
v___x_497_ = v___x_493_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_snd_491_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
v_a_407_ = v___x_497_;
v_fst_408_ = v___x_495_;
goto v___jp_406_;
}
}
}
else
{
lean_dec(v_fst_482_);
lean_dec(v_fst_478_);
lean_dec_ref_known(v_e_400_, 4);
struct lean_results_1 _res = {v___y_485_, v___y_486_};
return _res;
}
}
else
{
lean_dec(v_fst_478_);
lean_dec_ref_known(v_e_400_, 4);
struct lean_results_1 _res = {v___y_480_, v___y_481_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_400_, 4);
struct lean_results_1 _res = {v___y_476_, v___y_477_};
return _res;
}
}
case 5:
{
lean_object* v_fn_500_; lean_object* v_arg_501_; lean_object* v___y_502_; uint8_t v___y_503_; 
v_fn_500_ = lean_ctor_get(v_e_400_, 0);
v_arg_501_ = lean_ctor_get(v_e_400_, 1);
lean_inc_ref(v_fn_500_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_fn_500_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v_fst_504_; lean_object* v_snd_505_; lean_object* v___y_506_; uint8_t v___y_507_; 
v_fst_504_ = lean_ctor_get(v___y_502_, 0);
lean_inc(v_fst_504_);
v_snd_505_ = lean_ctor_get(v___y_502_, 1);
lean_inc(v_snd_505_);
lean_dec(v___y_502_);
lean_inc_ref(v_arg_501_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_arg_501_, v_a_401_, v_snd_505_, v_a_403_, v_a_404_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
if (v___y_507_ == 0)
{
lean_object* v_fst_508_; lean_object* v_snd_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_526_; 
v_fst_508_ = lean_ctor_get(v___y_506_, 0);
v_snd_509_ = lean_ctor_get(v___y_506_, 1);
v_isSharedCheck_526_ = !lean_is_exclusive(v___y_506_);
if (v_isSharedCheck_526_ == 0)
{
v___x_511_ = v___y_506_;
v_isShared_512_ = v_isSharedCheck_526_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_snd_509_);
lean_inc(v_fst_508_);
lean_dec(v___y_506_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_526_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___y_514_; size_t v___x_518_; size_t v___x_519_; uint8_t v___x_520_; 
v___x_518_ = lean_ptr_addr(v_fn_500_);
v___x_519_ = lean_ptr_addr(v_fst_504_);
v___x_520_ = lean_usize_dec_eq(v___x_518_, v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; 
v___x_521_ = l_Lean_Expr_app___override(v_fst_504_, v_fst_508_);
v___y_514_ = v___x_521_;
goto v___jp_513_;
}
else
{
size_t v___x_522_; size_t v___x_523_; uint8_t v___x_524_; 
v___x_522_ = lean_ptr_addr(v_arg_501_);
v___x_523_ = lean_ptr_addr(v_fst_508_);
v___x_524_ = lean_usize_dec_eq(v___x_522_, v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; 
v___x_525_ = l_Lean_Expr_app___override(v_fst_504_, v_fst_508_);
v___y_514_ = v___x_525_;
goto v___jp_513_;
}
else
{
lean_dec(v_fst_508_);
lean_dec(v_fst_504_);
lean_inc_ref(v_e_400_);
v___y_514_ = v_e_400_;
goto v___jp_513_;
}
}
v___jp_513_:
{
lean_object* v___x_516_; 
lean_inc_ref(v___y_514_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 0, v___y_514_);
v___x_516_ = v___x_511_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___y_514_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_snd_509_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
v_a_407_ = v___x_516_;
v_fst_408_ = v___y_514_;
goto v___jp_406_;
}
}
}
}
else
{
lean_dec(v_fst_504_);
lean_dec_ref_known(v_e_400_, 2);
struct lean_results_1 _res = {v___y_506_, v___y_507_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_400_, 2);
struct lean_results_1 _res = {v___y_502_, v___y_503_};
return _res;
}
}
case 10:
{
lean_object* v_data_527_; lean_object* v_expr_528_; lean_object* v___y_529_; uint8_t v___y_530_; 
v_data_527_ = lean_ctor_get(v_e_400_, 0);
v_expr_528_ = lean_ctor_get(v_e_400_, 1);
lean_inc_ref(v_expr_528_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_expr_528_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v_fst_531_; lean_object* v_snd_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_545_; 
v_fst_531_ = lean_ctor_get(v___y_529_, 0);
v_snd_532_ = lean_ctor_get(v___y_529_, 1);
v_isSharedCheck_545_ = !lean_is_exclusive(v___y_529_);
if (v_isSharedCheck_545_ == 0)
{
v___x_534_ = v___y_529_;
v_isShared_535_ = v_isSharedCheck_545_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_snd_532_);
lean_inc(v_fst_531_);
lean_dec(v___y_529_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_545_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___y_537_; size_t v___x_541_; size_t v___x_542_; uint8_t v___x_543_; 
v___x_541_ = lean_ptr_addr(v_expr_528_);
v___x_542_ = lean_ptr_addr(v_fst_531_);
v___x_543_ = lean_usize_dec_eq(v___x_541_, v___x_542_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; 
lean_inc(v_data_527_);
v___x_544_ = l_Lean_Expr_mdata___override(v_data_527_, v_fst_531_);
v___y_537_ = v___x_544_;
goto v___jp_536_;
}
else
{
lean_dec(v_fst_531_);
lean_inc_ref(v_e_400_);
v___y_537_ = v_e_400_;
goto v___jp_536_;
}
v___jp_536_:
{
lean_object* v___x_539_; 
lean_inc_ref(v___y_537_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 0, v___y_537_);
v___x_539_ = v___x_534_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___y_537_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_snd_532_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
v_a_407_ = v___x_539_;
v_fst_408_ = v___y_537_;
goto v___jp_406_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_400_, 2);
struct lean_results_1 _res = {v___y_529_, v___y_530_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_546_; lean_object* v_idx_547_; lean_object* v_struct_548_; lean_object* v___y_549_; uint8_t v___y_550_; 
v_typeName_546_ = lean_ctor_get(v_e_400_, 0);
v_idx_547_ = lean_ctor_get(v_e_400_, 1);
v_struct_548_ = lean_ctor_get(v_e_400_, 2);
lean_inc_ref(v_struct_548_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_struct_548_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
if (v___y_550_ == 0)
{
lean_object* v_fst_551_; lean_object* v_snd_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_565_; 
v_fst_551_ = lean_ctor_get(v___y_549_, 0);
v_snd_552_ = lean_ctor_get(v___y_549_, 1);
v_isSharedCheck_565_ = !lean_is_exclusive(v___y_549_);
if (v_isSharedCheck_565_ == 0)
{
v___x_554_ = v___y_549_;
v_isShared_555_ = v_isSharedCheck_565_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_snd_552_);
lean_inc(v_fst_551_);
lean_dec(v___y_549_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_565_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
lean_object* v___y_557_; size_t v___x_561_; size_t v___x_562_; uint8_t v___x_563_; 
v___x_561_ = lean_ptr_addr(v_struct_548_);
v___x_562_ = lean_ptr_addr(v_fst_551_);
v___x_563_ = lean_usize_dec_eq(v___x_561_, v___x_562_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; 
lean_inc(v_idx_547_);
lean_inc(v_typeName_546_);
v___x_564_ = l_Lean_Expr_proj___override(v_typeName_546_, v_idx_547_, v_fst_551_);
v___y_557_ = v___x_564_;
goto v___jp_556_;
}
else
{
lean_dec(v_fst_551_);
lean_inc_ref(v_e_400_);
v___y_557_ = v_e_400_;
goto v___jp_556_;
}
v___jp_556_:
{
lean_object* v___x_559_; 
lean_inc_ref(v___y_557_);
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 0, v___y_557_);
v___x_559_ = v___x_554_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___y_557_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_snd_552_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
v_a_407_ = v___x_559_;
v_fst_408_ = v___y_557_;
goto v___jp_406_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_400_, 3);
struct lean_results_1 _res = {v___y_549_, v___y_550_};
return _res;
}
}
default: 
{
lean_object* v___x_566_; 
lean_inc_ref_n(v_e_400_, 2);
v___x_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_566_, 0, v_e_400_);
lean_ctor_set(v___x_566_, 1, v_a_402_);
v_a_407_ = v___x_566_;
v_fst_408_ = v_e_400_;
goto v___jp_406_;
}
}
}
else
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v_v_569_; lean_object* v_b_570_; lean_object* v_e_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
v___x_567_ = l_Lean_Expr_appFn_x21(v_e_400_);
v___x_568_ = l_Lean_Expr_appFn_x21(v___x_567_);
v_v_569_ = l_Lean_Expr_appArg_x21(v___x_568_);
lean_dec_ref(v___x_568_);
v_b_570_ = l_Lean_Expr_appArg_x21(v___x_567_);
lean_dec_ref(v___x_567_);
v_e_571_ = l_Lean_Expr_appArg_x21(v_e_400_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_e_571_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
lean_object* v_fst_574_; lean_object* v_snd_575_; lean_object* v___f_576_; 
v_fst_574_ = lean_ctor_get(v___y_572_, 0);
lean_inc_n(v_fst_574_, 2);
v_snd_575_ = lean_ctor_get(v___y_572_, 1);
lean_inc(v_snd_575_);
lean_dec(v___y_572_);
v___f_576_ = lean_alloc_closure((void*)(l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0___boxed), 7, 1);
lean_closure_set(v___f_576_, 0, v_fst_574_);
if (lean_ptr_tag(v_v_569_) == 0)
{
lean_object* v_deBruijnIndex_577_; lean_object* v___x_578_; 
v_deBruijnIndex_577_ = lean_ctor_get(v_v_569_, 0);
lean_inc(v_deBruijnIndex_577_);
lean_dec_ref_known(v_v_569_, 1);
v___x_578_ = l_Lean_Expr_headBeta(v_b_570_);
lean_dec_ref(v_b_570_);
switch(lean_ptr_tag(v___x_578_))
{
case 6:
{
lean_object* v_binderName_579_; lean_object* v_binderType_580_; lean_object* v_body_581_; uint8_t v_binderInfo_582_; lean_object* v___x_583_; 
lean_dec(v_fst_574_);
v_binderName_579_ = lean_ctor_get(v___x_578_, 0);
lean_inc(v_binderName_579_);
v_binderType_580_ = lean_ctor_get(v___x_578_, 1);
lean_inc_ref(v_binderType_580_);
v_body_581_ = lean_ctor_get(v___x_578_, 2);
lean_inc_ref(v_body_581_);
v_binderInfo_582_ = lean_ctor_get_uint8(v___x_578_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___x_578_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__1(v___f_576_, v_deBruijnIndex_577_, v_binderName_579_, v_binderType_580_, v_body_581_, v_binderInfo_582_, v_a_401_, v_snd_575_, v_a_403_, v_a_404_);
v___x_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_583_, 0, _res.v0);
}
lean_dec_ref(v_body_581_);
lean_dec_ref(v_binderType_580_);
lean_dec(v_deBruijnIndex_577_);
v___y_414_ = v___x_583_;
goto v___jp_413_;
}
case 7:
{
lean_object* v_binderName_584_; lean_object* v_binderType_585_; lean_object* v_body_586_; uint8_t v_binderInfo_587_; lean_object* v___x_588_; 
lean_dec(v_fst_574_);
v_binderName_584_ = lean_ctor_get(v___x_578_, 0);
lean_inc(v_binderName_584_);
v_binderType_585_ = lean_ctor_get(v___x_578_, 1);
lean_inc_ref(v_binderType_585_);
v_body_586_ = lean_ctor_get(v___x_578_, 2);
lean_inc_ref(v_body_586_);
v_binderInfo_587_ = lean_ctor_get_uint8(v___x_578_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___x_578_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__1(v___f_576_, v_deBruijnIndex_577_, v_binderName_584_, v_binderType_585_, v_body_586_, v_binderInfo_587_, v_a_401_, v_snd_575_, v_a_403_, v_a_404_);
v___x_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_588_, 0, _res.v0);
}
lean_dec_ref(v_body_586_);
lean_dec_ref(v_binderType_585_);
lean_dec(v_deBruijnIndex_577_);
v___y_414_ = v___x_588_;
goto v___jp_413_;
}
default: 
{
lean_object* v___x_589_; uint8_t v___x_590_; 
lean_dec_ref(v___x_578_);
lean_dec_ref(v___f_576_);
v___x_589_ = lean_array_get_size(v_snd_575_);
v___x_590_ = lean_nat_dec_lt(v_deBruijnIndex_577_, v___x_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; 
lean_dec(v_deBruijnIndex_577_);
lean_dec(v_fst_574_);
v___x_591_ = lean_obj_once(&l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__2, &l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__2_once, _init_l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__2(v___x_591_, v_a_401_, v_snd_575_, v_a_403_, v_a_404_);
v___x_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_592_, 0, _res.v0);
}
v___y_414_ = v___x_592_;
goto v___jp_413_;
}
else
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___y_597_; uint8_t v___y_598_; 
v___x_593_ = lean_nat_sub(v___x_589_, v_deBruijnIndex_577_);
v___x_594_ = lean_unsigned_to_nat(1u);
v___x_595_ = lean_nat_sub(v___x_593_, v___x_594_);
lean_dec(v___x_593_);
v___x_596_ = lean_array_get_borrowed(v___x_417_, v_snd_575_, v___x_595_);
lean_dec(v___x_595_);
lean_inc(v___x_596_);
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_596_, v_a_403_, v_a_404_);
v___y_597_ = _res.v0;
v___y_598_ = _res.v1;
}
if (v___y_598_ == 0)
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_599_ = lean_box(0);
v___x_600_ = l___private_Lean_Meta_BinderNameHint_0__Lean_rememberName(v_deBruijnIndex_577_, v___y_597_, v_snd_575_);
lean_dec(v_deBruijnIndex_577_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0(v_fst_574_, v___x_599_, v_a_401_, v___x_600_, v_a_403_, v_a_404_);
v___x_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_601_, 0, _res.v0);
}
v___y_414_ = v___x_601_;
goto v___jp_413_;
}
else
{
uint8_t v_tag_602_; 
lean_dec(v_deBruijnIndex_577_);
lean_dec(v_snd_575_);
lean_dec(v_fst_574_);
lean_dec_ref(v_e_400_);
v_tag_602_ = 1;
struct lean_results_1 _res = {v___y_597_, v_tag_602_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_603_; lean_object* v___x_604_; 
lean_dec_ref(v___f_576_);
lean_dec_ref(v_b_570_);
lean_dec_ref(v_v_569_);
v___x_603_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___lam__0(v_fst_574_, v___x_603_, v_a_401_, v_snd_575_, v_a_403_, v_a_404_);
v___x_604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_604_, 0, _res.v0);
}
v___y_414_ = v___x_604_;
goto v___jp_413_;
}
}
else
{
lean_dec_ref(v_b_570_);
lean_dec_ref(v_v_569_);
lean_dec_ref(v_e_400_);
struct lean_results_1 _res = {v___y_572_, v___y_573_};
return _res;
}
}
}
v___jp_406_:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v_tag_412_; 
v___x_409_ = lean_st_ref_take(v_a_401_);
v___x_410_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0___redArg(v___x_409_, v_e_400_, v_fst_408_);
v___x_411_ = lean_st_ref_put(v_a_401_, v___x_410_);
v_tag_412_ = 0;
struct lean_results_1 _res = {v_a_407_, v_tag_412_};
return _res;
}
v___jp_413_:
{
if (lean_ptr_tag(v___y_414_) == 0)
{
lean_object* v_a_415_; lean_object* v_fst_416_; 
v_a_415_ = lean_ctor_get(v___y_414_, 0);
lean_inc(v_a_415_);
lean_dec_ref_known(v___y_414_, 1);
v_fst_416_ = lean_ctor_get(v_a_415_, 0);
lean_inc(v_fst_416_);
v_a_407_ = v_a_415_;
v_fst_408_ = v_fst_416_;
goto v___jp_406_;
}
else
{
lean_dec_ref(v_e_400_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_414_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_414_);
lean_dec_ref(v___y_414_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go___boxed(lean_object* v_e_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_e_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v_a_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_a_609_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0(lean_object* v_00_u03b2_615_, lean_object* v_m_616_, lean_object* v_a_617_, lean_object* v_b_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0___redArg(v_m_616_, v_a_617_, v_b_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1(lean_object* v_00_u03b2_620_, lean_object* v_m_621_, lean_object* v_a_622_){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___redArg(v_m_621_, v_a_622_);
return v___x_623_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1___boxed(lean_object* v_00_u03b2_624_, lean_object* v_m_625_, lean_object* v_a_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1(v_00_u03b2_624_, v_m_625_, v_a_626_);
lean_dec_ref(v_a_626_);
lean_dec_ref(v_m_625_);
return v_res_627_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0(lean_object* v_00_u03b2_628_, lean_object* v_a_629_, lean_object* v_x_630_){
_start:
{
uint8_t v___x_631_; 
v___x_631_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___redArg(v_a_629_, v_x_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_632_, lean_object* v_a_633_, lean_object* v_x_634_){
_start:
{
uint8_t v_res_635_; lean_object* v_r_636_; 
v_res_635_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__0(v_00_u03b2_632_, v_a_633_, v_x_634_);
lean_dec(v_x_634_);
lean_dec_ref(v_a_633_);
v_r_636_ = lean_box(v_res_635_);
return v_r_636_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1(lean_object* v_00_u03b2_637_, lean_object* v_data_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1___redArg(v_data_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__2(lean_object* v_00_u03b2_640_, lean_object* v_a_641_, lean_object* v_b_642_, lean_object* v_x_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__2___redArg(v_a_641_, v_b_642_, v_x_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4(lean_object* v_00_u03b2_645_, lean_object* v_a_646_, lean_object* v_x_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___redArg(v_a_646_, v_x_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4___boxed(lean_object* v_00_u03b2_649_, lean_object* v_a_650_, lean_object* v_x_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__1_spec__4(v_00_u03b2_649_, v_a_650_, v_x_651_);
lean_dec(v_x_651_);
lean_dec_ref(v_a_650_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_653_, lean_object* v_i_654_, lean_object* v_source_655_, lean_object* v_target_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3___redArg(v_i_654_, v_source_655_, v_target_656_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_658_, lean_object* v_x_659_, lean_object* v_x_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go_spec__0_spec__1_spec__3_spec__5___redArg(v_x_659_, v_x_660_);
return v___x_661_;
}
}
static lean_object* _init_l_Lean_Expr_resolveBinderNameHint___closed__0(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_662_ = lean_box(0);
v___x_663_ = lean_unsigned_to_nat(16u);
v___x_664_ = lean_mk_array(v___x_663_, v___x_662_);
return v___x_664_;
}
}
static lean_object* _init_l_Lean_Expr_resolveBinderNameHint___closed__1(void){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_665_ = lean_obj_once(&l_Lean_Expr_resolveBinderNameHint___closed__0, &l_Lean_Expr_resolveBinderNameHint___closed__0_once, _init_l_Lean_Expr_resolveBinderNameHint___closed__0);
v___x_666_ = lean_unsigned_to_nat(0u);
v___x_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_667_, 0, v___x_666_);
lean_ctor_set(v___x_667_, 1, v___x_665_);
return v___x_667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_resolveBinderNameHint(lean_object* v_e_670_, lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___y_677_; uint8_t v___y_678_; 
v___x_674_ = lean_obj_once(&l_Lean_Expr_resolveBinderNameHint___closed__1, &l_Lean_Expr_resolveBinderNameHint___closed__1_once, _init_l_Lean_Expr_resolveBinderNameHint___closed__1);
v___x_675_ = ((lean_object*)(l_Lean_Expr_resolveBinderNameHint___closed__2));
v___x_676_ = lean_st_mk_ref(v___x_674_);
{
struct lean_results_1 _res = l___private_Lean_Meta_BinderNameHint_0__Lean_Expr_resolveBinderNameHint_go(v_e_670_, v___x_676_, v___x_675_, v_a_671_, v_a_672_);
v___y_677_ = _res.v0;
v___y_678_ = _res.v1;
}
if (v___y_678_ == 0)
{
lean_object* v_fst_679_; lean_object* v___x_680_; uint8_t v_tag_681_; 
v_fst_679_ = lean_ctor_get(v___y_677_, 0);
lean_inc(v_fst_679_);
lean_dec(v___y_677_);
v___x_680_ = lean_st_ref_get(v___x_676_);
lean_dec(v___x_676_);
lean_dec(v___x_680_);
v_tag_681_ = 0;
struct lean_results_1 _res = {v_fst_679_, v_tag_681_};
return _res;
}
else
{
uint8_t v_tag_682_; 
lean_dec(v___x_676_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_677_, v_tag_682_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_resolveBinderNameHint___boxed(lean_object* v_e_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
{
struct lean_results_1 _res = l_Lean_Expr_resolveBinderNameHint(v_e_683_, v_a_684_, v_a_685_);
v_res_687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_687_, 0, _res.v0);
}
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
return v_res_687_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_BinderNameHint(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_BinderNameHint(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_BinderNameHint(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_BinderNameHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_BinderNameHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_BinderNameHint(builtin);
}
#ifdef __cplusplus
}
#endif
