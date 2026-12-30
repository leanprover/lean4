// Lean compiler output
// Module: Lean.Meta.Sym.AbstractS
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.ReplaceS import Init.Omega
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
lean_object* l_Lean_LocalDecl_index(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedLocalDecl_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_share1___redArg(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Internal_Builder_assertShared(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_seqRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_EStateM_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_runShareCommonM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM;
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__3(lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__1, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_instMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_map, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_pure, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_seqRight, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_EStateM_bind, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__10(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "_private.Lean.Meta.Sym.ReplaceS.0.Lean.Meta.Sym.visit"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.Sym.ReplaceS"};
static const lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsRange___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsRange___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_abstractFVarsRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l_Lean_Meta_Sym_abstractFVarsRange___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_abstractFVarsRange___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_abstractFVarsRange___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Sym.Internal.liftBuilderM"};
static const lean_object* l_Lean_Meta_Sym_abstractFVarsRange___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_abstractFVarsRange___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_abstractFVarsRange___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_abstractFVarsRange___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_abstractFVarsRange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsPrefix___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsPrefix___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_abstractFVarsPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_abstractFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkLambdaFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkLambdaFVarsS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_mkForallFVarsS_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_mkForallFVarsS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkForallFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkForallFVarsS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_4_ = ((lean_object*)(l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__2));
v___x_5_ = lean_unsigned_to_nat(14u);
v___x_6_ = lean_unsigned_to_nat(22u);
v___x_7_ = ((lean_object*)(l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__1));
v___x_8_ = ((lean_object*)(l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__0));
v___x_9_ = l_mkPanicMessageWithDecl(v___x_8_, v___x_7_, v___x_6_, v___x_5_, v___x_4_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0(lean_object* v_toDeBruijn_x3f_10_, lean_object* v___x_11_, lean_object* v___f_12_, lean_object* v___f_13_, lean_object* v_maxFVar_14_, lean_object* v_minIndex_15_, lean_object* v_lctx_16_, lean_object* v___x_17_, lean_object* v___x_18_, lean_object* v_e_19_, lean_object* v_offset_20_, uint8_t v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_){
_start:
{
lean_object* v___y_25_; lean_object* v___y_33_; 
switch(lean_ptr_tag(v_e_19_))
{
case 1:
{
lean_object* v_fvarId_38_; lean_object* v___x_39_; 
lean_dec_ref(v___f_13_);
lean_dec_ref(v___f_12_);
v_fvarId_38_ = lean_ctor_get(v_e_19_, 0);
lean_inc(v_fvarId_38_);
v___x_39_ = lean_apply_1(v_toDeBruijn_x3f_10_, v_fvarId_38_);
if (lean_obj_tag(v___x_39_) == 1)
{
lean_object* v_val_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_69_; 
lean_dec_ref_known(v_e_19_, 1);
v_val_40_ = lean_ctor_get(v___x_39_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v___x_39_);
if (v_isSharedCheck_69_ == 0)
{
v___x_42_ = v___x_39_;
v_isShared_43_ = v_isSharedCheck_69_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_val_40_);
lean_dec(v___x_39_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_69_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_44_; lean_object* v___x_964__overap_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_44_ = lean_nat_add(v_offset_20_, v_val_40_);
lean_dec(v_val_40_);
v___x_964__overap_45_ = l_Lean_Meta_Sym_Internal_mkBVarS___redArg(v___x_11_, v___x_44_);
v___x_46_ = lean_box(v___y_21_);
lean_inc_ref(v___y_22_);
v___x_47_ = lean_apply_3(v___x_964__overap_45_, v___x_46_, v___y_22_, v___y_23_);
if (lean_obj_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v_a_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_59_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
v_a_49_ = lean_ctor_get(v___x_47_, 1);
v_isSharedCheck_59_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_59_ == 0)
{
v___x_51_ = v___x_47_;
v_isShared_52_ = v_isSharedCheck_59_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_a_49_);
lean_inc(v_a_48_);
lean_dec(v___x_47_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_59_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v___x_54_; 
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 0, v_a_48_);
v___x_54_ = v___x_42_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v_a_48_);
v___x_54_ = v_reuseFailAlloc_58_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
lean_object* v___x_56_; 
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 0, v___x_54_);
v___x_56_ = v___x_51_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v___x_54_);
lean_ctor_set(v_reuseFailAlloc_57_, 1, v_a_49_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
return v___x_56_;
}
}
}
}
else
{
lean_object* v_a_60_; lean_object* v_a_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_68_; 
lean_del_object(v___x_42_);
v_a_60_ = lean_ctor_get(v___x_47_, 0);
v_a_61_ = lean_ctor_get(v___x_47_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_68_ == 0)
{
v___x_63_ = v___x_47_;
v_isShared_64_ = v_isSharedCheck_68_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_a_61_);
lean_inc(v_a_60_);
lean_dec(v___x_47_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_68_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_66_; 
if (v_isShared_64_ == 0)
{
v___x_66_ = v___x_63_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_a_60_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v_a_61_);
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
else
{
lean_object* v___x_70_; lean_object* v___x_71_; 
lean_dec(v___x_39_);
lean_dec_ref(v___x_11_);
v___x_70_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_70_, 0, v_e_19_);
v___x_71_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_70_);
lean_ctor_set(v___x_71_, 1, v___y_23_);
return v___x_71_;
}
}
case 9:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
lean_dec_ref(v___f_13_);
lean_dec_ref(v___f_12_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v_toDeBruijn_x3f_10_);
v___x_72_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_72_, 0, v_e_19_);
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
lean_ctor_set(v___x_73_, 1, v___y_23_);
return v___x_73_;
}
case 2:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
lean_dec_ref(v___f_13_);
lean_dec_ref(v___f_12_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v_toDeBruijn_x3f_10_);
v___x_74_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_74_, 0, v_e_19_);
v___x_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v___y_23_);
return v___x_75_;
}
case 0:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
lean_dec_ref(v___f_13_);
lean_dec_ref(v___f_12_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v_toDeBruijn_x3f_10_);
v___x_76_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_76_, 0, v_e_19_);
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v___y_23_);
return v___x_77_;
}
case 4:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
lean_dec_ref(v___f_13_);
lean_dec_ref(v___f_12_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v_toDeBruijn_x3f_10_);
v___x_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_78_, 0, v_e_19_);
v___x_79_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v___y_23_);
return v___x_79_;
}
case 3:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
lean_dec_ref(v___f_13_);
lean_dec_ref(v___f_12_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v_toDeBruijn_x3f_10_);
v___x_80_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_80_, 0, v_e_19_);
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
lean_ctor_set(v___x_81_, 1, v___y_23_);
return v___x_81_;
}
default: 
{
uint8_t v___x_82_; 
lean_dec_ref(v___x_11_);
lean_dec_ref(v_toDeBruijn_x3f_10_);
v___x_82_ = l_Lean_Expr_hasFVar(v_e_19_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; lean_object* v___x_84_; 
lean_dec_ref(v___f_13_);
lean_dec_ref(v___f_12_);
v___x_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_83_, 0, v_e_19_);
v___x_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v___y_23_);
return v___x_84_;
}
else
{
lean_object* v___x_85_; 
lean_inc_ref(v_e_19_);
v___x_85_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_12_, v___f_13_, v_maxFVar_14_, v_e_19_);
if (lean_obj_tag(v___x_85_) == 1)
{
lean_object* v_val_86_; 
v_val_86_ = lean_ctor_get(v___x_85_, 0);
lean_inc(v_val_86_);
lean_dec_ref_known(v___x_85_, 1);
if (!lean_is_scalar(v_val_86_))
{
lean_object* v_val_89_; 
v_val_89_ = lean_ctor_get(v_val_86_, 0);
lean_inc(v_val_89_);
lean_dec_ref_known(v_val_86_, 1);
v___y_33_ = v_val_89_;
goto v___jp_32_;
}
else
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_88_ = l_panic___redArg(v___x_18_, v___x_87_);
v___y_33_ = v___x_88_;
goto v___jp_32_;
}
}
else
{
lean_object* v___x_90_; lean_object* v___x_91_; 
lean_dec(v___x_85_);
lean_dec_ref(v_e_19_);
v___x_90_ = lean_box(0);
v___x_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
lean_ctor_set(v___x_91_, 1, v___y_23_);
return v___x_91_;
}
}
}
}
v___jp_24_:
{
lean_object* v_maxIndex_26_; uint8_t v___x_27_; 
v_maxIndex_26_ = l_Lean_LocalDecl_index(v___y_25_);
lean_dec_ref(v___y_25_);
v___x_27_ = lean_nat_dec_lt(v_maxIndex_26_, v_minIndex_15_);
lean_dec(v_maxIndex_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; lean_object* v___x_29_; 
lean_dec_ref(v_e_19_);
v___x_28_ = lean_box(0);
v___x_29_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
lean_ctor_set(v___x_29_, 1, v___y_23_);
return v___x_29_;
}
else
{
lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_30_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_30_, 0, v_e_19_);
v___x_31_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_31_, 0, v___x_30_);
lean_ctor_set(v___x_31_, 1, v___y_23_);
return v___x_31_;
}
}
v___jp_32_:
{
lean_object* v___x_34_; 
v___x_34_ = lean_local_ctx_find(v_lctx_16_, v___y_33_);
lean_dec(v___y_33_);
if (!lean_is_scalar(v___x_34_))
{
lean_object* v_val_37_; 
v_val_37_ = lean_ctor_get(v___x_34_, 0);
lean_inc(v_val_37_);
lean_dec_ref_known(v___x_34_, 1);
v___y_25_ = v_val_37_;
goto v___jp_24_;
}
else
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_36_ = l_panic___redArg(v___x_17_, v___x_35_);
v___y_25_ = v___x_36_;
goto v___jp_24_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___boxed(lean_object* v_toDeBruijn_x3f_92_, lean_object* v___x_93_, lean_object* v___f_94_, lean_object* v___f_95_, lean_object* v_maxFVar_96_, lean_object* v_minIndex_97_, lean_object* v_lctx_98_, lean_object* v___x_99_, lean_object* v___x_100_, lean_object* v_e_101_, lean_object* v_offset_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
uint8_t v___y_1055__boxed_106_; lean_object* v_res_107_; 
v___y_1055__boxed_106_ = lean_unbox(v___y_103_);
v_res_107_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0(v_toDeBruijn_x3f_92_, v___x_93_, v___f_94_, v___f_95_, v_maxFVar_96_, v_minIndex_97_, v_lctx_98_, v___x_99_, v___x_100_, v_e_101_, v_offset_102_, v___y_1055__boxed_106_, v___y_104_, v___y_105_);
lean_dec_ref(v___y_104_);
lean_dec(v_offset_102_);
lean_dec(v___x_100_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v_lctx_98_);
lean_dec(v_minIndex_97_);
lean_dec_ref(v_maxFVar_96_);
return v_res_107_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_110_ = lean_box(0);
v___x_111_ = lean_unsigned_to_nat(16u);
v___x_112_ = lean_mk_array(v___x_111_, v___x_110_);
return v___x_112_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__3(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_113_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2);
v___x_114_ = lean_unsigned_to_nat(0u);
v___x_115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v___x_113_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore(lean_object* v_e_116_, lean_object* v_lctx_117_, lean_object* v_maxFVar_118_, lean_object* v_minFVarId_119_, lean_object* v_toDeBruijn_x3f_120_, uint8_t v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___f_127_; lean_object* v___f_128_; lean_object* v___y_130_; lean_object* v___x_231_; 
v___x_124_ = l_Lean_instInhabitedLocalDecl_default;
v___x_125_ = l_Lean_Meta_Sym_Internal_instMonadShareCommonAlphaShareBuilderM;
v___x_126_ = lean_box(0);
v___f_127_ = ((lean_object*)(l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__0));
v___f_128_ = ((lean_object*)(l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__1));
v___x_231_ = lean_local_ctx_find(v_lctx_117_, v_minFVarId_119_);
if (!lean_is_scalar(v___x_231_))
{
lean_object* v_val_234_; 
v_val_234_ = lean_ctor_get(v___x_231_, 0);
lean_inc(v_val_234_);
lean_dec_ref_known(v___x_231_, 1);
v___y_130_ = v_val_234_;
goto v___jp_129_;
}
else
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_233_ = l_panic___redArg(v___x_124_, v___x_232_);
v___y_130_ = v___x_233_;
goto v___jp_129_;
}
v___jp_129_:
{
lean_object* v_minIndex_131_; lean_object* v___f_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v_minIndex_131_ = l_Lean_LocalDecl_index(v___y_130_);
lean_dec_ref(v___y_130_);
lean_inc_ref(v_lctx_117_);
lean_inc(v_minIndex_131_);
lean_inc_ref(v_maxFVar_118_);
lean_inc_ref(v_toDeBruijn_x3f_120_);
v___f_132_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___boxed), 14, 9);
lean_closure_set(v___f_132_, 0, v_toDeBruijn_x3f_120_);
lean_closure_set(v___f_132_, 1, v___x_125_);
lean_closure_set(v___f_132_, 2, v___f_127_);
lean_closure_set(v___f_132_, 3, v___f_128_);
lean_closure_set(v___f_132_, 4, v_maxFVar_118_);
lean_closure_set(v___f_132_, 5, v_minIndex_131_);
lean_closure_set(v___f_132_, 6, v_lctx_117_);
lean_closure_set(v___f_132_, 7, v___x_124_);
lean_closure_set(v___f_132_, 8, v___x_126_);
v___x_133_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_e_116_);
v___x_134_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0(v_toDeBruijn_x3f_120_, v___x_125_, v___f_127_, v___f_128_, v_maxFVar_118_, v_minIndex_131_, v_lctx_117_, v___x_124_, v___x_126_, v_e_116_, v___x_133_, v_a_121_, v_a_122_, v_a_123_);
lean_dec_ref(v_lctx_117_);
lean_dec(v_minIndex_131_);
lean_dec_ref(v_maxFVar_118_);
if (lean_ptr_tag(v___x_134_) == 0)
{
lean_object* v_a_135_; 
v_a_135_ = lean_ctor_get(v___x_134_, 0);
if (lean_obj_tag(v_a_135_) == 1)
{
lean_object* v_a_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_144_; 
lean_inc_ref(v_a_135_);
lean_dec_ref(v___f_132_);
lean_dec_ref(v_e_116_);
v_a_136_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_144_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_144_ == 0)
{
lean_object* v_unused_145_; 
v_unused_145_ = lean_ctor_get(v___x_134_, 0);
lean_dec(v_unused_145_);
v___x_138_ = v___x_134_;
v_isShared_139_ = v_isSharedCheck_144_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_a_136_);
lean_dec(v___x_134_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_144_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v_val_140_; lean_object* v___x_142_; 
v_val_140_ = lean_ctor_get(v_a_135_, 0);
lean_inc(v_val_140_);
lean_dec_ref_known(v_a_135_, 1);
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 0, v_val_140_);
v___x_142_ = v___x_138_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v_val_140_);
lean_ctor_set(v_reuseFailAlloc_143_, 1, v_a_136_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
}
else
{
switch(lean_ptr_tag(v_e_116_))
{
case 9:
{
lean_object* v_a_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_153_; 
lean_dec_ref(v___f_132_);
v_a_146_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_153_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_153_ == 0)
{
lean_object* v_unused_154_; 
v_unused_154_ = lean_ctor_get(v___x_134_, 0);
lean_dec(v_unused_154_);
v___x_148_ = v___x_134_;
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_a_146_);
lean_dec(v___x_134_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_153_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_151_; 
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 0, v_e_116_);
v___x_151_ = v___x_148_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_e_116_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_a_146_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
return v___x_151_;
}
}
}
case 2:
{
lean_object* v_a_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_162_; 
lean_dec_ref(v___f_132_);
v_a_155_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_162_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_162_ == 0)
{
lean_object* v_unused_163_; 
v_unused_163_ = lean_ctor_get(v___x_134_, 0);
lean_dec(v_unused_163_);
v___x_157_ = v___x_134_;
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_a_155_);
lean_dec(v___x_134_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_160_; 
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v_e_116_);
v___x_160_ = v___x_157_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v_e_116_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_a_155_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
case 0:
{
lean_object* v_a_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_171_; 
lean_dec_ref(v___f_132_);
v_a_164_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_171_ == 0)
{
lean_object* v_unused_172_; 
v_unused_172_ = lean_ctor_get(v___x_134_, 0);
lean_dec(v_unused_172_);
v___x_166_ = v___x_134_;
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_a_164_);
lean_dec(v___x_134_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_169_; 
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 0, v_e_116_);
v___x_169_ = v___x_166_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_e_116_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_a_164_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
case 1:
{
lean_object* v_a_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_180_; 
lean_dec_ref(v___f_132_);
v_a_173_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_180_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_180_ == 0)
{
lean_object* v_unused_181_; 
v_unused_181_ = lean_ctor_get(v___x_134_, 0);
lean_dec(v_unused_181_);
v___x_175_ = v___x_134_;
v_isShared_176_ = v_isSharedCheck_180_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_a_173_);
lean_dec(v___x_134_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_180_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_178_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 0, v_e_116_);
v___x_178_ = v___x_175_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_e_116_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_a_173_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
case 4:
{
lean_object* v_a_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_189_; 
lean_dec_ref(v___f_132_);
v_a_182_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_189_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_189_ == 0)
{
lean_object* v_unused_190_; 
v_unused_190_ = lean_ctor_get(v___x_134_, 0);
lean_dec(v_unused_190_);
v___x_184_ = v___x_134_;
v_isShared_185_ = v_isSharedCheck_189_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_a_182_);
lean_dec(v___x_134_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_189_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_187_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v_e_116_);
v___x_187_ = v___x_184_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_e_116_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_a_182_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
}
case 3:
{
lean_object* v_a_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_198_; 
lean_dec_ref(v___f_132_);
v_a_191_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_198_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_198_ == 0)
{
lean_object* v_unused_199_; 
v_unused_199_ = lean_ctor_get(v___x_134_, 0);
lean_dec(v_unused_199_);
v___x_193_ = v___x_134_;
v_isShared_194_ = v_isSharedCheck_198_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_a_191_);
lean_dec(v___x_134_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_198_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_196_; 
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 0, v_e_116_);
v___x_196_ = v___x_193_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v_e_116_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_a_191_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
}
default: 
{
lean_object* v_a_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_a_200_ = lean_ctor_get(v___x_134_, 1);
lean_inc(v_a_200_);
lean_dec_ref_known(v___x_134_, 2);
v___x_201_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__3);
v___x_202_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit(v_e_116_, v___x_133_, v___f_132_, v___x_201_, v_a_121_, v_a_122_, v_a_200_);
if (lean_ptr_tag(v___x_202_) == 0)
{
lean_object* v_a_203_; lean_object* v_a_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_212_; 
v_a_203_ = lean_ctor_get(v___x_202_, 0);
v_a_204_ = lean_ctor_get(v___x_202_, 1);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_202_);
if (v_isSharedCheck_212_ == 0)
{
v___x_206_ = v___x_202_;
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_a_204_);
lean_inc(v_a_203_);
lean_dec(v___x_202_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v_fst_208_; lean_object* v___x_210_; 
v_fst_208_ = lean_ctor_get(v_a_203_, 0);
lean_inc(v_fst_208_);
lean_dec(v_a_203_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 0, v_fst_208_);
v___x_210_ = v___x_206_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_fst_208_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_a_204_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
}
else
{
lean_object* v_a_213_; lean_object* v_a_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_221_; 
v_a_213_ = lean_ctor_get(v___x_202_, 0);
v_a_214_ = lean_ctor_get(v___x_202_, 1);
v_isSharedCheck_221_ = !lean_is_exclusive(v___x_202_);
if (v_isSharedCheck_221_ == 0)
{
v___x_216_ = v___x_202_;
v_isShared_217_ = v_isSharedCheck_221_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_a_214_);
lean_inc(v_a_213_);
lean_dec(v___x_202_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_221_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_219_; 
if (v_isShared_217_ == 0)
{
v___x_219_ = v___x_216_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_a_213_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_a_214_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_222_; lean_object* v_a_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_230_; 
lean_dec_ref(v___f_132_);
lean_dec_ref(v_e_116_);
v_a_222_ = lean_ctor_get(v___x_134_, 0);
v_a_223_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_230_ == 0)
{
v___x_225_ = v___x_134_;
v_isShared_226_ = v_isSharedCheck_230_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_a_223_);
lean_inc(v_a_222_);
lean_dec(v___x_134_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_230_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v___x_228_; 
if (v_isShared_226_ == 0)
{
v___x_228_ = v___x_225_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_a_222_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_a_223_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___boxed(lean_object* v_e_235_, lean_object* v_lctx_236_, lean_object* v_maxFVar_237_, lean_object* v_minFVarId_238_, lean_object* v_toDeBruijn_x3f_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_){
_start:
{
uint8_t v_a_boxed_243_; lean_object* v_res_244_; 
v_a_boxed_243_ = lean_unbox(v_a_240_);
v_res_244_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore(v_e_235_, v_lctx_236_, v_maxFVar_237_, v_minFVarId_238_, v_toDeBruijn_x3f_239_, v_a_boxed_243_, v_a_241_, v_a_242_);
lean_dec_ref(v_a_241_);
lean_dec(v_minFVarId_238_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg(lean_object* v_start_245_, lean_object* v_xs_246_, lean_object* v_fvarId_247_, lean_object* v_bidx_248_, lean_object* v_i_249_){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_250_ = lean_array_fget_borrowed(v_xs_246_, v_i_249_);
v___x_251_ = l_Lean_Expr_fvarId_x21(v___x_250_);
v___x_252_ = l_Lean_instBEqFVarId_beq(v___x_251_, v_fvarId_247_);
lean_dec(v___x_251_);
if (v___x_252_ == 0)
{
uint8_t v___x_253_; 
v___x_253_ = lean_nat_dec_lt(v_start_245_, v_i_249_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
lean_dec(v_i_249_);
lean_dec(v_bidx_248_);
v___x_254_ = lean_box(0);
return v___x_254_;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_255_ = lean_unsigned_to_nat(1u);
v___x_256_ = lean_nat_add(v_bidx_248_, v___x_255_);
lean_dec(v_bidx_248_);
v___x_257_ = lean_nat_sub(v_i_249_, v___x_255_);
lean_dec(v_i_249_);
v_bidx_248_ = v___x_256_;
v_i_249_ = v___x_257_;
goto _start;
}
}
else
{
lean_object* v___x_259_; 
lean_dec(v_i_249_);
v___x_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_259_, 0, v_bidx_248_);
return v___x_259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg___boxed(lean_object* v_start_260_, lean_object* v_xs_261_, lean_object* v_fvarId_262_, lean_object* v_bidx_263_, lean_object* v_i_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg(v_start_260_, v_xs_261_, v_fvarId_262_, v_bidx_263_, v_i_264_);
lean_dec(v_fvarId_262_);
lean_dec_ref(v_xs_261_);
lean_dec(v_start_260_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go(lean_object* v_start_266_, lean_object* v_xs_267_, lean_object* v_fvarId_268_, lean_object* v_bidx_269_, lean_object* v_i_270_, lean_object* v_h_271_){
_start:
{
lean_object* v___x_272_; 
v___x_272_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg(v_start_266_, v_xs_267_, v_fvarId_268_, v_bidx_269_, v_i_270_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___boxed(lean_object* v_start_273_, lean_object* v_xs_274_, lean_object* v_fvarId_275_, lean_object* v_bidx_276_, lean_object* v_i_277_, lean_object* v_h_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go(v_start_273_, v_xs_274_, v_fvarId_275_, v_bidx_276_, v_i_277_, v_h_278_);
lean_dec(v_fvarId_275_);
lean_dec_ref(v_xs_274_);
lean_dec(v_start_273_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(lean_object* v_msg_280_){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = l_Lean_instInhabitedLocalDecl_default;
v___x_282_ = lean_panic_fn_borrowed(v___x_281_, v_msg_280_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___redArg(lean_object* v_idx_283_, lean_object* v___y_284_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = l_Lean_Expr_bvar___override(v_idx_283_);
v___x_286_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_285_, v___y_284_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1(lean_object* v_idx_287_, uint8_t v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___redArg(v_idx_287_, v___y_290_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___boxed(lean_object* v_idx_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
uint8_t v___y_14791__boxed_296_; lean_object* v_res_297_; 
v___y_14791__boxed_296_ = lean_unbox(v___y_293_);
v_res_297_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1(v_idx_292_, v___y_14791__boxed_296_, v___y_294_, v___y_295_);
lean_dec_ref(v___y_294_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__3(lean_object* v_msg_298_){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = lean_box(0);
v___x_300_ = lean_panic_fn_borrowed(v___x_299_, v_msg_298_);
return v___x_300_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___closed__0(void){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_301_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5(lean_object* v_msg_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v___x_310_; lean_object* v___x_2168__overap_311_; lean_object* v___x_312_; 
v___x_310_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___closed__0, &l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___closed__0);
v___x_2168__overap_311_ = lean_panic_fn_borrowed(v___x_310_, v_msg_302_);
lean_inc(v___y_308_);
lean_inc_ref(v___y_307_);
lean_inc(v___y_306_);
lean_inc_ref(v___y_305_);
lean_inc(v___y_304_);
lean_inc_ref(v___y_303_);
v___x_312_ = lean_apply_7(v___x_2168__overap_311_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_312_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_312_);
lean_dec_ref(v___x_312_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5___boxed(lean_object* v_msg_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5(v_msg_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12(lean_object* v_msg_329_, lean_object* v___y_330_, uint8_t v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
lean_object* v___f_334_; lean_object* v___f_335_; lean_object* v___f_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___f_346_; lean_object* v___f_347_; lean_object* v___f_348_; lean_object* v___f_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_14208__overap_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___f_334_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__0));
v___f_335_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__1));
v___f_336_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__2));
v___x_337_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__3));
v___x_338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_338_, 0, v___x_337_);
lean_ctor_set(v___x_338_, 1, v___f_334_);
v___x_339_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__4));
v___x_340_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__5));
v___x_341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_341_, 0, v___x_338_);
lean_ctor_set(v___x_341_, 1, v___x_339_);
lean_ctor_set(v___x_341_, 2, v___f_335_);
lean_ctor_set(v___x_341_, 3, v___f_336_);
lean_ctor_set(v___x_341_, 4, v___x_340_);
v___x_342_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___closed__6));
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_341_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
v___x_344_ = l_ReaderT_instMonad___redArg(v___x_343_);
v___x_345_ = l_ReaderT_instMonad___redArg(v___x_344_);
lean_inc_ref_n(v___x_345_, 6);
v___f_346_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_346_, 0, v___x_345_);
v___f_347_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_347_, 0, v___x_345_);
v___f_348_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_348_, 0, v___x_345_);
v___f_349_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_349_, 0, v___x_345_);
v___x_350_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_350_, 0, lean_box(0));
lean_closure_set(v___x_350_, 1, lean_box(0));
lean_closure_set(v___x_350_, 2, v___x_345_);
v___x_351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
lean_ctor_set(v___x_351_, 1, v___f_346_);
v___x_352_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_352_, 0, lean_box(0));
lean_closure_set(v___x_352_, 1, lean_box(0));
lean_closure_set(v___x_352_, 2, v___x_345_);
v___x_353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_353_, 0, v___x_351_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
lean_ctor_set(v___x_353_, 2, v___f_347_);
lean_ctor_set(v___x_353_, 3, v___f_348_);
lean_ctor_set(v___x_353_, 4, v___f_349_);
v___x_354_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_354_, 0, lean_box(0));
lean_closure_set(v___x_354_, 1, lean_box(0));
lean_closure_set(v___x_354_, 2, v___x_345_);
v___x_355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_353_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
v___x_356_ = l_Lean_instInhabitedExpr;
v___x_357_ = l_instInhabitedOfMonad___redArg(v___x_355_, v___x_356_);
v___x_14208__overap_358_ = lean_panic_fn_borrowed(v___x_357_, v_msg_329_);
lean_dec(v___x_357_);
v___x_359_ = lean_box(v___y_331_);
lean_inc_ref(v___y_332_);
v___x_360_ = lean_apply_4(v___x_14208__overap_358_, v___y_330_, v___x_359_, v___y_332_, v___y_333_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12___boxed(lean_object* v_msg_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
uint8_t v___y_14849__boxed_366_; lean_object* v_res_367_; 
v___y_14849__boxed_366_ = lean_unbox(v___y_363_);
v_res_367_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12(v_msg_361_, v___y_362_, v___y_14849__boxed_366_, v___y_364_, v___y_365_);
lean_dec_ref(v___y_364_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__11(lean_object* v_structName_368_, lean_object* v_idx_369_, lean_object* v_struct_370_, lean_object* v___y_371_, uint8_t v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
lean_object* v___y_376_; lean_object* v___y_377_; 
if (v___y_372_ == 0)
{
v___y_376_ = v___y_371_;
v___y_377_ = v___y_374_;
goto v___jp_375_;
}
else
{
lean_object* v___x_399_; 
v___x_399_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_struct_370_, v___y_372_, v___y_373_, v___y_374_);
if (lean_ptr_tag(v___x_399_) == 0)
{
lean_object* v_a_400_; 
v_a_400_ = lean_ctor_get(v___x_399_, 1);
lean_inc(v_a_400_);
lean_dec_ref_known(v___x_399_, 2);
v___y_376_ = v___y_371_;
v___y_377_ = v_a_400_;
goto v___jp_375_;
}
else
{
lean_object* v_a_401_; lean_object* v_a_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_409_; 
lean_dec_ref(v___y_371_);
lean_dec_ref(v_struct_370_);
lean_dec(v_idx_369_);
lean_dec(v_structName_368_);
v_a_401_ = lean_ctor_get(v___x_399_, 0);
v_a_402_ = lean_ctor_get(v___x_399_, 1);
v_isSharedCheck_409_ = !lean_is_exclusive(v___x_399_);
if (v_isSharedCheck_409_ == 0)
{
v___x_404_ = v___x_399_;
v_isShared_405_ = v_isSharedCheck_409_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_a_402_);
lean_inc(v_a_401_);
lean_dec(v___x_399_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_409_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v___x_407_; 
if (v_isShared_405_ == 0)
{
v___x_407_ = v___x_404_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v_a_401_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v_a_402_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
}
v___jp_375_:
{
lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_378_ = l_Lean_Expr_proj___override(v_structName_368_, v_idx_369_, v_struct_370_);
v___x_379_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_378_, v___y_377_);
if (lean_ptr_tag(v___x_379_) == 0)
{
lean_object* v_a_380_; lean_object* v_a_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_389_; 
v_a_380_ = lean_ctor_get(v___x_379_, 0);
v_a_381_ = lean_ctor_get(v___x_379_, 1);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_379_);
if (v_isSharedCheck_389_ == 0)
{
v___x_383_ = v___x_379_;
v_isShared_384_ = v_isSharedCheck_389_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_a_381_);
lean_inc(v_a_380_);
lean_dec(v___x_379_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_389_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_385_; lean_object* v___x_387_; 
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v_a_380_);
lean_ctor_set(v___x_385_, 1, v___y_376_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 0, v___x_385_);
v___x_387_ = v___x_383_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_a_381_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
else
{
lean_object* v_a_390_; lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_398_; 
lean_dec_ref(v___y_376_);
v_a_390_ = lean_ctor_get(v___x_379_, 0);
v_a_391_ = lean_ctor_get(v___x_379_, 1);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_379_);
if (v_isSharedCheck_398_ == 0)
{
v___x_393_ = v___x_379_;
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_inc(v_a_390_);
lean_dec(v___x_379_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_396_; 
if (v_isShared_394_ == 0)
{
v___x_396_ = v___x_393_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_a_390_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_a_391_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__11___boxed(lean_object* v_structName_410_, lean_object* v_idx_411_, lean_object* v_struct_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
uint8_t v___y_14920__boxed_417_; lean_object* v_res_418_; 
v___y_14920__boxed_417_ = lean_unbox(v___y_414_);
v_res_418_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__11(v_structName_410_, v_idx_411_, v_struct_412_, v___y_413_, v___y_14920__boxed_417_, v___y_415_, v___y_416_);
lean_dec_ref(v___y_415_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__10(lean_object* v_d_419_, lean_object* v_e_420_, lean_object* v___y_421_, uint8_t v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v___y_426_; lean_object* v___y_427_; 
if (v___y_422_ == 0)
{
v___y_426_ = v___y_421_;
v___y_427_ = v___y_424_;
goto v___jp_425_;
}
else
{
lean_object* v___x_449_; 
v___x_449_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_e_420_, v___y_422_, v___y_423_, v___y_424_);
if (lean_ptr_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; 
v_a_450_ = lean_ctor_get(v___x_449_, 1);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_449_, 2);
v___y_426_ = v___y_421_;
v___y_427_ = v_a_450_;
goto v___jp_425_;
}
else
{
lean_object* v_a_451_; lean_object* v_a_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_459_; 
lean_dec_ref(v___y_421_);
lean_dec_ref(v_e_420_);
lean_dec(v_d_419_);
v_a_451_ = lean_ctor_get(v___x_449_, 0);
v_a_452_ = lean_ctor_get(v___x_449_, 1);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_459_ == 0)
{
v___x_454_ = v___x_449_;
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_a_452_);
lean_inc(v_a_451_);
lean_dec(v___x_449_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_457_; 
if (v_isShared_455_ == 0)
{
v___x_457_ = v___x_454_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_a_451_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_a_452_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
}
v___jp_425_:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = l_Lean_Expr_mdata___override(v_d_419_, v_e_420_);
v___x_429_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_428_, v___y_427_);
if (lean_ptr_tag(v___x_429_) == 0)
{
lean_object* v_a_430_; lean_object* v_a_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_439_; 
v_a_430_ = lean_ctor_get(v___x_429_, 0);
v_a_431_ = lean_ctor_get(v___x_429_, 1);
v_isSharedCheck_439_ = !lean_is_exclusive(v___x_429_);
if (v_isSharedCheck_439_ == 0)
{
v___x_433_ = v___x_429_;
v_isShared_434_ = v_isSharedCheck_439_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_a_431_);
lean_inc(v_a_430_);
lean_dec(v___x_429_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_439_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_437_; 
v___x_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_435_, 0, v_a_430_);
lean_ctor_set(v___x_435_, 1, v___y_426_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 0, v___x_435_);
v___x_437_ = v___x_433_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_435_);
lean_ctor_set(v_reuseFailAlloc_438_, 1, v_a_431_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
else
{
lean_object* v_a_440_; lean_object* v_a_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_448_; 
lean_dec_ref(v___y_426_);
v_a_440_ = lean_ctor_get(v___x_429_, 0);
v_a_441_ = lean_ctor_get(v___x_429_, 1);
v_isSharedCheck_448_ = !lean_is_exclusive(v___x_429_);
if (v_isSharedCheck_448_ == 0)
{
v___x_443_ = v___x_429_;
v_isShared_444_ = v_isSharedCheck_448_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_a_441_);
lean_inc(v_a_440_);
lean_dec(v___x_429_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_448_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___x_446_; 
if (v_isShared_444_ == 0)
{
v___x_446_ = v___x_443_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_a_440_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_a_441_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__10___boxed(lean_object* v_d_460_, lean_object* v_e_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
uint8_t v___y_15003__boxed_466_; lean_object* v_res_467_; 
v___y_15003__boxed_466_ = lean_unbox(v___y_463_);
v_res_467_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__10(v_d_460_, v_e_461_, v___y_462_, v___y_15003__boxed_466_, v___y_464_, v___y_465_);
lean_dec_ref(v___y_464_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___redArg(lean_object* v_keys_468_, lean_object* v_vals_469_, lean_object* v_k_470_, lean_object* v_miss_471_, size_t v_i_472_){
_start:
{
size_t v___x_473_; uint8_t v___x_474_; 
v___x_473_ = lean_array_size(v_keys_468_);
v___x_474_ = lean_usize_dec_lt(v_i_472_, v___x_473_);
if (v___x_474_ == 0)
{
lean_inc(v_miss_471_);
return v_miss_471_;
}
else
{
lean_object* v_key_475_; size_t v___x_476_; size_t v___x_477_; uint8_t v___x_478_; 
v_key_475_ = lean_array_uget_borrowed(v_keys_468_, v_i_472_);
v___x_476_ = lean_ptr_addr(v_k_470_);
v___x_477_ = lean_ptr_addr(v_key_475_);
v___x_478_ = lean_usize_dec_eq(v___x_476_, v___x_477_);
if (v___x_478_ == 0)
{
size_t v___x_479_; size_t v___x_480_; 
v___x_479_ = ((size_t)1ULL);
v___x_480_ = lean_usize_add(v_i_472_, v___x_479_);
v_i_472_ = v___x_480_;
goto _start;
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = lean_array_uget_borrowed(v_vals_469_, v_i_472_);
lean_inc(v___x_482_);
v___x_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
return v___x_483_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_keys_484_, lean_object* v_vals_485_, lean_object* v_k_486_, lean_object* v_miss_487_, lean_object* v_i_488_){
_start:
{
size_t v_i_boxed_489_; lean_object* v_res_490_; 
v_i_boxed_489_ = lean_unbox_usize(v_i_488_);
lean_dec(v_i_488_);
v_res_490_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___redArg(v_keys_484_, v_vals_485_, v_k_486_, v_miss_487_, v_i_boxed_489_);
lean_dec(v_miss_487_);
lean_dec_ref(v_k_486_);
lean_dec_ref(v_vals_485_);
lean_dec_ref(v_keys_484_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___redArg(lean_object* v_x_491_, size_t v_x_492_, lean_object* v_x_493_){
_start:
{
if (lean_ptr_tag(v_x_491_) == 0)
{
lean_object* v_es_494_; lean_object* v___x_495_; size_t v___x_496_; size_t v___x_497_; lean_object* v_j_498_; lean_object* v___x_499_; 
v_es_494_ = lean_ctor_get(v_x_491_, 0);
v___x_495_ = lean_box(2);
v___x_496_ = ((size_t)31ULL);
v___x_497_ = lean_usize_land(v_x_492_, v___x_496_);
v_j_498_ = lean_usize_to_nat(v___x_497_);
v___x_499_ = lean_array_get_borrowed(v___x_495_, v_es_494_, v_j_498_);
lean_dec(v_j_498_);
switch(lean_obj_tag(v___x_499_))
{
case 0:
{
lean_object* v_key_500_; lean_object* v_val_501_; size_t v___x_502_; size_t v___x_503_; uint8_t v___x_504_; 
v_key_500_ = lean_ctor_get(v___x_499_, 0);
v_val_501_ = lean_ctor_get(v___x_499_, 1);
v___x_502_ = lean_ptr_addr(v_x_493_);
v___x_503_ = lean_ptr_addr(v_key_500_);
v___x_504_ = lean_usize_dec_eq(v___x_502_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; 
v___x_505_ = lean_box(0);
return v___x_505_;
}
else
{
lean_object* v___x_506_; 
lean_inc(v_val_501_);
v___x_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_506_, 0, v_val_501_);
return v___x_506_;
}
}
case 1:
{
lean_object* v_node_507_; size_t v___x_508_; size_t v___x_509_; 
v_node_507_ = lean_ctor_get(v___x_499_, 0);
v___x_508_ = ((size_t)5ULL);
v___x_509_ = lean_usize_shift_right(v_x_492_, v___x_508_);
v_x_491_ = v_node_507_;
v_x_492_ = v___x_509_;
goto _start;
}
case 2:
{
lean_object* v___x_511_; 
v___x_511_ = lean_box(0);
return v___x_511_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_512_; lean_object* v_vs_513_; lean_object* v___x_514_; size_t v_i_515_; lean_object* v___x_516_; 
v_ks_512_ = lean_ctor_get(v_x_491_, 0);
v_vs_513_ = lean_ctor_get(v_x_491_, 1);
v___x_514_ = lean_box(0);
v_i_515_ = ((size_t)0ULL);
v___x_516_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___redArg(v_ks_512_, v_vs_513_, v_x_493_, v___x_514_, v_i_515_);
return v___x_516_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___redArg___boxed(lean_object* v_x_517_, lean_object* v_x_518_, lean_object* v_x_519_){
_start:
{
size_t v_x_15106__boxed_520_; lean_object* v_res_521_; 
v_x_15106__boxed_520_ = lean_unbox_usize(v_x_518_);
lean_dec(v_x_518_);
v_res_521_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___redArg(v_x_517_, v_x_15106__boxed_520_, v_x_519_);
lean_dec_ref(v_x_519_);
lean_dec_ref(v_x_517_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
size_t v___x_524_; size_t v___x_525_; size_t v___x_526_; uint64_t v___x_527_; size_t v___x_528_; lean_object* v___x_529_; 
v___x_524_ = lean_ptr_addr(v_x_523_);
v___x_525_ = ((size_t)3ULL);
v___x_526_ = lean_usize_shift_right(v___x_524_, v___x_525_);
v___x_527_ = lean_usize_to_uint64(v___x_526_);
v___x_528_ = lean_uint64_to_usize(v___x_527_);
v___x_529_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___redArg(v_x_522_, v___x_528_, v_x_523_);
return v___x_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg___boxed(lean_object* v_x_530_, lean_object* v_x_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(v_x_530_, v_x_531_);
lean_dec_ref(v_x_531_);
lean_dec_ref(v_x_530_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___redArg(lean_object* v_a_533_, lean_object* v_x_534_){
_start:
{
if (!lean_is_scalar(v_x_534_))
{
lean_object* v_key_536_; lean_object* v_value_537_; lean_object* v_tail_538_; lean_object* v_fst_539_; lean_object* v_snd_540_; lean_object* v_fst_541_; lean_object* v_snd_542_; size_t v___x_543_; size_t v___x_544_; uint8_t v___x_545_; 
v_key_536_ = lean_ctor_get(v_x_534_, 0);
v_value_537_ = lean_ctor_get(v_x_534_, 1);
v_tail_538_ = lean_ctor_get(v_x_534_, 2);
v_fst_539_ = lean_ctor_get(v_key_536_, 0);
v_snd_540_ = lean_ctor_get(v_key_536_, 1);
v_fst_541_ = lean_ctor_get(v_a_533_, 0);
v_snd_542_ = lean_ctor_get(v_a_533_, 1);
v___x_543_ = lean_ptr_addr(v_fst_539_);
v___x_544_ = lean_ptr_addr(v_fst_541_);
v___x_545_ = lean_usize_dec_eq(v___x_543_, v___x_544_);
if (v___x_545_ == 0)
{
v_x_534_ = v_tail_538_;
goto _start;
}
else
{
uint8_t v___x_547_; 
v___x_547_ = lean_nat_dec_eq(v_snd_540_, v_snd_542_);
if (v___x_547_ == 0)
{
v_x_534_ = v_tail_538_;
goto _start;
}
else
{
lean_object* v___x_549_; 
lean_inc(v_value_537_);
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v_value_537_);
return v___x_549_;
}
}
}
else
{
lean_object* v___x_535_; 
v___x_535_ = lean_box(0);
return v___x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___redArg___boxed(lean_object* v_a_550_, lean_object* v_x_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___redArg(v_a_550_, v_x_551_);
lean_dec(v_x_551_);
lean_dec_ref(v_a_550_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg(lean_object* v_m_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_buckets_555_; lean_object* v_fst_556_; lean_object* v_snd_557_; lean_object* v___x_558_; size_t v___x_559_; size_t v___x_560_; size_t v___x_561_; uint64_t v___x_562_; uint64_t v___x_563_; uint64_t v___x_564_; uint64_t v___x_565_; uint64_t v___x_566_; uint64_t v_fold_567_; uint64_t v___x_568_; uint64_t v___x_569_; uint64_t v___x_570_; size_t v___x_571_; size_t v___x_572_; size_t v___x_573_; size_t v___x_574_; size_t v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v_buckets_555_ = lean_ctor_get(v_m_553_, 1);
v_fst_556_ = lean_ctor_get(v_a_554_, 0);
v_snd_557_ = lean_ctor_get(v_a_554_, 1);
v___x_558_ = lean_array_get_size(v_buckets_555_);
v___x_559_ = lean_ptr_addr(v_fst_556_);
v___x_560_ = ((size_t)3ULL);
v___x_561_ = lean_usize_shift_right(v___x_559_, v___x_560_);
v___x_562_ = lean_usize_to_uint64(v___x_561_);
v___x_563_ = lean_uint64_of_nat(v_snd_557_);
v___x_564_ = lean_uint64_mix_hash(v___x_562_, v___x_563_);
v___x_565_ = 32ULL;
v___x_566_ = lean_uint64_shift_right(v___x_564_, v___x_565_);
v_fold_567_ = lean_uint64_xor(v___x_564_, v___x_566_);
v___x_568_ = 16ULL;
v___x_569_ = lean_uint64_shift_right(v_fold_567_, v___x_568_);
v___x_570_ = lean_uint64_xor(v_fold_567_, v___x_569_);
v___x_571_ = lean_uint64_to_usize(v___x_570_);
v___x_572_ = lean_usize_of_nat(v___x_558_);
v___x_573_ = ((size_t)1ULL);
v___x_574_ = lean_usize_sub(v___x_572_, v___x_573_);
v___x_575_ = lean_usize_land(v___x_571_, v___x_574_);
v___x_576_ = lean_array_uget_borrowed(v_buckets_555_, v___x_575_);
v___x_577_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___redArg(v_a_554_, v___x_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg___boxed(lean_object* v_m_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg(v_m_578_, v_a_579_);
lean_dec_ref(v_a_579_);
lean_dec_ref(v_m_578_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8(lean_object* v_x_581_, uint8_t v_bi_582_, lean_object* v_t_583_, lean_object* v_b_584_, lean_object* v___y_585_, uint8_t v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v___y_590_; lean_object* v___y_591_; 
if (v___y_586_ == 0)
{
v___y_590_ = v___y_585_;
v___y_591_ = v___y_588_;
goto v___jp_589_;
}
else
{
lean_object* v___x_613_; 
v___x_613_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_583_, v___y_586_, v___y_587_, v___y_588_);
if (lean_ptr_tag(v___x_613_) == 0)
{
lean_object* v_a_614_; lean_object* v___x_615_; 
v_a_614_ = lean_ctor_get(v___x_613_, 1);
lean_inc(v_a_614_);
lean_dec_ref_known(v___x_613_, 2);
v___x_615_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_584_, v___y_586_, v___y_587_, v_a_614_);
if (lean_ptr_tag(v___x_615_) == 0)
{
lean_object* v_a_616_; 
v_a_616_ = lean_ctor_get(v___x_615_, 1);
lean_inc(v_a_616_);
lean_dec_ref_known(v___x_615_, 2);
v___y_590_ = v___y_585_;
v___y_591_ = v_a_616_;
goto v___jp_589_;
}
else
{
lean_object* v_a_617_; lean_object* v_a_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_625_; 
lean_dec_ref(v___y_585_);
lean_dec_ref(v_b_584_);
lean_dec_ref(v_t_583_);
lean_dec(v_x_581_);
v_a_617_ = lean_ctor_get(v___x_615_, 0);
v_a_618_ = lean_ctor_get(v___x_615_, 1);
v_isSharedCheck_625_ = !lean_is_exclusive(v___x_615_);
if (v_isSharedCheck_625_ == 0)
{
v___x_620_ = v___x_615_;
v_isShared_621_ = v_isSharedCheck_625_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_a_618_);
lean_inc(v_a_617_);
lean_dec(v___x_615_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_625_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_623_; 
if (v_isShared_621_ == 0)
{
v___x_623_ = v___x_620_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_a_617_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_a_618_);
v___x_623_ = v_reuseFailAlloc_624_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
return v___x_623_;
}
}
}
}
else
{
lean_object* v_a_626_; lean_object* v_a_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_634_; 
lean_dec_ref(v___y_585_);
lean_dec_ref(v_b_584_);
lean_dec_ref(v_t_583_);
lean_dec(v_x_581_);
v_a_626_ = lean_ctor_get(v___x_613_, 0);
v_a_627_ = lean_ctor_get(v___x_613_, 1);
v_isSharedCheck_634_ = !lean_is_exclusive(v___x_613_);
if (v_isSharedCheck_634_ == 0)
{
v___x_629_ = v___x_613_;
v_isShared_630_ = v_isSharedCheck_634_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_a_627_);
lean_inc(v_a_626_);
lean_dec(v___x_613_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_634_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v___x_632_; 
if (v_isShared_630_ == 0)
{
v___x_632_ = v___x_629_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_a_626_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_a_627_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
}
v___jp_589_:
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = l_Lean_Expr_forallE___override(v_x_581_, v_t_583_, v_b_584_, v_bi_582_);
v___x_593_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_592_, v___y_591_);
if (lean_ptr_tag(v___x_593_) == 0)
{
lean_object* v_a_594_; lean_object* v_a_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_603_; 
v_a_594_ = lean_ctor_get(v___x_593_, 0);
v_a_595_ = lean_ctor_get(v___x_593_, 1);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_603_ == 0)
{
v___x_597_ = v___x_593_;
v_isShared_598_ = v_isSharedCheck_603_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_a_595_);
lean_inc(v_a_594_);
lean_dec(v___x_593_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_603_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_599_, 0, v_a_594_);
lean_ctor_set(v___x_599_, 1, v___y_590_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 0, v___x_599_);
v___x_601_ = v___x_597_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v___x_599_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_a_595_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
else
{
lean_object* v_a_604_; lean_object* v_a_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_612_; 
lean_dec_ref(v___y_590_);
v_a_604_ = lean_ctor_get(v___x_593_, 0);
v_a_605_ = lean_ctor_get(v___x_593_, 1);
v_isSharedCheck_612_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_612_ == 0)
{
v___x_607_ = v___x_593_;
v_isShared_608_ = v_isSharedCheck_612_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_a_605_);
lean_inc(v_a_604_);
lean_dec(v___x_593_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_612_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_610_; 
if (v_isShared_608_ == 0)
{
v___x_610_ = v___x_607_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_a_604_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_a_605_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8___boxed(lean_object* v_x_635_, lean_object* v_bi_636_, lean_object* v_t_637_, lean_object* v_b_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
uint8_t v_bi_boxed_643_; uint8_t v___y_15252__boxed_644_; lean_object* v_res_645_; 
v_bi_boxed_643_ = lean_unbox(v_bi_636_);
v___y_15252__boxed_644_ = lean_unbox(v___y_640_);
v_res_645_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8(v_x_635_, v_bi_boxed_643_, v_t_637_, v_b_638_, v___y_639_, v___y_15252__boxed_644_, v___y_641_, v___y_642_);
lean_dec_ref(v___y_641_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7(lean_object* v_x_646_, uint8_t v_bi_647_, lean_object* v_t_648_, lean_object* v_b_649_, lean_object* v___y_650_, uint8_t v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v___y_655_; lean_object* v___y_656_; 
if (v___y_651_ == 0)
{
v___y_655_ = v___y_650_;
v___y_656_ = v___y_653_;
goto v___jp_654_;
}
else
{
lean_object* v___x_678_; 
v___x_678_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_648_, v___y_651_, v___y_652_, v___y_653_);
if (lean_ptr_tag(v___x_678_) == 0)
{
lean_object* v_a_679_; lean_object* v___x_680_; 
v_a_679_ = lean_ctor_get(v___x_678_, 1);
lean_inc(v_a_679_);
lean_dec_ref_known(v___x_678_, 2);
v___x_680_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_649_, v___y_651_, v___y_652_, v_a_679_);
if (lean_ptr_tag(v___x_680_) == 0)
{
lean_object* v_a_681_; 
v_a_681_ = lean_ctor_get(v___x_680_, 1);
lean_inc(v_a_681_);
lean_dec_ref_known(v___x_680_, 2);
v___y_655_ = v___y_650_;
v___y_656_ = v_a_681_;
goto v___jp_654_;
}
else
{
lean_object* v_a_682_; lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
lean_dec_ref(v___y_650_);
lean_dec_ref(v_b_649_);
lean_dec_ref(v_t_648_);
lean_dec(v_x_646_);
v_a_682_ = lean_ctor_get(v___x_680_, 0);
v_a_683_ = lean_ctor_get(v___x_680_, 1);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_680_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_inc(v_a_682_);
lean_dec(v___x_680_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_682_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
else
{
lean_object* v_a_691_; lean_object* v_a_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_699_; 
lean_dec_ref(v___y_650_);
lean_dec_ref(v_b_649_);
lean_dec_ref(v_t_648_);
lean_dec(v_x_646_);
v_a_691_ = lean_ctor_get(v___x_678_, 0);
v_a_692_ = lean_ctor_get(v___x_678_, 1);
v_isSharedCheck_699_ = !lean_is_exclusive(v___x_678_);
if (v_isSharedCheck_699_ == 0)
{
v___x_694_ = v___x_678_;
v_isShared_695_ = v_isSharedCheck_699_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_a_692_);
lean_inc(v_a_691_);
lean_dec(v___x_678_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_699_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_697_; 
if (v_isShared_695_ == 0)
{
v___x_697_ = v___x_694_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_a_691_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_a_692_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
return v___x_697_;
}
}
}
}
v___jp_654_:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = l_Lean_Expr_lam___override(v_x_646_, v_t_648_, v_b_649_, v_bi_647_);
v___x_658_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_657_, v___y_656_);
if (lean_ptr_tag(v___x_658_) == 0)
{
lean_object* v_a_659_; lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_668_; 
v_a_659_ = lean_ctor_get(v___x_658_, 0);
v_a_660_ = lean_ctor_get(v___x_658_, 1);
v_isSharedCheck_668_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_668_ == 0)
{
v___x_662_ = v___x_658_;
v_isShared_663_ = v_isSharedCheck_668_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_inc(v_a_659_);
lean_dec(v___x_658_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_668_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_664_; lean_object* v___x_666_; 
v___x_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_664_, 0, v_a_659_);
lean_ctor_set(v___x_664_, 1, v___y_655_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v___x_664_);
v___x_666_ = v___x_662_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_664_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v_a_660_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
}
else
{
lean_object* v_a_669_; lean_object* v_a_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_677_; 
lean_dec_ref(v___y_655_);
v_a_669_ = lean_ctor_get(v___x_658_, 0);
v_a_670_ = lean_ctor_get(v___x_658_, 1);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_677_ == 0)
{
v___x_672_ = v___x_658_;
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_a_670_);
lean_inc(v_a_669_);
lean_dec(v___x_658_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
lean_object* v___x_675_; 
if (v_isShared_673_ == 0)
{
v___x_675_ = v___x_672_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_a_669_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_a_670_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7___boxed(lean_object* v_x_700_, lean_object* v_bi_701_, lean_object* v_t_702_, lean_object* v_b_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
uint8_t v_bi_boxed_708_; uint8_t v___y_15358__boxed_709_; lean_object* v_res_710_; 
v_bi_boxed_708_ = lean_unbox(v_bi_701_);
v___y_15358__boxed_709_ = lean_unbox(v___y_705_);
v_res_710_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7(v_x_700_, v_bi_boxed_708_, v_t_702_, v_b_703_, v___y_704_, v___y_15358__boxed_709_, v___y_706_, v___y_707_);
lean_dec_ref(v___y_706_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(lean_object* v_x_711_, lean_object* v_t_712_, lean_object* v_v_713_, lean_object* v_b_714_, uint8_t v_nondep_715_, lean_object* v___y_716_, uint8_t v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
lean_object* v___y_721_; lean_object* v___y_722_; 
if (v___y_717_ == 0)
{
v___y_721_ = v___y_716_;
v___y_722_ = v___y_719_;
goto v___jp_720_;
}
else
{
lean_object* v___x_744_; 
v___x_744_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_t_712_, v___y_717_, v___y_718_, v___y_719_);
if (lean_ptr_tag(v___x_744_) == 0)
{
lean_object* v_a_745_; lean_object* v___x_746_; 
v_a_745_ = lean_ctor_get(v___x_744_, 1);
lean_inc(v_a_745_);
lean_dec_ref_known(v___x_744_, 2);
v___x_746_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_v_713_, v___y_717_, v___y_718_, v_a_745_);
if (lean_ptr_tag(v___x_746_) == 0)
{
lean_object* v_a_747_; lean_object* v___x_748_; 
v_a_747_ = lean_ctor_get(v___x_746_, 1);
lean_inc(v_a_747_);
lean_dec_ref_known(v___x_746_, 2);
v___x_748_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_b_714_, v___y_717_, v___y_718_, v_a_747_);
if (lean_ptr_tag(v___x_748_) == 0)
{
lean_object* v_a_749_; 
v_a_749_ = lean_ctor_get(v___x_748_, 1);
lean_inc(v_a_749_);
lean_dec_ref_known(v___x_748_, 2);
v___y_721_ = v___y_716_;
v___y_722_ = v_a_749_;
goto v___jp_720_;
}
else
{
lean_object* v_a_750_; lean_object* v_a_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_758_; 
lean_dec_ref(v___y_716_);
lean_dec_ref(v_b_714_);
lean_dec_ref(v_v_713_);
lean_dec_ref(v_t_712_);
lean_dec(v_x_711_);
v_a_750_ = lean_ctor_get(v___x_748_, 0);
v_a_751_ = lean_ctor_get(v___x_748_, 1);
v_isSharedCheck_758_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_758_ == 0)
{
v___x_753_ = v___x_748_;
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_a_751_);
lean_inc(v_a_750_);
lean_dec(v___x_748_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_756_; 
if (v_isShared_754_ == 0)
{
v___x_756_ = v___x_753_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_750_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_a_751_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
else
{
lean_object* v_a_759_; lean_object* v_a_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_767_; 
lean_dec_ref(v___y_716_);
lean_dec_ref(v_b_714_);
lean_dec_ref(v_v_713_);
lean_dec_ref(v_t_712_);
lean_dec(v_x_711_);
v_a_759_ = lean_ctor_get(v___x_746_, 0);
v_a_760_ = lean_ctor_get(v___x_746_, 1);
v_isSharedCheck_767_ = !lean_is_exclusive(v___x_746_);
if (v_isSharedCheck_767_ == 0)
{
v___x_762_ = v___x_746_;
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_a_760_);
lean_inc(v_a_759_);
lean_dec(v___x_746_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_a_759_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_a_760_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
else
{
lean_object* v_a_768_; lean_object* v_a_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_776_; 
lean_dec_ref(v___y_716_);
lean_dec_ref(v_b_714_);
lean_dec_ref(v_v_713_);
lean_dec_ref(v_t_712_);
lean_dec(v_x_711_);
v_a_768_ = lean_ctor_get(v___x_744_, 0);
v_a_769_ = lean_ctor_get(v___x_744_, 1);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_776_ == 0)
{
v___x_771_ = v___x_744_;
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_a_769_);
lean_inc(v_a_768_);
lean_dec(v___x_744_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_774_; 
if (v_isShared_772_ == 0)
{
v___x_774_ = v___x_771_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_a_768_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_a_769_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
}
v___jp_720_:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = l_Lean_Expr_letE___override(v_x_711_, v_t_712_, v_v_713_, v_b_714_, v_nondep_715_);
v___x_724_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_723_, v___y_722_);
if (lean_ptr_tag(v___x_724_) == 0)
{
lean_object* v_a_725_; lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_734_; 
v_a_725_ = lean_ctor_get(v___x_724_, 0);
v_a_726_ = lean_ctor_get(v___x_724_, 1);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_734_ == 0)
{
v___x_728_ = v___x_724_;
v_isShared_729_ = v_isSharedCheck_734_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_inc(v_a_725_);
lean_dec(v___x_724_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_734_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_732_; 
v___x_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_730_, 0, v_a_725_);
lean_ctor_set(v___x_730_, 1, v___y_721_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_730_);
v___x_732_ = v___x_728_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_730_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_a_726_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
else
{
lean_object* v_a_735_; lean_object* v_a_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_743_; 
lean_dec_ref(v___y_721_);
v_a_735_ = lean_ctor_get(v___x_724_, 0);
v_a_736_ = lean_ctor_get(v___x_724_, 1);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_743_ == 0)
{
v___x_738_ = v___x_724_;
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_a_736_);
lean_inc(v_a_735_);
lean_dec(v___x_724_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_741_; 
if (v_isShared_739_ == 0)
{
v___x_741_ = v___x_738_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_a_735_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_a_736_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9___boxed(lean_object* v_x_777_, lean_object* v_t_778_, lean_object* v_v_779_, lean_object* v_b_780_, lean_object* v_nondep_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
uint8_t v_nondep_boxed_786_; uint8_t v___y_15464__boxed_787_; lean_object* v_res_788_; 
v_nondep_boxed_786_ = lean_unbox(v_nondep_781_);
v___y_15464__boxed_787_ = lean_unbox(v___y_783_);
v_res_788_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(v_x_777_, v_t_778_, v_v_779_, v_b_780_, v_nondep_boxed_786_, v___y_782_, v___y_15464__boxed_787_, v___y_784_, v___y_785_);
lean_dec_ref(v___y_784_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6(lean_object* v_f_789_, lean_object* v_a_790_, lean_object* v___y_791_, uint8_t v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v___y_796_; lean_object* v___y_797_; 
if (v___y_792_ == 0)
{
v___y_796_ = v___y_791_;
v___y_797_ = v___y_794_;
goto v___jp_795_;
}
else
{
lean_object* v___x_819_; 
v___x_819_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_f_789_, v___y_792_, v___y_793_, v___y_794_);
if (lean_ptr_tag(v___x_819_) == 0)
{
lean_object* v_a_820_; lean_object* v___x_821_; 
v_a_820_ = lean_ctor_get(v___x_819_, 1);
lean_inc(v_a_820_);
lean_dec_ref_known(v___x_819_, 2);
v___x_821_ = l_Lean_Meta_Sym_Internal_Builder_assertShared(v_a_790_, v___y_792_, v___y_793_, v_a_820_);
if (lean_ptr_tag(v___x_821_) == 0)
{
lean_object* v_a_822_; 
v_a_822_ = lean_ctor_get(v___x_821_, 1);
lean_inc(v_a_822_);
lean_dec_ref_known(v___x_821_, 2);
v___y_796_ = v___y_791_;
v___y_797_ = v_a_822_;
goto v___jp_795_;
}
else
{
lean_object* v_a_823_; lean_object* v_a_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_831_; 
lean_dec_ref(v___y_791_);
lean_dec_ref(v_a_790_);
lean_dec_ref(v_f_789_);
v_a_823_ = lean_ctor_get(v___x_821_, 0);
v_a_824_ = lean_ctor_get(v___x_821_, 1);
v_isSharedCheck_831_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_831_ == 0)
{
v___x_826_ = v___x_821_;
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_a_824_);
lean_inc(v_a_823_);
lean_dec(v___x_821_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_829_; 
if (v_isShared_827_ == 0)
{
v___x_829_ = v___x_826_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_a_823_);
lean_ctor_set(v_reuseFailAlloc_830_, 1, v_a_824_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
}
}
else
{
lean_object* v_a_832_; lean_object* v_a_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_840_; 
lean_dec_ref(v___y_791_);
lean_dec_ref(v_a_790_);
lean_dec_ref(v_f_789_);
v_a_832_ = lean_ctor_get(v___x_819_, 0);
v_a_833_ = lean_ctor_get(v___x_819_, 1);
v_isSharedCheck_840_ = !lean_is_exclusive(v___x_819_);
if (v_isSharedCheck_840_ == 0)
{
v___x_835_ = v___x_819_;
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_a_833_);
lean_inc(v_a_832_);
lean_dec(v___x_819_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___x_838_; 
if (v_isShared_836_ == 0)
{
v___x_838_ = v___x_835_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_a_832_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v_a_833_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
return v___x_838_;
}
}
}
}
v___jp_795_:
{
lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_798_ = l_Lean_Expr_app___override(v_f_789_, v_a_790_);
v___x_799_ = l_Lean_Meta_Sym_Internal_Builder_share1___redArg(v___x_798_, v___y_797_);
if (lean_ptr_tag(v___x_799_) == 0)
{
lean_object* v_a_800_; lean_object* v_a_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_809_; 
v_a_800_ = lean_ctor_get(v___x_799_, 0);
v_a_801_ = lean_ctor_get(v___x_799_, 1);
v_isSharedCheck_809_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_809_ == 0)
{
v___x_803_ = v___x_799_;
v_isShared_804_ = v_isSharedCheck_809_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_a_801_);
lean_inc(v_a_800_);
lean_dec(v___x_799_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_809_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_805_; lean_object* v___x_807_; 
v___x_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_805_, 0, v_a_800_);
lean_ctor_set(v___x_805_, 1, v___y_796_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 0, v___x_805_);
v___x_807_ = v___x_803_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v___x_805_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_a_801_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
else
{
lean_object* v_a_810_; lean_object* v_a_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_818_; 
lean_dec_ref(v___y_796_);
v_a_810_ = lean_ctor_get(v___x_799_, 0);
v_a_811_ = lean_ctor_get(v___x_799_, 1);
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_818_ == 0)
{
v___x_813_ = v___x_799_;
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_a_811_);
lean_inc(v_a_810_);
lean_dec(v___x_799_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_816_; 
if (v_isShared_814_ == 0)
{
v___x_816_ = v___x_813_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_a_810_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v_a_811_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6___boxed(lean_object* v_f_841_, lean_object* v_a_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
uint8_t v___y_15593__boxed_847_; lean_object* v_res_848_; 
v___y_15593__boxed_847_ = lean_unbox(v___y_844_);
v_res_848_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6(v_f_841_, v_a_842_, v___y_843_, v___y_15593__boxed_847_, v___y_845_, v___y_846_);
lean_dec_ref(v___y_845_);
return v_res_848_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3(void){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_852_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__2));
v___x_853_ = lean_unsigned_to_nat(67u);
v___x_854_ = lean_unsigned_to_nat(35u);
v___x_855_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__1));
v___x_856_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__0));
v___x_857_ = l_mkPanicMessageWithDecl(v___x_856_, v___x_855_, v___x_854_, v___x_853_, v___x_852_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4(lean_object* v_minIndex_858_, lean_object* v___x_859_, lean_object* v___x_860_, lean_object* v_start_861_, lean_object* v_xs_862_, lean_object* v___x_863_, lean_object* v_e_864_, lean_object* v_offset_865_, lean_object* v_a_866_, uint8_t v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_){
_start:
{
switch(lean_ptr_tag(v_e_864_))
{
case 5:
{
lean_object* v_fn_870_; lean_object* v_arg_871_; lean_object* v___x_872_; 
v_fn_870_ = lean_ctor_get(v_e_864_, 0);
v_arg_871_ = lean_ctor_get(v_e_864_, 1);
lean_inc(v_offset_865_);
lean_inc_ref(v_fn_870_);
v___x_872_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_fn_870_, v_offset_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
if (lean_ptr_tag(v___x_872_) == 0)
{
lean_object* v_a_873_; lean_object* v_a_874_; lean_object* v_fst_875_; lean_object* v_snd_876_; lean_object* v___x_877_; 
v_a_873_ = lean_ctor_get(v___x_872_, 0);
lean_inc(v_a_873_);
v_a_874_ = lean_ctor_get(v___x_872_, 1);
lean_inc(v_a_874_);
lean_dec_ref_known(v___x_872_, 2);
v_fst_875_ = lean_ctor_get(v_a_873_, 0);
lean_inc(v_fst_875_);
v_snd_876_ = lean_ctor_get(v_a_873_, 1);
lean_inc(v_snd_876_);
lean_dec(v_a_873_);
lean_inc_ref(v_arg_871_);
v___x_877_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_arg_871_, v_offset_865_, v_snd_876_, v_a_867_, v_a_868_, v_a_874_);
if (lean_ptr_tag(v___x_877_) == 0)
{
lean_object* v_a_878_; lean_object* v_a_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_903_; 
v_a_878_ = lean_ctor_get(v___x_877_, 0);
v_a_879_ = lean_ctor_get(v___x_877_, 1);
v_isSharedCheck_903_ = !lean_is_exclusive(v___x_877_);
if (v_isSharedCheck_903_ == 0)
{
v___x_881_ = v___x_877_;
v_isShared_882_ = v_isSharedCheck_903_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_a_879_);
lean_inc(v_a_878_);
lean_dec(v___x_877_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_903_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v_fst_883_; lean_object* v_snd_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_902_; 
v_fst_883_ = lean_ctor_get(v_a_878_, 0);
v_snd_884_ = lean_ctor_get(v_a_878_, 1);
v_isSharedCheck_902_ = !lean_is_exclusive(v_a_878_);
if (v_isSharedCheck_902_ == 0)
{
v___x_886_ = v_a_878_;
v_isShared_887_ = v_isSharedCheck_902_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_snd_884_);
lean_inc(v_fst_883_);
lean_dec(v_a_878_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_902_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
size_t v___x_888_; size_t v___x_889_; uint8_t v___x_890_; 
v___x_888_ = lean_ptr_addr(v_fn_870_);
v___x_889_ = lean_ptr_addr(v_fst_875_);
v___x_890_ = lean_usize_dec_eq(v___x_888_, v___x_889_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; 
lean_del_object(v___x_886_);
lean_del_object(v___x_881_);
lean_dec_ref_known(v_e_864_, 2);
v___x_891_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6(v_fst_875_, v_fst_883_, v_snd_884_, v_a_867_, v_a_868_, v_a_879_);
return v___x_891_;
}
else
{
size_t v___x_892_; size_t v___x_893_; uint8_t v___x_894_; 
v___x_892_ = lean_ptr_addr(v_arg_871_);
v___x_893_ = lean_ptr_addr(v_fst_883_);
v___x_894_ = lean_usize_dec_eq(v___x_892_, v___x_893_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; 
lean_del_object(v___x_886_);
lean_del_object(v___x_881_);
lean_dec_ref_known(v_e_864_, 2);
v___x_895_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6(v_fst_875_, v_fst_883_, v_snd_884_, v_a_867_, v_a_868_, v_a_879_);
return v___x_895_;
}
else
{
lean_object* v___x_897_; 
lean_dec(v_fst_883_);
lean_dec(v_fst_875_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 0, v_e_864_);
v___x_897_ = v___x_886_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_e_864_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_snd_884_);
v___x_897_ = v_reuseFailAlloc_901_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
lean_object* v___x_899_; 
if (v_isShared_882_ == 0)
{
lean_ctor_set(v___x_881_, 0, v___x_897_);
v___x_899_ = v___x_881_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_897_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_a_879_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_875_);
lean_dec_ref_known(v_e_864_, 2);
return v___x_877_;
}
}
else
{
lean_dec_ref_known(v_e_864_, 2);
lean_dec(v_offset_865_);
return v___x_872_;
}
}
case 6:
{
lean_object* v_binderName_904_; lean_object* v_binderType_905_; lean_object* v_body_906_; uint8_t v_binderInfo_907_; lean_object* v___x_908_; 
v_binderName_904_ = lean_ctor_get(v_e_864_, 0);
v_binderType_905_ = lean_ctor_get(v_e_864_, 1);
v_body_906_ = lean_ctor_get(v_e_864_, 2);
v_binderInfo_907_ = lean_ctor_get_uint8(v_e_864_, sizeof(void*)*3 + 8);
lean_inc(v_offset_865_);
lean_inc_ref(v_binderType_905_);
v___x_908_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_binderType_905_, v_offset_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
if (lean_ptr_tag(v___x_908_) == 0)
{
lean_object* v_a_909_; lean_object* v_a_910_; lean_object* v_fst_911_; lean_object* v_snd_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v_a_909_ = lean_ctor_get(v___x_908_, 0);
lean_inc(v_a_909_);
v_a_910_ = lean_ctor_get(v___x_908_, 1);
lean_inc(v_a_910_);
lean_dec_ref_known(v___x_908_, 2);
v_fst_911_ = lean_ctor_get(v_a_909_, 0);
lean_inc(v_fst_911_);
v_snd_912_ = lean_ctor_get(v_a_909_, 1);
lean_inc(v_snd_912_);
lean_dec(v_a_909_);
v___x_913_ = lean_unsigned_to_nat(1u);
v___x_914_ = lean_nat_add(v_offset_865_, v___x_913_);
lean_dec(v_offset_865_);
lean_inc_ref(v_body_906_);
v___x_915_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_body_906_, v___x_914_, v_snd_912_, v_a_867_, v_a_868_, v_a_910_);
if (lean_ptr_tag(v___x_915_) == 0)
{
lean_object* v_a_916_; lean_object* v_a_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_941_; 
v_a_916_ = lean_ctor_get(v___x_915_, 0);
v_a_917_ = lean_ctor_get(v___x_915_, 1);
v_isSharedCheck_941_ = !lean_is_exclusive(v___x_915_);
if (v_isSharedCheck_941_ == 0)
{
v___x_919_ = v___x_915_;
v_isShared_920_ = v_isSharedCheck_941_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_a_917_);
lean_inc(v_a_916_);
lean_dec(v___x_915_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_941_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v_fst_921_; lean_object* v_snd_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_940_; 
v_fst_921_ = lean_ctor_get(v_a_916_, 0);
v_snd_922_ = lean_ctor_get(v_a_916_, 1);
v_isSharedCheck_940_ = !lean_is_exclusive(v_a_916_);
if (v_isSharedCheck_940_ == 0)
{
v___x_924_ = v_a_916_;
v_isShared_925_ = v_isSharedCheck_940_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_snd_922_);
lean_inc(v_fst_921_);
lean_dec(v_a_916_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_940_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
size_t v___x_926_; size_t v___x_927_; uint8_t v___x_928_; 
v___x_926_ = lean_ptr_addr(v_binderType_905_);
v___x_927_ = lean_ptr_addr(v_fst_911_);
v___x_928_ = lean_usize_dec_eq(v___x_926_, v___x_927_);
if (v___x_928_ == 0)
{
lean_object* v___x_929_; 
lean_inc(v_binderName_904_);
lean_del_object(v___x_924_);
lean_del_object(v___x_919_);
lean_dec_ref_known(v_e_864_, 3);
v___x_929_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7(v_binderName_904_, v_binderInfo_907_, v_fst_911_, v_fst_921_, v_snd_922_, v_a_867_, v_a_868_, v_a_917_);
return v___x_929_;
}
else
{
size_t v___x_930_; size_t v___x_931_; uint8_t v___x_932_; 
v___x_930_ = lean_ptr_addr(v_body_906_);
v___x_931_ = lean_ptr_addr(v_fst_921_);
v___x_932_ = lean_usize_dec_eq(v___x_930_, v___x_931_);
if (v___x_932_ == 0)
{
lean_object* v___x_933_; 
lean_inc(v_binderName_904_);
lean_del_object(v___x_924_);
lean_del_object(v___x_919_);
lean_dec_ref_known(v_e_864_, 3);
v___x_933_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7(v_binderName_904_, v_binderInfo_907_, v_fst_911_, v_fst_921_, v_snd_922_, v_a_867_, v_a_868_, v_a_917_);
return v___x_933_;
}
else
{
lean_object* v___x_935_; 
lean_dec(v_fst_921_);
lean_dec(v_fst_911_);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 0, v_e_864_);
v___x_935_ = v___x_924_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_e_864_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_snd_922_);
v___x_935_ = v_reuseFailAlloc_939_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
lean_object* v___x_937_; 
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 0, v___x_935_);
v___x_937_ = v___x_919_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v___x_935_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v_a_917_);
v___x_937_ = v_reuseFailAlloc_938_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
return v___x_937_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_911_);
lean_dec_ref_known(v_e_864_, 3);
return v___x_915_;
}
}
else
{
lean_dec_ref_known(v_e_864_, 3);
lean_dec(v_offset_865_);
return v___x_908_;
}
}
case 7:
{
lean_object* v_binderName_942_; lean_object* v_binderType_943_; lean_object* v_body_944_; uint8_t v_binderInfo_945_; lean_object* v___x_946_; 
v_binderName_942_ = lean_ctor_get(v_e_864_, 0);
v_binderType_943_ = lean_ctor_get(v_e_864_, 1);
v_body_944_ = lean_ctor_get(v_e_864_, 2);
v_binderInfo_945_ = lean_ctor_get_uint8(v_e_864_, sizeof(void*)*3 + 8);
lean_inc(v_offset_865_);
lean_inc_ref(v_binderType_943_);
v___x_946_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_binderType_943_, v_offset_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
if (lean_ptr_tag(v___x_946_) == 0)
{
lean_object* v_a_947_; lean_object* v_a_948_; lean_object* v_fst_949_; lean_object* v_snd_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; 
v_a_947_ = lean_ctor_get(v___x_946_, 0);
lean_inc(v_a_947_);
v_a_948_ = lean_ctor_get(v___x_946_, 1);
lean_inc(v_a_948_);
lean_dec_ref_known(v___x_946_, 2);
v_fst_949_ = lean_ctor_get(v_a_947_, 0);
lean_inc(v_fst_949_);
v_snd_950_ = lean_ctor_get(v_a_947_, 1);
lean_inc(v_snd_950_);
lean_dec(v_a_947_);
v___x_951_ = lean_unsigned_to_nat(1u);
v___x_952_ = lean_nat_add(v_offset_865_, v___x_951_);
lean_dec(v_offset_865_);
lean_inc_ref(v_body_944_);
v___x_953_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_body_944_, v___x_952_, v_snd_950_, v_a_867_, v_a_868_, v_a_948_);
if (lean_ptr_tag(v___x_953_) == 0)
{
lean_object* v_a_954_; lean_object* v_a_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_979_; 
v_a_954_ = lean_ctor_get(v___x_953_, 0);
v_a_955_ = lean_ctor_get(v___x_953_, 1);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_953_);
if (v_isSharedCheck_979_ == 0)
{
v___x_957_ = v___x_953_;
v_isShared_958_ = v_isSharedCheck_979_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_a_955_);
lean_inc(v_a_954_);
lean_dec(v___x_953_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_979_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v_fst_959_; lean_object* v_snd_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_978_; 
v_fst_959_ = lean_ctor_get(v_a_954_, 0);
v_snd_960_ = lean_ctor_get(v_a_954_, 1);
v_isSharedCheck_978_ = !lean_is_exclusive(v_a_954_);
if (v_isSharedCheck_978_ == 0)
{
v___x_962_ = v_a_954_;
v_isShared_963_ = v_isSharedCheck_978_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_snd_960_);
lean_inc(v_fst_959_);
lean_dec(v_a_954_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_978_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
size_t v___x_964_; size_t v___x_965_; uint8_t v___x_966_; 
v___x_964_ = lean_ptr_addr(v_binderType_943_);
v___x_965_ = lean_ptr_addr(v_fst_949_);
v___x_966_ = lean_usize_dec_eq(v___x_964_, v___x_965_);
if (v___x_966_ == 0)
{
lean_object* v___x_967_; 
lean_inc(v_binderName_942_);
lean_del_object(v___x_962_);
lean_del_object(v___x_957_);
lean_dec_ref_known(v_e_864_, 3);
v___x_967_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8(v_binderName_942_, v_binderInfo_945_, v_fst_949_, v_fst_959_, v_snd_960_, v_a_867_, v_a_868_, v_a_955_);
return v___x_967_;
}
else
{
size_t v___x_968_; size_t v___x_969_; uint8_t v___x_970_; 
v___x_968_ = lean_ptr_addr(v_body_944_);
v___x_969_ = lean_ptr_addr(v_fst_959_);
v___x_970_ = lean_usize_dec_eq(v___x_968_, v___x_969_);
if (v___x_970_ == 0)
{
lean_object* v___x_971_; 
lean_inc(v_binderName_942_);
lean_del_object(v___x_962_);
lean_del_object(v___x_957_);
lean_dec_ref_known(v_e_864_, 3);
v___x_971_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8(v_binderName_942_, v_binderInfo_945_, v_fst_949_, v_fst_959_, v_snd_960_, v_a_867_, v_a_868_, v_a_955_);
return v___x_971_;
}
else
{
lean_object* v___x_973_; 
lean_dec(v_fst_959_);
lean_dec(v_fst_949_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 0, v_e_864_);
v___x_973_ = v___x_962_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_e_864_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_snd_960_);
v___x_973_ = v_reuseFailAlloc_977_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
lean_object* v___x_975_; 
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 0, v___x_973_);
v___x_975_ = v___x_957_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_976_, 1, v_a_955_);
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
}
}
}
else
{
lean_dec(v_fst_949_);
lean_dec_ref_known(v_e_864_, 3);
return v___x_953_;
}
}
else
{
lean_dec_ref_known(v_e_864_, 3);
lean_dec(v_offset_865_);
return v___x_946_;
}
}
case 8:
{
lean_object* v_declName_980_; lean_object* v_type_981_; lean_object* v_value_982_; lean_object* v_body_983_; uint8_t v_nondep_984_; lean_object* v___x_985_; 
v_declName_980_ = lean_ctor_get(v_e_864_, 0);
v_type_981_ = lean_ctor_get(v_e_864_, 1);
v_value_982_ = lean_ctor_get(v_e_864_, 2);
v_body_983_ = lean_ctor_get(v_e_864_, 3);
v_nondep_984_ = lean_ctor_get_uint8(v_e_864_, sizeof(void*)*4 + 8);
lean_inc(v_offset_865_);
lean_inc_ref(v_type_981_);
v___x_985_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_type_981_, v_offset_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
if (lean_ptr_tag(v___x_985_) == 0)
{
lean_object* v_a_986_; lean_object* v_a_987_; lean_object* v_fst_988_; lean_object* v_snd_989_; lean_object* v___x_990_; 
v_a_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_986_);
v_a_987_ = lean_ctor_get(v___x_985_, 1);
lean_inc(v_a_987_);
lean_dec_ref_known(v___x_985_, 2);
v_fst_988_ = lean_ctor_get(v_a_986_, 0);
lean_inc(v_fst_988_);
v_snd_989_ = lean_ctor_get(v_a_986_, 1);
lean_inc(v_snd_989_);
lean_dec(v_a_986_);
lean_inc(v_offset_865_);
lean_inc_ref(v_value_982_);
v___x_990_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_value_982_, v_offset_865_, v_snd_989_, v_a_867_, v_a_868_, v_a_987_);
if (lean_ptr_tag(v___x_990_) == 0)
{
lean_object* v_a_991_; lean_object* v_a_992_; lean_object* v_fst_993_; lean_object* v_snd_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v_a_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_a_991_);
v_a_992_ = lean_ctor_get(v___x_990_, 1);
lean_inc(v_a_992_);
lean_dec_ref_known(v___x_990_, 2);
v_fst_993_ = lean_ctor_get(v_a_991_, 0);
lean_inc(v_fst_993_);
v_snd_994_ = lean_ctor_get(v_a_991_, 1);
lean_inc(v_snd_994_);
lean_dec(v_a_991_);
v___x_995_ = lean_unsigned_to_nat(1u);
v___x_996_ = lean_nat_add(v_offset_865_, v___x_995_);
lean_dec(v_offset_865_);
lean_inc_ref(v_body_983_);
v___x_997_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_body_983_, v___x_996_, v_snd_994_, v_a_867_, v_a_868_, v_a_992_);
if (lean_ptr_tag(v___x_997_) == 0)
{
lean_object* v_a_998_; lean_object* v_a_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1027_; 
v_a_998_ = lean_ctor_get(v___x_997_, 0);
v_a_999_ = lean_ctor_get(v___x_997_, 1);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1001_ = v___x_997_;
v_isShared_1002_ = v_isSharedCheck_1027_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_a_999_);
lean_inc(v_a_998_);
lean_dec(v___x_997_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1027_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v_fst_1003_; lean_object* v_snd_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1026_; 
v_fst_1003_ = lean_ctor_get(v_a_998_, 0);
v_snd_1004_ = lean_ctor_get(v_a_998_, 1);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_a_998_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1006_ = v_a_998_;
v_isShared_1007_ = v_isSharedCheck_1026_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_snd_1004_);
lean_inc(v_fst_1003_);
lean_dec(v_a_998_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1026_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
size_t v___x_1008_; size_t v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = lean_ptr_addr(v_type_981_);
v___x_1009_ = lean_ptr_addr(v_fst_988_);
v___x_1010_ = lean_usize_dec_eq(v___x_1008_, v___x_1009_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; 
lean_inc(v_declName_980_);
lean_del_object(v___x_1006_);
lean_del_object(v___x_1001_);
lean_dec_ref_known(v_e_864_, 4);
v___x_1011_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(v_declName_980_, v_fst_988_, v_fst_993_, v_fst_1003_, v_nondep_984_, v_snd_1004_, v_a_867_, v_a_868_, v_a_999_);
return v___x_1011_;
}
else
{
size_t v___x_1012_; size_t v___x_1013_; uint8_t v___x_1014_; 
v___x_1012_ = lean_ptr_addr(v_value_982_);
v___x_1013_ = lean_ptr_addr(v_fst_993_);
v___x_1014_ = lean_usize_dec_eq(v___x_1012_, v___x_1013_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; 
lean_inc(v_declName_980_);
lean_del_object(v___x_1006_);
lean_del_object(v___x_1001_);
lean_dec_ref_known(v_e_864_, 4);
v___x_1015_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(v_declName_980_, v_fst_988_, v_fst_993_, v_fst_1003_, v_nondep_984_, v_snd_1004_, v_a_867_, v_a_868_, v_a_999_);
return v___x_1015_;
}
else
{
size_t v___x_1016_; size_t v___x_1017_; uint8_t v___x_1018_; 
v___x_1016_ = lean_ptr_addr(v_body_983_);
v___x_1017_ = lean_ptr_addr(v_fst_1003_);
v___x_1018_ = lean_usize_dec_eq(v___x_1016_, v___x_1017_);
if (v___x_1018_ == 0)
{
lean_object* v___x_1019_; 
lean_inc(v_declName_980_);
lean_del_object(v___x_1006_);
lean_del_object(v___x_1001_);
lean_dec_ref_known(v_e_864_, 4);
v___x_1019_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(v_declName_980_, v_fst_988_, v_fst_993_, v_fst_1003_, v_nondep_984_, v_snd_1004_, v_a_867_, v_a_868_, v_a_999_);
return v___x_1019_;
}
else
{
lean_object* v___x_1021_; 
lean_dec(v_fst_1003_);
lean_dec(v_fst_993_);
lean_dec(v_fst_988_);
if (v_isShared_1007_ == 0)
{
lean_ctor_set(v___x_1006_, 0, v_e_864_);
v___x_1021_ = v___x_1006_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v_e_864_);
lean_ctor_set(v_reuseFailAlloc_1025_, 1, v_snd_1004_);
v___x_1021_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
lean_object* v___x_1023_; 
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 0, v___x_1021_);
v___x_1023_ = v___x_1001_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1021_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_a_999_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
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
lean_dec(v_fst_993_);
lean_dec(v_fst_988_);
lean_dec_ref_known(v_e_864_, 4);
return v___x_997_;
}
}
else
{
lean_dec(v_fst_988_);
lean_dec_ref_known(v_e_864_, 4);
lean_dec(v_offset_865_);
return v___x_990_;
}
}
else
{
lean_dec_ref_known(v_e_864_, 4);
lean_dec(v_offset_865_);
return v___x_985_;
}
}
case 10:
{
lean_object* v_data_1028_; lean_object* v_expr_1029_; lean_object* v___x_1030_; 
v_data_1028_ = lean_ctor_get(v_e_864_, 0);
v_expr_1029_ = lean_ctor_get(v_e_864_, 1);
lean_inc_ref(v_expr_1029_);
v___x_1030_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_expr_1029_, v_offset_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
if (lean_ptr_tag(v___x_1030_) == 0)
{
lean_object* v_a_1031_; lean_object* v_a_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1052_; 
v_a_1031_ = lean_ctor_get(v___x_1030_, 0);
v_a_1032_ = lean_ctor_get(v___x_1030_, 1);
v_isSharedCheck_1052_ = !lean_is_exclusive(v___x_1030_);
if (v_isSharedCheck_1052_ == 0)
{
v___x_1034_ = v___x_1030_;
v_isShared_1035_ = v_isSharedCheck_1052_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_a_1032_);
lean_inc(v_a_1031_);
lean_dec(v___x_1030_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1052_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v_fst_1036_; lean_object* v_snd_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1051_; 
v_fst_1036_ = lean_ctor_get(v_a_1031_, 0);
v_snd_1037_ = lean_ctor_get(v_a_1031_, 1);
v_isSharedCheck_1051_ = !lean_is_exclusive(v_a_1031_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1039_ = v_a_1031_;
v_isShared_1040_ = v_isSharedCheck_1051_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_snd_1037_);
lean_inc(v_fst_1036_);
lean_dec(v_a_1031_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1051_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
size_t v___x_1041_; size_t v___x_1042_; uint8_t v___x_1043_; 
v___x_1041_ = lean_ptr_addr(v_expr_1029_);
v___x_1042_ = lean_ptr_addr(v_fst_1036_);
v___x_1043_ = lean_usize_dec_eq(v___x_1041_, v___x_1042_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; 
lean_inc(v_data_1028_);
lean_del_object(v___x_1039_);
lean_del_object(v___x_1034_);
lean_dec_ref_known(v_e_864_, 2);
v___x_1044_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__10(v_data_1028_, v_fst_1036_, v_snd_1037_, v_a_867_, v_a_868_, v_a_1032_);
return v___x_1044_;
}
else
{
lean_object* v___x_1046_; 
lean_dec(v_fst_1036_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 0, v_e_864_);
v___x_1046_ = v___x_1039_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_e_864_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v_snd_1037_);
v___x_1046_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
lean_object* v___x_1048_; 
if (v_isShared_1035_ == 0)
{
lean_ctor_set(v___x_1034_, 0, v___x_1046_);
v___x_1048_ = v___x_1034_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1049_; 
v_reuseFailAlloc_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1049_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1049_, 1, v_a_1032_);
v___x_1048_ = v_reuseFailAlloc_1049_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
return v___x_1048_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_864_, 2);
return v___x_1030_;
}
}
case 11:
{
lean_object* v_typeName_1053_; lean_object* v_idx_1054_; lean_object* v_struct_1055_; lean_object* v___x_1056_; 
v_typeName_1053_ = lean_ctor_get(v_e_864_, 0);
v_idx_1054_ = lean_ctor_get(v_e_864_, 1);
v_struct_1055_ = lean_ctor_get(v_e_864_, 2);
lean_inc_ref(v_struct_1055_);
v___x_1056_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_858_, v___x_859_, v___x_860_, v_start_861_, v_xs_862_, v___x_863_, v_struct_1055_, v_offset_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
if (lean_ptr_tag(v___x_1056_) == 0)
{
lean_object* v_a_1057_; lean_object* v_a_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1078_; 
v_a_1057_ = lean_ctor_get(v___x_1056_, 0);
v_a_1058_ = lean_ctor_get(v___x_1056_, 1);
v_isSharedCheck_1078_ = !lean_is_exclusive(v___x_1056_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1060_ = v___x_1056_;
v_isShared_1061_ = v_isSharedCheck_1078_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_a_1058_);
lean_inc(v_a_1057_);
lean_dec(v___x_1056_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1078_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v_fst_1062_; lean_object* v_snd_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1077_; 
v_fst_1062_ = lean_ctor_get(v_a_1057_, 0);
v_snd_1063_ = lean_ctor_get(v_a_1057_, 1);
v_isSharedCheck_1077_ = !lean_is_exclusive(v_a_1057_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1065_ = v_a_1057_;
v_isShared_1066_ = v_isSharedCheck_1077_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_snd_1063_);
lean_inc(v_fst_1062_);
lean_dec(v_a_1057_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1077_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
size_t v___x_1067_; size_t v___x_1068_; uint8_t v___x_1069_; 
v___x_1067_ = lean_ptr_addr(v_struct_1055_);
v___x_1068_ = lean_ptr_addr(v_fst_1062_);
v___x_1069_ = lean_usize_dec_eq(v___x_1067_, v___x_1068_);
if (v___x_1069_ == 0)
{
lean_object* v___x_1070_; 
lean_inc(v_idx_1054_);
lean_inc(v_typeName_1053_);
lean_del_object(v___x_1065_);
lean_del_object(v___x_1060_);
lean_dec_ref_known(v_e_864_, 3);
v___x_1070_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__11(v_typeName_1053_, v_idx_1054_, v_fst_1062_, v_snd_1063_, v_a_867_, v_a_868_, v_a_1058_);
return v___x_1070_;
}
else
{
lean_object* v___x_1072_; 
lean_dec(v_fst_1062_);
if (v_isShared_1066_ == 0)
{
lean_ctor_set(v___x_1065_, 0, v_e_864_);
v___x_1072_ = v___x_1065_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v_e_864_);
lean_ctor_set(v_reuseFailAlloc_1076_, 1, v_snd_1063_);
v___x_1072_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
lean_object* v___x_1074_; 
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 0, v___x_1072_);
v___x_1074_ = v___x_1060_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_1072_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v_a_1058_);
v___x_1074_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
return v___x_1074_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_864_, 3);
return v___x_1056_;
}
}
default: 
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
lean_dec(v_offset_865_);
lean_dec_ref(v_e_864_);
v___x_1079_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3);
v___x_1080_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12(v___x_1079_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
return v___x_1080_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(lean_object* v_minIndex_1081_, lean_object* v___x_1082_, lean_object* v___x_1083_, lean_object* v_start_1084_, lean_object* v_xs_1085_, lean_object* v___x_1086_, lean_object* v_e_1087_, lean_object* v_offset_1088_, lean_object* v_a_1089_, uint8_t v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_){
_start:
{
lean_object* v_key_1093_; lean_object* v_a_1095_; lean_object* v___y_1109_; lean_object* v___y_1114_; lean_object* v___x_1119_; 
lean_inc(v_offset_1088_);
lean_inc_ref(v_e_1087_);
v_key_1093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1093_, 0, v_e_1087_);
lean_ctor_set(v_key_1093_, 1, v_offset_1088_);
v___x_1119_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg(v_a_1089_, v_key_1093_);
if (lean_obj_tag(v___x_1119_) == 1)
{
lean_object* v_val_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
lean_dec_ref_known(v_key_1093_, 2);
lean_dec(v_offset_1088_);
lean_dec_ref(v_e_1087_);
v_val_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_val_1120_);
lean_dec_ref_known(v___x_1119_, 1);
v___x_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1121_, 0, v_val_1120_);
lean_ctor_set(v___x_1121_, 1, v_a_1089_);
v___x_1122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1121_);
lean_ctor_set(v___x_1122_, 1, v_a_1092_);
return v___x_1122_;
}
else
{
lean_dec(v___x_1119_);
switch(lean_ptr_tag(v_e_1087_))
{
case 1:
{
lean_object* v_fvarId_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v_fvarId_1123_ = lean_ctor_get(v_e_1087_, 0);
v___x_1124_ = lean_unsigned_to_nat(0u);
v___x_1125_ = lean_unsigned_to_nat(1u);
v___x_1126_ = lean_nat_sub(v___x_1083_, v___x_1125_);
v___x_1127_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg(v_start_1084_, v_xs_1085_, v_fvarId_1123_, v___x_1124_, v___x_1126_);
if (lean_obj_tag(v___x_1127_) == 1)
{
lean_object* v_val_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
lean_dec_ref_known(v_e_1087_, 1);
v_val_1128_ = lean_ctor_get(v___x_1127_, 0);
lean_inc(v_val_1128_);
lean_dec_ref_known(v___x_1127_, 1);
v___x_1129_ = lean_nat_add(v_offset_1088_, v_val_1128_);
lean_dec(v_val_1128_);
lean_dec(v_offset_1088_);
v___x_1130_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___redArg(v___x_1129_, v_a_1092_);
if (lean_ptr_tag(v___x_1130_) == 0)
{
lean_object* v_a_1131_; lean_object* v_a_1132_; lean_object* v___x_1133_; 
v_a_1131_ = lean_ctor_get(v___x_1130_, 0);
lean_inc(v_a_1131_);
v_a_1132_ = lean_ctor_get(v___x_1130_, 1);
lean_inc(v_a_1132_);
lean_dec_ref_known(v___x_1130_, 2);
v___x_1133_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_a_1131_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1132_);
return v___x_1133_;
}
else
{
lean_object* v_a_1134_; lean_object* v_a_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1142_; 
lean_dec_ref_known(v_key_1093_, 2);
lean_dec_ref(v_a_1089_);
v_a_1134_ = lean_ctor_get(v___x_1130_, 0);
v_a_1135_ = lean_ctor_get(v___x_1130_, 1);
v_isSharedCheck_1142_ = !lean_is_exclusive(v___x_1130_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1137_ = v___x_1130_;
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_a_1135_);
lean_inc(v_a_1134_);
lean_dec(v___x_1130_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1140_; 
if (v_isShared_1138_ == 0)
{
v___x_1140_ = v___x_1137_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_a_1134_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v_a_1135_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
return v___x_1140_;
}
}
}
}
else
{
lean_object* v___x_1143_; 
lean_dec(v___x_1127_);
lean_dec(v_offset_1088_);
v___x_1143_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1143_;
}
}
case 9:
{
lean_object* v___x_1144_; 
lean_dec(v_offset_1088_);
v___x_1144_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1144_;
}
case 2:
{
lean_object* v___x_1145_; 
lean_dec(v_offset_1088_);
v___x_1145_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1145_;
}
case 0:
{
lean_object* v___x_1146_; 
lean_dec(v_offset_1088_);
v___x_1146_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1146_;
}
case 4:
{
lean_object* v___x_1147_; 
lean_dec(v_offset_1088_);
v___x_1147_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1147_;
}
case 3:
{
lean_object* v___x_1148_; 
lean_dec(v_offset_1088_);
v___x_1148_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1148_;
}
default: 
{
uint8_t v___x_1149_; 
v___x_1149_ = l_Lean_Expr_hasFVar(v_e_1087_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; 
lean_dec(v_offset_1088_);
v___x_1150_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1150_;
}
else
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(v___x_1086_, v_e_1087_);
if (lean_obj_tag(v___x_1151_) == 1)
{
lean_object* v_val_1152_; 
v_val_1152_ = lean_ctor_get(v___x_1151_, 0);
lean_inc(v_val_1152_);
lean_dec_ref_known(v___x_1151_, 1);
if (!lean_is_scalar(v_val_1152_))
{
lean_object* v_val_1155_; 
v_val_1155_ = lean_ctor_get(v_val_1152_, 0);
lean_inc(v_val_1155_);
lean_dec_ref_known(v_val_1152_, 1);
v___y_1114_ = v_val_1155_;
goto v___jp_1113_;
}
else
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1154_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__3(v___x_1153_);
v___y_1114_ = v___x_1154_;
goto v___jp_1113_;
}
}
else
{
lean_dec(v___x_1151_);
v_a_1095_ = v_a_1092_;
goto v___jp_1094_;
}
}
}
}
}
v___jp_1094_:
{
switch(lean_ptr_tag(v_e_1087_))
{
case 9:
{
lean_object* v___x_1096_; 
lean_dec(v_offset_1088_);
v___x_1096_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1095_);
return v___x_1096_;
}
case 2:
{
lean_object* v___x_1097_; 
lean_dec(v_offset_1088_);
v___x_1097_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1095_);
return v___x_1097_;
}
case 0:
{
lean_object* v___x_1098_; 
lean_dec(v_offset_1088_);
v___x_1098_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1095_);
return v___x_1098_;
}
case 1:
{
lean_object* v___x_1099_; 
lean_dec(v_offset_1088_);
v___x_1099_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1095_);
return v___x_1099_;
}
case 4:
{
lean_object* v___x_1100_; 
lean_dec(v_offset_1088_);
v___x_1100_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1095_);
return v___x_1100_;
}
case 3:
{
lean_object* v___x_1101_; 
lean_dec(v_offset_1088_);
v___x_1101_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1095_);
return v___x_1101_;
}
default: 
{
lean_object* v___x_1102_; 
v___x_1102_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4(v_minIndex_1081_, v___x_1082_, v___x_1083_, v_start_1084_, v_xs_1085_, v___x_1086_, v_e_1087_, v_offset_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1095_);
if (lean_ptr_tag(v___x_1102_) == 0)
{
lean_object* v_a_1103_; lean_object* v_a_1104_; lean_object* v_fst_1105_; lean_object* v_snd_1106_; lean_object* v___x_1107_; 
v_a_1103_ = lean_ctor_get(v___x_1102_, 0);
lean_inc(v_a_1103_);
v_a_1104_ = lean_ctor_get(v___x_1102_, 1);
lean_inc(v_a_1104_);
lean_dec_ref_known(v___x_1102_, 2);
v_fst_1105_ = lean_ctor_get(v_a_1103_, 0);
lean_inc(v_fst_1105_);
v_snd_1106_ = lean_ctor_get(v_a_1103_, 1);
lean_inc(v_snd_1106_);
lean_dec(v_a_1103_);
v___x_1107_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_fst_1105_, v_snd_1106_, v_a_1090_, v_a_1091_, v_a_1104_);
return v___x_1107_;
}
else
{
lean_dec_ref_known(v_key_1093_, 2);
return v___x_1102_;
}
}
}
}
v___jp_1108_:
{
lean_object* v_maxIndex_1110_; uint8_t v___x_1111_; 
v_maxIndex_1110_ = l_Lean_LocalDecl_index(v___y_1109_);
lean_dec_ref(v___y_1109_);
v___x_1111_ = lean_nat_dec_lt(v_maxIndex_1110_, v_minIndex_1081_);
lean_dec(v_maxIndex_1110_);
if (v___x_1111_ == 0)
{
v_a_1095_ = v_a_1092_;
goto v___jp_1094_;
}
else
{
lean_object* v___x_1112_; 
lean_dec(v_offset_1088_);
v___x_1112_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1093_, v_e_1087_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_);
return v___x_1112_;
}
}
v___jp_1113_:
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_local_ctx_find(v___x_1082_, v___y_1114_);
lean_dec(v___y_1114_);
if (!lean_is_scalar(v___x_1115_))
{
lean_object* v_val_1118_; 
v_val_1118_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_val_1118_);
lean_dec_ref_known(v___x_1115_, 1);
v___y_1109_ = v_val_1118_;
goto v___jp_1108_;
}
else
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1117_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(v___x_1116_);
v___y_1109_ = v___x_1117_;
goto v___jp_1108_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5___boxed(lean_object* v_minIndex_1156_, lean_object* v___x_1157_, lean_object* v___x_1158_, lean_object* v_start_1159_, lean_object* v_xs_1160_, lean_object* v___x_1161_, lean_object* v_e_1162_, lean_object* v_offset_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_){
_start:
{
uint8_t v_a_boxed_1168_; lean_object* v_res_1169_; 
v_a_boxed_1168_ = lean_unbox(v_a_1165_);
v_res_1169_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5(v_minIndex_1156_, v___x_1157_, v___x_1158_, v_start_1159_, v_xs_1160_, v___x_1161_, v_e_1162_, v_offset_1163_, v_a_1164_, v_a_boxed_1168_, v_a_1166_, v_a_1167_);
lean_dec_ref(v_a_1166_);
lean_dec_ref(v___x_1161_);
lean_dec_ref(v_xs_1160_);
lean_dec(v_start_1159_);
lean_dec(v___x_1158_);
lean_dec_ref(v___x_1157_);
lean_dec(v_minIndex_1156_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___boxed(lean_object* v_minIndex_1170_, lean_object* v___x_1171_, lean_object* v___x_1172_, lean_object* v_start_1173_, lean_object* v_xs_1174_, lean_object* v___x_1175_, lean_object* v_e_1176_, lean_object* v_offset_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_){
_start:
{
uint8_t v_a_boxed_1182_; lean_object* v_res_1183_; 
v_a_boxed_1182_ = lean_unbox(v_a_1179_);
v_res_1183_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4(v_minIndex_1170_, v___x_1171_, v___x_1172_, v_start_1173_, v_xs_1174_, v___x_1175_, v_e_1176_, v_offset_1177_, v_a_1178_, v_a_boxed_1182_, v_a_1180_, v_a_1181_);
lean_dec_ref(v_a_1180_);
lean_dec_ref(v___x_1175_);
lean_dec_ref(v_xs_1174_);
lean_dec(v_start_1173_);
lean_dec(v___x_1172_);
lean_dec_ref(v___x_1171_);
lean_dec(v_minIndex_1170_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsRange___lam__0(lean_object* v_e_1184_, lean_object* v_lctx_1185_, lean_object* v___x_1186_, lean_object* v_start_1187_, lean_object* v_xs_1188_, lean_object* v_maxFVar_1189_, uint8_t v_debug_1190_, lean_object* v___x_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1233_; lean_object* v___y_1234_; lean_object* v___y_1235_; lean_object* v___y_1241_; lean_object* v___x_1261_; 
v___x_1261_ = lean_local_ctx_find(v_lctx_1185_, v___x_1191_);
if (!lean_is_scalar(v___x_1261_))
{
lean_object* v_val_1264_; 
v_val_1264_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_val_1264_);
lean_dec_ref_known(v___x_1261_, 1);
v___y_1241_ = v_val_1264_;
goto v___jp_1240_;
}
else
{
lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1262_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1263_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(v___x_1262_);
v___y_1241_ = v___x_1263_;
goto v___jp_1240_;
}
v___jp_1194_:
{
switch(lean_ptr_tag(v_e_1184_))
{
case 9:
{
lean_object* v___x_1197_; 
lean_dec(v___y_1196_);
lean_dec(v___y_1195_);
v___x_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1197_, 0, v_e_1184_);
lean_ctor_set(v___x_1197_, 1, v___y_1193_);
return v___x_1197_;
}
case 2:
{
lean_object* v___x_1198_; 
lean_dec(v___y_1196_);
lean_dec(v___y_1195_);
v___x_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1198_, 0, v_e_1184_);
lean_ctor_set(v___x_1198_, 1, v___y_1193_);
return v___x_1198_;
}
case 0:
{
lean_object* v___x_1199_; 
lean_dec(v___y_1196_);
lean_dec(v___y_1195_);
v___x_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1199_, 0, v_e_1184_);
lean_ctor_set(v___x_1199_, 1, v___y_1193_);
return v___x_1199_;
}
case 1:
{
lean_object* v___x_1200_; 
lean_dec(v___y_1196_);
lean_dec(v___y_1195_);
v___x_1200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1200_, 0, v_e_1184_);
lean_ctor_set(v___x_1200_, 1, v___y_1193_);
return v___x_1200_;
}
case 4:
{
lean_object* v___x_1201_; 
lean_dec(v___y_1196_);
lean_dec(v___y_1195_);
v___x_1201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1201_, 0, v_e_1184_);
lean_ctor_set(v___x_1201_, 1, v___y_1193_);
return v___x_1201_;
}
case 3:
{
lean_object* v___x_1202_; 
lean_dec(v___y_1196_);
lean_dec(v___y_1195_);
v___x_1202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1202_, 0, v_e_1184_);
lean_ctor_set(v___x_1202_, 1, v___y_1193_);
return v___x_1202_;
}
default: 
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1203_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2);
lean_inc(v___y_1196_);
v___x_1204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___y_1196_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4(v___y_1195_, v_lctx_1185_, v___x_1186_, v_start_1187_, v_xs_1188_, v_maxFVar_1189_, v_e_1184_, v___y_1196_, v___x_1204_, v_debug_1190_, v___y_1192_, v___y_1193_);
lean_dec(v___y_1195_);
if (lean_ptr_tag(v___x_1205_) == 0)
{
lean_object* v_a_1206_; lean_object* v_a_1207_; lean_object* v___x_1209_; uint8_t v_isShared_1210_; uint8_t v_isSharedCheck_1215_; 
v_a_1206_ = lean_ctor_get(v___x_1205_, 0);
v_a_1207_ = lean_ctor_get(v___x_1205_, 1);
v_isSharedCheck_1215_ = !lean_is_exclusive(v___x_1205_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1209_ = v___x_1205_;
v_isShared_1210_ = v_isSharedCheck_1215_;
goto v_resetjp_1208_;
}
else
{
lean_inc(v_a_1207_);
lean_inc(v_a_1206_);
lean_dec(v___x_1205_);
v___x_1209_ = lean_box(0);
v_isShared_1210_ = v_isSharedCheck_1215_;
goto v_resetjp_1208_;
}
v_resetjp_1208_:
{
lean_object* v_fst_1211_; lean_object* v___x_1213_; 
v_fst_1211_ = lean_ctor_get(v_a_1206_, 0);
lean_inc(v_fst_1211_);
lean_dec(v_a_1206_);
if (v_isShared_1210_ == 0)
{
lean_ctor_set(v___x_1209_, 0, v_fst_1211_);
v___x_1213_ = v___x_1209_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v_fst_1211_);
lean_ctor_set(v_reuseFailAlloc_1214_, 1, v_a_1207_);
v___x_1213_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
return v___x_1213_;
}
}
}
else
{
lean_object* v_a_1216_; lean_object* v_a_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1224_; 
v_a_1216_ = lean_ctor_get(v___x_1205_, 0);
v_a_1217_ = lean_ctor_get(v___x_1205_, 1);
v_isSharedCheck_1224_ = !lean_is_exclusive(v___x_1205_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1219_ = v___x_1205_;
v_isShared_1220_ = v_isSharedCheck_1224_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_a_1217_);
lean_inc(v_a_1216_);
lean_dec(v___x_1205_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1224_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1222_; 
if (v_isShared_1220_ == 0)
{
v___x_1222_ = v___x_1219_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_a_1216_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_a_1217_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
return v___x_1222_;
}
}
}
}
}
}
v___jp_1225_:
{
lean_object* v_maxIndex_1229_; uint8_t v___x_1230_; 
v_maxIndex_1229_ = l_Lean_LocalDecl_index(v___y_1228_);
lean_dec_ref(v___y_1228_);
v___x_1230_ = lean_nat_dec_lt(v_maxIndex_1229_, v___y_1226_);
lean_dec(v_maxIndex_1229_);
if (v___x_1230_ == 0)
{
v___y_1195_ = v___y_1226_;
v___y_1196_ = v___y_1227_;
goto v___jp_1194_;
}
else
{
lean_object* v___x_1231_; 
lean_dec(v___y_1227_);
lean_dec(v___y_1226_);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v_e_1184_);
lean_ctor_set(v___x_1231_, 1, v___y_1193_);
return v___x_1231_;
}
}
v___jp_1232_:
{
lean_object* v___x_1236_; 
v___x_1236_ = lean_local_ctx_find(v_lctx_1185_, v___y_1235_);
lean_dec(v___y_1235_);
if (!lean_is_scalar(v___x_1236_))
{
lean_object* v_val_1239_; 
v_val_1239_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_val_1239_);
lean_dec_ref_known(v___x_1236_, 1);
v___y_1226_ = v___y_1233_;
v___y_1227_ = v___y_1234_;
v___y_1228_ = v_val_1239_;
goto v___jp_1225_;
}
else
{
lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1237_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1238_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(v___x_1237_);
v___y_1226_ = v___y_1233_;
v___y_1227_ = v___y_1234_;
v___y_1228_ = v___x_1238_;
goto v___jp_1225_;
}
}
v___jp_1240_:
{
lean_object* v___x_1242_; 
v___x_1242_ = lean_unsigned_to_nat(0u);
switch(lean_ptr_tag(v_e_1184_))
{
case 1:
{
lean_object* v_fvarId_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
lean_dec_ref(v___y_1241_);
v_fvarId_1243_ = lean_ctor_get(v_e_1184_, 0);
v___x_1244_ = lean_unsigned_to_nat(1u);
v___x_1245_ = lean_nat_sub(v___x_1186_, v___x_1244_);
v___x_1246_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsRange_go___redArg(v_start_1187_, v_xs_1188_, v_fvarId_1243_, v___x_1242_, v___x_1245_);
if (lean_obj_tag(v___x_1246_) == 1)
{
lean_object* v_val_1247_; lean_object* v___x_1248_; 
lean_dec_ref_known(v_e_1184_, 1);
v_val_1247_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_val_1247_);
lean_dec_ref_known(v___x_1246_, 1);
v___x_1248_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___redArg(v_val_1247_, v___y_1193_);
return v___x_1248_;
}
else
{
lean_object* v___x_1249_; 
lean_dec(v___x_1246_);
v___x_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1249_, 0, v_e_1184_);
lean_ctor_set(v___x_1249_, 1, v___y_1193_);
return v___x_1249_;
}
}
case 9:
{
lean_object* v___x_1250_; 
lean_dec_ref(v___y_1241_);
v___x_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1250_, 0, v_e_1184_);
lean_ctor_set(v___x_1250_, 1, v___y_1193_);
return v___x_1250_;
}
case 2:
{
lean_object* v___x_1251_; 
lean_dec_ref(v___y_1241_);
v___x_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1251_, 0, v_e_1184_);
lean_ctor_set(v___x_1251_, 1, v___y_1193_);
return v___x_1251_;
}
case 0:
{
lean_object* v___x_1252_; 
lean_dec_ref(v___y_1241_);
v___x_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1252_, 0, v_e_1184_);
lean_ctor_set(v___x_1252_, 1, v___y_1193_);
return v___x_1252_;
}
case 4:
{
lean_object* v___x_1253_; 
lean_dec_ref(v___y_1241_);
v___x_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1253_, 0, v_e_1184_);
lean_ctor_set(v___x_1253_, 1, v___y_1193_);
return v___x_1253_;
}
case 3:
{
lean_object* v___x_1254_; 
lean_dec_ref(v___y_1241_);
v___x_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1254_, 0, v_e_1184_);
lean_ctor_set(v___x_1254_, 1, v___y_1193_);
return v___x_1254_;
}
default: 
{
lean_object* v_minIndex_1255_; lean_object* v___x_1256_; 
v_minIndex_1255_ = l_Lean_LocalDecl_index(v___y_1241_);
lean_dec_ref(v___y_1241_);
v___x_1256_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(v_maxFVar_1189_, v_e_1184_);
if (lean_obj_tag(v___x_1256_) == 1)
{
lean_object* v_val_1257_; 
v_val_1257_ = lean_ctor_get(v___x_1256_, 0);
lean_inc(v_val_1257_);
lean_dec_ref_known(v___x_1256_, 1);
if (!lean_is_scalar(v_val_1257_))
{
lean_object* v_val_1260_; 
v_val_1260_ = lean_ctor_get(v_val_1257_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v_val_1257_, 1);
v___y_1233_ = v_minIndex_1255_;
v___y_1234_ = v___x_1242_;
v___y_1235_ = v_val_1260_;
goto v___jp_1232_;
}
else
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1259_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__3(v___x_1258_);
v___y_1233_ = v_minIndex_1255_;
v___y_1234_ = v___x_1242_;
v___y_1235_ = v___x_1259_;
goto v___jp_1232_;
}
}
else
{
lean_dec(v___x_1256_);
v___y_1195_ = v_minIndex_1255_;
v___y_1196_ = v___x_1242_;
goto v___jp_1194_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsRange___lam__0___boxed(lean_object* v_e_1265_, lean_object* v_lctx_1266_, lean_object* v___x_1267_, lean_object* v_start_1268_, lean_object* v_xs_1269_, lean_object* v_maxFVar_1270_, lean_object* v_debug_1271_, lean_object* v___x_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
uint8_t v_debug_boxed_1275_; lean_object* v_res_1276_; 
v_debug_boxed_1275_ = lean_unbox(v_debug_1271_);
v_res_1276_ = l_Lean_Meta_Sym_abstractFVarsRange___lam__0(v_e_1265_, v_lctx_1266_, v___x_1267_, v_start_1268_, v_xs_1269_, v_maxFVar_1270_, v_debug_boxed_1275_, v___x_1272_, v___y_1273_, v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v___x_1272_);
lean_dec_ref(v_maxFVar_1270_);
lean_dec_ref(v_xs_1269_);
lean_dec(v_start_1268_);
lean_dec(v___x_1267_);
lean_dec_ref(v_lctx_1266_);
return v_res_1276_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_abstractFVarsRange___closed__2(void){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1279_ = ((lean_object*)(l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__2));
v___x_1280_ = lean_unsigned_to_nat(16u);
v___x_1281_ = lean_unsigned_to_nat(62u);
v___x_1282_ = ((lean_object*)(l_Lean_Meta_Sym_abstractFVarsRange___closed__1));
v___x_1283_ = ((lean_object*)(l_Lean_Meta_Sym_abstractFVarsRange___closed__0));
v___x_1284_ = l_mkPanicMessageWithDecl(v___x_1283_, v___x_1282_, v___x_1281_, v___x_1280_, v___x_1279_);
return v___x_1284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_abstractFVarsRange(lean_object* v_e_1285_, lean_object* v_start_1286_, lean_object* v_xs_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_){
_start:
{
uint8_t v___x_1295_; 
v___x_1295_ = l_Lean_Expr_hasFVar(v_e_1285_);
if (v___x_1295_ == 0)
{
uint8_t v_tag_1296_; 
lean_dec_ref(v_xs_1287_);
lean_dec(v_start_1286_);
v_tag_1296_ = 0;
struct lean_results_1 _res = {v_e_1285_, v_tag_1296_};
return _res;
}
else
{
lean_object* v___x_1297_; uint8_t v___x_1298_; 
v___x_1297_ = lean_array_get_size(v_xs_1287_);
v___x_1298_ = lean_nat_dec_lt(v_start_1286_, v___x_1297_);
if (v___x_1298_ == 0)
{
uint8_t v_tag_1299_; 
lean_dec_ref(v_xs_1287_);
lean_dec(v_start_1286_);
v_tag_1299_ = 0;
struct lean_results_1 _res = {v_e_1285_, v_tag_1299_};
return _res;
}
else
{
lean_object* v_lctx_1300_; uint8_t v___x_1301_; lean_object* v___x_1302_; lean_object* v_maxFVar_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v_debug_1307_; lean_object* v___x_1308_; lean_object* v___f_1309_; lean_object* v___x_1310_; lean_object* v_env_1311_; lean_object* v___x_1312_; lean_object* v___y_1313_; uint8_t v___y_1314_; 
v_lctx_1300_ = lean_ctor_get(v_a_1290_, 2);
v___x_1301_ = 0;
v___x_1302_ = lean_st_ref_get(v_a_1289_);
v_maxFVar_1303_ = lean_ctor_get(v___x_1302_, 1);
lean_inc_ref(v_maxFVar_1303_);
lean_dec(v___x_1302_);
v___x_1304_ = lean_array_fget_borrowed(v_xs_1287_, v_start_1286_);
v___x_1305_ = l_Lean_Expr_fvarId_x21(v___x_1304_);
v___x_1306_ = lean_st_ref_get(v_a_1289_);
v_debug_1307_ = lean_ctor_get_uint8(v___x_1306_, sizeof(void*)*13);
lean_dec(v___x_1306_);
v___x_1308_ = lean_box(v_debug_1307_);
lean_inc_ref(v_lctx_1300_);
v___f_1309_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_abstractFVarsRange___lam__0___boxed), 10, 8);
lean_closure_set(v___f_1309_, 0, v_e_1285_);
lean_closure_set(v___f_1309_, 1, v_lctx_1300_);
lean_closure_set(v___f_1309_, 2, v___x_1297_);
lean_closure_set(v___f_1309_, 3, v_start_1286_);
lean_closure_set(v___f_1309_, 4, v_xs_1287_);
lean_closure_set(v___f_1309_, 5, v_maxFVar_1303_);
lean_closure_set(v___f_1309_, 6, v___x_1308_);
lean_closure_set(v___f_1309_, 7, v___x_1305_);
v___x_1310_ = lean_st_ref_get(v_a_1293_);
v_env_1311_ = lean_ctor_get(v___x_1310_, 0);
lean_inc_ref(v_env_1311_);
lean_dec(v___x_1310_);
v___x_1312_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1312_, 0, v_env_1311_);
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*1, v___x_1301_);
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*1 + 1, v___x_1301_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_1309_, v___x_1312_, v_a_1289_);
v___y_1313_ = _res.v0;
v___y_1314_ = _res.v1;
}
if (v___y_1314_ == 0)
{
if (lean_obj_tag(v___y_1313_) == 0)
{
lean_object* v___x_1315_; 
lean_dec_ref_known(v___y_1313_, 1);
v___x_1315_ = lean_obj_once(&l_Lean_Meta_Sym_abstractFVarsRange___closed__2, &l_Lean_Meta_Sym_abstractFVarsRange___closed__2_once, _init_l_Lean_Meta_Sym_abstractFVarsRange___closed__2);
return l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5(v___x_1315_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_);
}
else
{
lean_object* v_a_1318_; uint8_t v_tag_1319_; 
v_a_1318_ = lean_ctor_get(v___y_1313_, 0);
lean_inc(v_a_1318_);
lean_dec_ref_known(v___y_1313_, 1);
v_tag_1319_ = 0;
struct lean_results_1 _res = {v_a_1318_, v_tag_1319_};
return _res;
}
}
else
{
uint8_t v_tag_1320_; 
v_tag_1320_ = 1;
struct lean_results_1 _res = {v___y_1313_, v_tag_1320_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsRange___boxed(lean_object* v_e_1321_, lean_object* v_start_1322_, lean_object* v_xs_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_abstractFVarsRange(v_e_1321_, v_start_1322_, v_xs_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v_a_1329_);
lean_dec_ref(v_a_1328_);
lean_dec(v_a_1327_);
lean_dec_ref(v_a_1326_);
lean_dec(v_a_1325_);
lean_dec_ref(v_a_1324_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2(lean_object* v_00_u03b2_1332_, lean_object* v_x_1333_, lean_object* v_x_1334_){
_start:
{
lean_object* v___x_1335_; 
v___x_1335_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(v_x_1333_, v_x_1334_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___boxed(lean_object* v_00_u03b2_1336_, lean_object* v_x_1337_, lean_object* v_x_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2(v_00_u03b2_1336_, v_x_1337_, v_x_1338_);
lean_dec_ref(v_x_1338_);
lean_dec_ref(v_x_1337_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2(lean_object* v_00_u03b2_1340_, lean_object* v_x_1341_, size_t v_x_1342_, lean_object* v_x_1343_){
_start:
{
lean_object* v___x_1344_; 
v___x_1344_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___redArg(v_x_1341_, v_x_1342_, v_x_1343_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2___boxed(lean_object* v_00_u03b2_1345_, lean_object* v_x_1346_, lean_object* v_x_1347_, lean_object* v_x_1348_){
_start:
{
size_t v_x_16662__boxed_1349_; lean_object* v_res_1350_; 
v_x_16662__boxed_1349_ = lean_unbox_usize(v_x_1347_);
lean_dec(v_x_1347_);
v_res_1350_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2(v_00_u03b2_1345_, v_x_1346_, v_x_16662__boxed_1349_, v_x_1348_);
lean_dec_ref(v_x_1348_);
lean_dec_ref(v_x_1346_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5(lean_object* v_00_u03b2_1351_, lean_object* v_keys_1352_, lean_object* v_vals_1353_, lean_object* v_heq_1354_, lean_object* v_k_1355_, lean_object* v_miss_1356_, size_t v_i_1357_){
_start:
{
lean_object* v___x_1358_; 
v___x_1358_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___redArg(v_keys_1352_, v_vals_1353_, v_k_1355_, v_miss_1356_, v_i_1357_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1359_, lean_object* v_keys_1360_, lean_object* v_vals_1361_, lean_object* v_heq_1362_, lean_object* v_k_1363_, lean_object* v_miss_1364_, lean_object* v_i_1365_){
_start:
{
size_t v_i_boxed_1366_; lean_object* v_res_1367_; 
v_i_boxed_1366_ = lean_unbox_usize(v_i_1365_);
lean_dec(v_i_1365_);
v_res_1367_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2_spec__2_spec__5(v_00_u03b2_1359_, v_keys_1360_, v_vals_1361_, v_heq_1362_, v_k_1363_, v_miss_1364_, v_i_boxed_1366_);
lean_dec(v_miss_1364_);
lean_dec_ref(v_k_1363_);
lean_dec_ref(v_vals_1361_);
lean_dec_ref(v_keys_1360_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8(lean_object* v_00_u03b2_1368_, lean_object* v_m_1369_, lean_object* v_a_1370_){
_start:
{
lean_object* v___x_1371_; 
v___x_1371_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg(v_m_1369_, v_a_1370_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___boxed(lean_object* v_00_u03b2_1372_, lean_object* v_m_1373_, lean_object* v_a_1374_){
_start:
{
lean_object* v_res_1375_; 
v_res_1375_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8(v_00_u03b2_1372_, v_m_1373_, v_a_1374_);
lean_dec_ref(v_a_1374_);
lean_dec_ref(v_m_1373_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16(lean_object* v_00_u03b2_1376_, lean_object* v_a_1377_, lean_object* v_x_1378_){
_start:
{
lean_object* v___x_1379_; 
v___x_1379_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___redArg(v_a_1377_, v_x_1378_);
return v___x_1379_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16___boxed(lean_object* v_00_u03b2_1380_, lean_object* v_a_1381_, lean_object* v_x_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8_spec__16(v_00_u03b2_1380_, v_a_1381_, v_x_1382_);
lean_dec(v_x_1382_);
lean_dec_ref(v_a_1381_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg(lean_object* v_xs_1384_, lean_object* v_fvarId_1385_, lean_object* v_bidx_1386_, lean_object* v_i_1387_){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v___x_1390_; 
v___x_1388_ = lean_array_fget_borrowed(v_xs_1384_, v_i_1387_);
v___x_1389_ = l_Lean_Expr_fvarId_x21(v___x_1388_);
v___x_1390_ = l_Lean_instBEqFVarId_beq(v___x_1389_, v_fvarId_1385_);
lean_dec(v___x_1389_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; uint8_t v___x_1392_; 
v___x_1391_ = lean_unsigned_to_nat(0u);
v___x_1392_ = lean_nat_dec_lt(v___x_1391_, v_i_1387_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; 
lean_dec(v_i_1387_);
lean_dec(v_bidx_1386_);
v___x_1393_ = lean_box(0);
return v___x_1393_;
}
else
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; 
v___x_1394_ = lean_unsigned_to_nat(1u);
v___x_1395_ = lean_nat_add(v_bidx_1386_, v___x_1394_);
lean_dec(v_bidx_1386_);
v___x_1396_ = lean_nat_sub(v_i_1387_, v___x_1394_);
lean_dec(v_i_1387_);
v_bidx_1386_ = v___x_1395_;
v_i_1387_ = v___x_1396_;
goto _start;
}
}
else
{
lean_object* v___x_1398_; 
lean_dec(v_i_1387_);
v___x_1398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1398_, 0, v_bidx_1386_);
return v___x_1398_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg___boxed(lean_object* v_xs_1399_, lean_object* v_fvarId_1400_, lean_object* v_bidx_1401_, lean_object* v_i_1402_){
_start:
{
lean_object* v_res_1403_; 
v_res_1403_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg(v_xs_1399_, v_fvarId_1400_, v_bidx_1401_, v_i_1402_);
lean_dec(v_fvarId_1400_);
lean_dec_ref(v_xs_1399_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go(lean_object* v_n_1404_, lean_object* v_xs_1405_, lean_object* v_this_1406_, lean_object* v_fvarId_1407_, lean_object* v_bidx_1408_, lean_object* v_i_1409_, lean_object* v_h_1410_){
_start:
{
lean_object* v___x_1411_; 
v___x_1411_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg(v_xs_1405_, v_fvarId_1407_, v_bidx_1408_, v_i_1409_);
return v___x_1411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___boxed(lean_object* v_n_1412_, lean_object* v_xs_1413_, lean_object* v_this_1414_, lean_object* v_fvarId_1415_, lean_object* v_bidx_1416_, lean_object* v_i_1417_, lean_object* v_h_1418_){
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go(v_n_1412_, v_xs_1413_, v_this_1414_, v_fvarId_1415_, v_bidx_1416_, v_i_1417_, v_h_1418_);
lean_dec(v_fvarId_1415_);
lean_dec_ref(v_xs_1413_);
lean_dec(v_n_1412_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0(lean_object* v_minIndex_1420_, lean_object* v___x_1421_, lean_object* v___y_1422_, lean_object* v_n_1423_, lean_object* v_xs_1424_, lean_object* v___x_1425_, lean_object* v_e_1426_, lean_object* v_offset_1427_, lean_object* v_a_1428_, uint8_t v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_){
_start:
{
switch(lean_ptr_tag(v_e_1426_))
{
case 5:
{
lean_object* v_fn_1432_; lean_object* v_arg_1433_; lean_object* v___x_1434_; 
v_fn_1432_ = lean_ctor_get(v_e_1426_, 0);
v_arg_1433_ = lean_ctor_get(v_e_1426_, 1);
lean_inc(v_offset_1427_);
lean_inc_ref(v_fn_1432_);
v___x_1434_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_fn_1432_, v_offset_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
if (lean_ptr_tag(v___x_1434_) == 0)
{
lean_object* v_a_1435_; lean_object* v_a_1436_; lean_object* v_fst_1437_; lean_object* v_snd_1438_; lean_object* v___x_1439_; 
v_a_1435_ = lean_ctor_get(v___x_1434_, 0);
lean_inc(v_a_1435_);
v_a_1436_ = lean_ctor_get(v___x_1434_, 1);
lean_inc(v_a_1436_);
lean_dec_ref_known(v___x_1434_, 2);
v_fst_1437_ = lean_ctor_get(v_a_1435_, 0);
lean_inc(v_fst_1437_);
v_snd_1438_ = lean_ctor_get(v_a_1435_, 1);
lean_inc(v_snd_1438_);
lean_dec(v_a_1435_);
lean_inc_ref(v_arg_1433_);
v___x_1439_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_arg_1433_, v_offset_1427_, v_snd_1438_, v_a_1429_, v_a_1430_, v_a_1436_);
if (lean_ptr_tag(v___x_1439_) == 0)
{
lean_object* v_a_1440_; lean_object* v_a_1441_; lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1465_; 
v_a_1440_ = lean_ctor_get(v___x_1439_, 0);
v_a_1441_ = lean_ctor_get(v___x_1439_, 1);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1439_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1443_ = v___x_1439_;
v_isShared_1444_ = v_isSharedCheck_1465_;
goto v_resetjp_1442_;
}
else
{
lean_inc(v_a_1441_);
lean_inc(v_a_1440_);
lean_dec(v___x_1439_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1465_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v_fst_1445_; lean_object* v_snd_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1464_; 
v_fst_1445_ = lean_ctor_get(v_a_1440_, 0);
v_snd_1446_ = lean_ctor_get(v_a_1440_, 1);
v_isSharedCheck_1464_ = !lean_is_exclusive(v_a_1440_);
if (v_isSharedCheck_1464_ == 0)
{
v___x_1448_ = v_a_1440_;
v_isShared_1449_ = v_isSharedCheck_1464_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_snd_1446_);
lean_inc(v_fst_1445_);
lean_dec(v_a_1440_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1464_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
size_t v___x_1450_; size_t v___x_1451_; uint8_t v___x_1452_; 
v___x_1450_ = lean_ptr_addr(v_fn_1432_);
v___x_1451_ = lean_ptr_addr(v_fst_1437_);
v___x_1452_ = lean_usize_dec_eq(v___x_1450_, v___x_1451_);
if (v___x_1452_ == 0)
{
lean_object* v___x_1453_; 
lean_del_object(v___x_1448_);
lean_del_object(v___x_1443_);
lean_dec_ref_known(v_e_1426_, 2);
v___x_1453_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6(v_fst_1437_, v_fst_1445_, v_snd_1446_, v_a_1429_, v_a_1430_, v_a_1441_);
return v___x_1453_;
}
else
{
size_t v___x_1454_; size_t v___x_1455_; uint8_t v___x_1456_; 
v___x_1454_ = lean_ptr_addr(v_arg_1433_);
v___x_1455_ = lean_ptr_addr(v_fst_1445_);
v___x_1456_ = lean_usize_dec_eq(v___x_1454_, v___x_1455_);
if (v___x_1456_ == 0)
{
lean_object* v___x_1457_; 
lean_del_object(v___x_1448_);
lean_del_object(v___x_1443_);
lean_dec_ref_known(v_e_1426_, 2);
v___x_1457_ = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__6(v_fst_1437_, v_fst_1445_, v_snd_1446_, v_a_1429_, v_a_1430_, v_a_1441_);
return v___x_1457_;
}
else
{
lean_object* v___x_1459_; 
lean_dec(v_fst_1445_);
lean_dec(v_fst_1437_);
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 0, v_e_1426_);
v___x_1459_ = v___x_1448_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v_e_1426_);
lean_ctor_set(v_reuseFailAlloc_1463_, 1, v_snd_1446_);
v___x_1459_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
lean_object* v___x_1461_; 
if (v_isShared_1444_ == 0)
{
lean_ctor_set(v___x_1443_, 0, v___x_1459_);
v___x_1461_ = v___x_1443_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_a_1441_);
v___x_1461_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
return v___x_1461_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1437_);
lean_dec_ref_known(v_e_1426_, 2);
return v___x_1439_;
}
}
else
{
lean_dec_ref_known(v_e_1426_, 2);
lean_dec(v_offset_1427_);
return v___x_1434_;
}
}
case 6:
{
lean_object* v_binderName_1466_; lean_object* v_binderType_1467_; lean_object* v_body_1468_; uint8_t v_binderInfo_1469_; lean_object* v___x_1470_; 
v_binderName_1466_ = lean_ctor_get(v_e_1426_, 0);
v_binderType_1467_ = lean_ctor_get(v_e_1426_, 1);
v_body_1468_ = lean_ctor_get(v_e_1426_, 2);
v_binderInfo_1469_ = lean_ctor_get_uint8(v_e_1426_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1427_);
lean_inc_ref(v_binderType_1467_);
v___x_1470_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_binderType_1467_, v_offset_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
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
v___x_1476_ = lean_nat_add(v_offset_1427_, v___x_1475_);
lean_dec(v_offset_1427_);
lean_inc_ref(v_body_1468_);
v___x_1477_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_body_1468_, v___x_1476_, v_snd_1474_, v_a_1429_, v_a_1430_, v_a_1472_);
if (lean_ptr_tag(v___x_1477_) == 0)
{
lean_object* v_a_1478_; lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1503_; 
v_a_1478_ = lean_ctor_get(v___x_1477_, 0);
v_a_1479_ = lean_ctor_get(v___x_1477_, 1);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1477_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1481_ = v___x_1477_;
v_isShared_1482_ = v_isSharedCheck_1503_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_inc(v_a_1478_);
lean_dec(v___x_1477_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1503_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v_fst_1483_; lean_object* v_snd_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1502_; 
v_fst_1483_ = lean_ctor_get(v_a_1478_, 0);
v_snd_1484_ = lean_ctor_get(v_a_1478_, 1);
v_isSharedCheck_1502_ = !lean_is_exclusive(v_a_1478_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1486_ = v_a_1478_;
v_isShared_1487_ = v_isSharedCheck_1502_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_snd_1484_);
lean_inc(v_fst_1483_);
lean_dec(v_a_1478_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1502_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
size_t v___x_1488_; size_t v___x_1489_; uint8_t v___x_1490_; 
v___x_1488_ = lean_ptr_addr(v_binderType_1467_);
v___x_1489_ = lean_ptr_addr(v_fst_1473_);
v___x_1490_ = lean_usize_dec_eq(v___x_1488_, v___x_1489_);
if (v___x_1490_ == 0)
{
lean_object* v___x_1491_; 
lean_inc(v_binderName_1466_);
lean_del_object(v___x_1486_);
lean_del_object(v___x_1481_);
lean_dec_ref_known(v_e_1426_, 3);
v___x_1491_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7(v_binderName_1466_, v_binderInfo_1469_, v_fst_1473_, v_fst_1483_, v_snd_1484_, v_a_1429_, v_a_1430_, v_a_1479_);
return v___x_1491_;
}
else
{
size_t v___x_1492_; size_t v___x_1493_; uint8_t v___x_1494_; 
v___x_1492_ = lean_ptr_addr(v_body_1468_);
v___x_1493_ = lean_ptr_addr(v_fst_1483_);
v___x_1494_ = lean_usize_dec_eq(v___x_1492_, v___x_1493_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; 
lean_inc(v_binderName_1466_);
lean_del_object(v___x_1486_);
lean_del_object(v___x_1481_);
lean_dec_ref_known(v_e_1426_, 3);
v___x_1495_ = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__7(v_binderName_1466_, v_binderInfo_1469_, v_fst_1473_, v_fst_1483_, v_snd_1484_, v_a_1429_, v_a_1430_, v_a_1479_);
return v___x_1495_;
}
else
{
lean_object* v___x_1497_; 
lean_dec(v_fst_1483_);
lean_dec(v_fst_1473_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v_e_1426_);
v___x_1497_ = v___x_1486_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v_e_1426_);
lean_ctor_set(v_reuseFailAlloc_1501_, 1, v_snd_1484_);
v___x_1497_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
lean_object* v___x_1499_; 
if (v_isShared_1482_ == 0)
{
lean_ctor_set(v___x_1481_, 0, v___x_1497_);
v___x_1499_ = v___x_1481_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v___x_1497_);
lean_ctor_set(v_reuseFailAlloc_1500_, 1, v_a_1479_);
v___x_1499_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
return v___x_1499_;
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
lean_dec_ref_known(v_e_1426_, 3);
return v___x_1477_;
}
}
else
{
lean_dec_ref_known(v_e_1426_, 3);
lean_dec(v_offset_1427_);
return v___x_1470_;
}
}
case 7:
{
lean_object* v_binderName_1504_; lean_object* v_binderType_1505_; lean_object* v_body_1506_; uint8_t v_binderInfo_1507_; lean_object* v___x_1508_; 
v_binderName_1504_ = lean_ctor_get(v_e_1426_, 0);
v_binderType_1505_ = lean_ctor_get(v_e_1426_, 1);
v_body_1506_ = lean_ctor_get(v_e_1426_, 2);
v_binderInfo_1507_ = lean_ctor_get_uint8(v_e_1426_, sizeof(void*)*3 + 8);
lean_inc(v_offset_1427_);
lean_inc_ref(v_binderType_1505_);
v___x_1508_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_binderType_1505_, v_offset_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
if (lean_ptr_tag(v___x_1508_) == 0)
{
lean_object* v_a_1509_; lean_object* v_a_1510_; lean_object* v_fst_1511_; lean_object* v_snd_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v_a_1509_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_a_1509_);
v_a_1510_ = lean_ctor_get(v___x_1508_, 1);
lean_inc(v_a_1510_);
lean_dec_ref_known(v___x_1508_, 2);
v_fst_1511_ = lean_ctor_get(v_a_1509_, 0);
lean_inc(v_fst_1511_);
v_snd_1512_ = lean_ctor_get(v_a_1509_, 1);
lean_inc(v_snd_1512_);
lean_dec(v_a_1509_);
v___x_1513_ = lean_unsigned_to_nat(1u);
v___x_1514_ = lean_nat_add(v_offset_1427_, v___x_1513_);
lean_dec(v_offset_1427_);
lean_inc_ref(v_body_1506_);
v___x_1515_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_body_1506_, v___x_1514_, v_snd_1512_, v_a_1429_, v_a_1430_, v_a_1510_);
if (lean_ptr_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v_a_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1541_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
v_a_1517_ = lean_ctor_get(v___x_1515_, 1);
v_isSharedCheck_1541_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1541_ == 0)
{
v___x_1519_ = v___x_1515_;
v_isShared_1520_ = v_isSharedCheck_1541_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_a_1517_);
lean_inc(v_a_1516_);
lean_dec(v___x_1515_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1541_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
lean_object* v_fst_1521_; lean_object* v_snd_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1540_; 
v_fst_1521_ = lean_ctor_get(v_a_1516_, 0);
v_snd_1522_ = lean_ctor_get(v_a_1516_, 1);
v_isSharedCheck_1540_ = !lean_is_exclusive(v_a_1516_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1524_ = v_a_1516_;
v_isShared_1525_ = v_isSharedCheck_1540_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_snd_1522_);
lean_inc(v_fst_1521_);
lean_dec(v_a_1516_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1540_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
size_t v___x_1526_; size_t v___x_1527_; uint8_t v___x_1528_; 
v___x_1526_ = lean_ptr_addr(v_binderType_1505_);
v___x_1527_ = lean_ptr_addr(v_fst_1511_);
v___x_1528_ = lean_usize_dec_eq(v___x_1526_, v___x_1527_);
if (v___x_1528_ == 0)
{
lean_object* v___x_1529_; 
lean_inc(v_binderName_1504_);
lean_del_object(v___x_1524_);
lean_del_object(v___x_1519_);
lean_dec_ref_known(v_e_1426_, 3);
v___x_1529_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8(v_binderName_1504_, v_binderInfo_1507_, v_fst_1511_, v_fst_1521_, v_snd_1522_, v_a_1429_, v_a_1430_, v_a_1517_);
return v___x_1529_;
}
else
{
size_t v___x_1530_; size_t v___x_1531_; uint8_t v___x_1532_; 
v___x_1530_ = lean_ptr_addr(v_body_1506_);
v___x_1531_ = lean_ptr_addr(v_fst_1521_);
v___x_1532_ = lean_usize_dec_eq(v___x_1530_, v___x_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
lean_inc(v_binderName_1504_);
lean_del_object(v___x_1524_);
lean_del_object(v___x_1519_);
lean_dec_ref_known(v_e_1426_, 3);
v___x_1533_ = l_Lean_Meta_Sym_Internal_mkForallS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__8(v_binderName_1504_, v_binderInfo_1507_, v_fst_1511_, v_fst_1521_, v_snd_1522_, v_a_1429_, v_a_1430_, v_a_1517_);
return v___x_1533_;
}
else
{
lean_object* v___x_1535_; 
lean_dec(v_fst_1521_);
lean_dec(v_fst_1511_);
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 0, v_e_1426_);
v___x_1535_ = v___x_1524_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v_e_1426_);
lean_ctor_set(v_reuseFailAlloc_1539_, 1, v_snd_1522_);
v___x_1535_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
lean_object* v___x_1537_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 0, v___x_1535_);
v___x_1537_ = v___x_1519_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v___x_1535_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v_a_1517_);
v___x_1537_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
return v___x_1537_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fst_1511_);
lean_dec_ref_known(v_e_1426_, 3);
return v___x_1515_;
}
}
else
{
lean_dec_ref_known(v_e_1426_, 3);
lean_dec(v_offset_1427_);
return v___x_1508_;
}
}
case 8:
{
lean_object* v_declName_1542_; lean_object* v_type_1543_; lean_object* v_value_1544_; lean_object* v_body_1545_; uint8_t v_nondep_1546_; lean_object* v___x_1547_; 
v_declName_1542_ = lean_ctor_get(v_e_1426_, 0);
v_type_1543_ = lean_ctor_get(v_e_1426_, 1);
v_value_1544_ = lean_ctor_get(v_e_1426_, 2);
v_body_1545_ = lean_ctor_get(v_e_1426_, 3);
v_nondep_1546_ = lean_ctor_get_uint8(v_e_1426_, sizeof(void*)*4 + 8);
lean_inc(v_offset_1427_);
lean_inc_ref(v_type_1543_);
v___x_1547_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_type_1543_, v_offset_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
if (lean_ptr_tag(v___x_1547_) == 0)
{
lean_object* v_a_1548_; lean_object* v_a_1549_; lean_object* v_fst_1550_; lean_object* v_snd_1551_; lean_object* v___x_1552_; 
v_a_1548_ = lean_ctor_get(v___x_1547_, 0);
lean_inc(v_a_1548_);
v_a_1549_ = lean_ctor_get(v___x_1547_, 1);
lean_inc(v_a_1549_);
lean_dec_ref_known(v___x_1547_, 2);
v_fst_1550_ = lean_ctor_get(v_a_1548_, 0);
lean_inc(v_fst_1550_);
v_snd_1551_ = lean_ctor_get(v_a_1548_, 1);
lean_inc(v_snd_1551_);
lean_dec(v_a_1548_);
lean_inc(v_offset_1427_);
lean_inc_ref(v_value_1544_);
v___x_1552_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_value_1544_, v_offset_1427_, v_snd_1551_, v_a_1429_, v_a_1430_, v_a_1549_);
if (lean_ptr_tag(v___x_1552_) == 0)
{
lean_object* v_a_1553_; lean_object* v_a_1554_; lean_object* v_fst_1555_; lean_object* v_snd_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v_a_1553_ = lean_ctor_get(v___x_1552_, 0);
lean_inc(v_a_1553_);
v_a_1554_ = lean_ctor_get(v___x_1552_, 1);
lean_inc(v_a_1554_);
lean_dec_ref_known(v___x_1552_, 2);
v_fst_1555_ = lean_ctor_get(v_a_1553_, 0);
lean_inc(v_fst_1555_);
v_snd_1556_ = lean_ctor_get(v_a_1553_, 1);
lean_inc(v_snd_1556_);
lean_dec(v_a_1553_);
v___x_1557_ = lean_unsigned_to_nat(1u);
v___x_1558_ = lean_nat_add(v_offset_1427_, v___x_1557_);
lean_dec(v_offset_1427_);
lean_inc_ref(v_body_1545_);
v___x_1559_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_body_1545_, v___x_1558_, v_snd_1556_, v_a_1429_, v_a_1430_, v_a_1554_);
if (lean_ptr_tag(v___x_1559_) == 0)
{
lean_object* v_a_1560_; lean_object* v_a_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1589_; 
v_a_1560_ = lean_ctor_get(v___x_1559_, 0);
v_a_1561_ = lean_ctor_get(v___x_1559_, 1);
v_isSharedCheck_1589_ = !lean_is_exclusive(v___x_1559_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1563_ = v___x_1559_;
v_isShared_1564_ = v_isSharedCheck_1589_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_a_1561_);
lean_inc(v_a_1560_);
lean_dec(v___x_1559_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1589_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v_fst_1565_; lean_object* v_snd_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1588_; 
v_fst_1565_ = lean_ctor_get(v_a_1560_, 0);
v_snd_1566_ = lean_ctor_get(v_a_1560_, 1);
v_isSharedCheck_1588_ = !lean_is_exclusive(v_a_1560_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1568_ = v_a_1560_;
v_isShared_1569_ = v_isSharedCheck_1588_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_snd_1566_);
lean_inc(v_fst_1565_);
lean_dec(v_a_1560_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1588_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
size_t v___x_1570_; size_t v___x_1571_; uint8_t v___x_1572_; 
v___x_1570_ = lean_ptr_addr(v_type_1543_);
v___x_1571_ = lean_ptr_addr(v_fst_1550_);
v___x_1572_ = lean_usize_dec_eq(v___x_1570_, v___x_1571_);
if (v___x_1572_ == 0)
{
lean_object* v___x_1573_; 
lean_inc(v_declName_1542_);
lean_del_object(v___x_1568_);
lean_del_object(v___x_1563_);
lean_dec_ref_known(v_e_1426_, 4);
v___x_1573_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(v_declName_1542_, v_fst_1550_, v_fst_1555_, v_fst_1565_, v_nondep_1546_, v_snd_1566_, v_a_1429_, v_a_1430_, v_a_1561_);
return v___x_1573_;
}
else
{
size_t v___x_1574_; size_t v___x_1575_; uint8_t v___x_1576_; 
v___x_1574_ = lean_ptr_addr(v_value_1544_);
v___x_1575_ = lean_ptr_addr(v_fst_1555_);
v___x_1576_ = lean_usize_dec_eq(v___x_1574_, v___x_1575_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; 
lean_inc(v_declName_1542_);
lean_del_object(v___x_1568_);
lean_del_object(v___x_1563_);
lean_dec_ref_known(v_e_1426_, 4);
v___x_1577_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(v_declName_1542_, v_fst_1550_, v_fst_1555_, v_fst_1565_, v_nondep_1546_, v_snd_1566_, v_a_1429_, v_a_1430_, v_a_1561_);
return v___x_1577_;
}
else
{
size_t v___x_1578_; size_t v___x_1579_; uint8_t v___x_1580_; 
v___x_1578_ = lean_ptr_addr(v_body_1545_);
v___x_1579_ = lean_ptr_addr(v_fst_1565_);
v___x_1580_ = lean_usize_dec_eq(v___x_1578_, v___x_1579_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; 
lean_inc(v_declName_1542_);
lean_del_object(v___x_1568_);
lean_del_object(v___x_1563_);
lean_dec_ref_known(v_e_1426_, 4);
v___x_1581_ = l_Lean_Meta_Sym_Internal_mkLetS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__9(v_declName_1542_, v_fst_1550_, v_fst_1555_, v_fst_1565_, v_nondep_1546_, v_snd_1566_, v_a_1429_, v_a_1430_, v_a_1561_);
return v___x_1581_;
}
else
{
lean_object* v___x_1583_; 
lean_dec(v_fst_1565_);
lean_dec(v_fst_1555_);
lean_dec(v_fst_1550_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 0, v_e_1426_);
v___x_1583_ = v___x_1568_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_e_1426_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_snd_1566_);
v___x_1583_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
lean_object* v___x_1585_; 
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 0, v___x_1583_);
v___x_1585_ = v___x_1563_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1583_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_a_1561_);
v___x_1585_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
return v___x_1585_;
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
lean_dec(v_fst_1555_);
lean_dec(v_fst_1550_);
lean_dec_ref_known(v_e_1426_, 4);
return v___x_1559_;
}
}
else
{
lean_dec(v_fst_1550_);
lean_dec_ref_known(v_e_1426_, 4);
lean_dec(v_offset_1427_);
return v___x_1552_;
}
}
else
{
lean_dec_ref_known(v_e_1426_, 4);
lean_dec(v_offset_1427_);
return v___x_1547_;
}
}
case 10:
{
lean_object* v_data_1590_; lean_object* v_expr_1591_; lean_object* v___x_1592_; 
v_data_1590_ = lean_ctor_get(v_e_1426_, 0);
v_expr_1591_ = lean_ctor_get(v_e_1426_, 1);
lean_inc_ref(v_expr_1591_);
v___x_1592_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_expr_1591_, v_offset_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
if (lean_ptr_tag(v___x_1592_) == 0)
{
lean_object* v_a_1593_; lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1614_; 
v_a_1593_ = lean_ctor_get(v___x_1592_, 0);
v_a_1594_ = lean_ctor_get(v___x_1592_, 1);
v_isSharedCheck_1614_ = !lean_is_exclusive(v___x_1592_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1596_ = v___x_1592_;
v_isShared_1597_ = v_isSharedCheck_1614_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_inc(v_a_1593_);
lean_dec(v___x_1592_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1614_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v_fst_1598_; lean_object* v_snd_1599_; lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1613_; 
v_fst_1598_ = lean_ctor_get(v_a_1593_, 0);
v_snd_1599_ = lean_ctor_get(v_a_1593_, 1);
v_isSharedCheck_1613_ = !lean_is_exclusive(v_a_1593_);
if (v_isSharedCheck_1613_ == 0)
{
v___x_1601_ = v_a_1593_;
v_isShared_1602_ = v_isSharedCheck_1613_;
goto v_resetjp_1600_;
}
else
{
lean_inc(v_snd_1599_);
lean_inc(v_fst_1598_);
lean_dec(v_a_1593_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1613_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
size_t v___x_1603_; size_t v___x_1604_; uint8_t v___x_1605_; 
v___x_1603_ = lean_ptr_addr(v_expr_1591_);
v___x_1604_ = lean_ptr_addr(v_fst_1598_);
v___x_1605_ = lean_usize_dec_eq(v___x_1603_, v___x_1604_);
if (v___x_1605_ == 0)
{
lean_object* v___x_1606_; 
lean_inc(v_data_1590_);
lean_del_object(v___x_1601_);
lean_del_object(v___x_1596_);
lean_dec_ref_known(v_e_1426_, 2);
v___x_1606_ = l_Lean_Meta_Sym_Internal_mkMDataS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__10(v_data_1590_, v_fst_1598_, v_snd_1599_, v_a_1429_, v_a_1430_, v_a_1594_);
return v___x_1606_;
}
else
{
lean_object* v___x_1608_; 
lean_dec(v_fst_1598_);
if (v_isShared_1602_ == 0)
{
lean_ctor_set(v___x_1601_, 0, v_e_1426_);
v___x_1608_ = v___x_1601_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_e_1426_);
lean_ctor_set(v_reuseFailAlloc_1612_, 1, v_snd_1599_);
v___x_1608_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
lean_object* v___x_1610_; 
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 0, v___x_1608_);
v___x_1610_ = v___x_1596_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v___x_1608_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_a_1594_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_1426_, 2);
return v___x_1592_;
}
}
case 11:
{
lean_object* v_typeName_1615_; lean_object* v_idx_1616_; lean_object* v_struct_1617_; lean_object* v___x_1618_; 
v_typeName_1615_ = lean_ctor_get(v_e_1426_, 0);
v_idx_1616_ = lean_ctor_get(v_e_1426_, 1);
v_struct_1617_ = lean_ctor_get(v_e_1426_, 2);
lean_inc_ref(v_struct_1617_);
v___x_1618_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1420_, v___x_1421_, v___y_1422_, v_n_1423_, v_xs_1424_, v___x_1425_, v_struct_1617_, v_offset_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
if (lean_ptr_tag(v___x_1618_) == 0)
{
lean_object* v_a_1619_; lean_object* v_a_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1640_; 
v_a_1619_ = lean_ctor_get(v___x_1618_, 0);
v_a_1620_ = lean_ctor_get(v___x_1618_, 1);
v_isSharedCheck_1640_ = !lean_is_exclusive(v___x_1618_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1622_ = v___x_1618_;
v_isShared_1623_ = v_isSharedCheck_1640_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_a_1620_);
lean_inc(v_a_1619_);
lean_dec(v___x_1618_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1640_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v_fst_1624_; lean_object* v_snd_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1639_; 
v_fst_1624_ = lean_ctor_get(v_a_1619_, 0);
v_snd_1625_ = lean_ctor_get(v_a_1619_, 1);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_a_1619_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1627_ = v_a_1619_;
v_isShared_1628_ = v_isSharedCheck_1639_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_snd_1625_);
lean_inc(v_fst_1624_);
lean_dec(v_a_1619_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1639_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
size_t v___x_1629_; size_t v___x_1630_; uint8_t v___x_1631_; 
v___x_1629_ = lean_ptr_addr(v_struct_1617_);
v___x_1630_ = lean_ptr_addr(v_fst_1624_);
v___x_1631_ = lean_usize_dec_eq(v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; 
lean_inc(v_idx_1616_);
lean_inc(v_typeName_1615_);
lean_del_object(v___x_1627_);
lean_del_object(v___x_1622_);
lean_dec_ref_known(v_e_1426_, 3);
v___x_1632_ = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__11(v_typeName_1615_, v_idx_1616_, v_fst_1624_, v_snd_1625_, v_a_1429_, v_a_1430_, v_a_1620_);
return v___x_1632_;
}
else
{
lean_object* v___x_1634_; 
lean_dec(v_fst_1624_);
if (v_isShared_1628_ == 0)
{
lean_ctor_set(v___x_1627_, 0, v_e_1426_);
v___x_1634_ = v___x_1627_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_e_1426_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_snd_1625_);
v___x_1634_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
lean_object* v___x_1636_; 
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 0, v___x_1634_);
v___x_1636_ = v___x_1622_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1637_, 1, v_a_1620_);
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
}
}
else
{
lean_dec_ref_known(v_e_1426_, 3);
return v___x_1618_;
}
}
default: 
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
lean_dec(v_offset_1427_);
lean_dec_ref(v_e_1426_);
v___x_1641_ = lean_obj_once(&l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3, &l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3_once, _init_l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4___closed__3);
v___x_1642_ = l_panic___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__12(v___x_1641_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_);
return v___x_1642_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(lean_object* v_minIndex_1643_, lean_object* v___x_1644_, lean_object* v___y_1645_, lean_object* v_n_1646_, lean_object* v_xs_1647_, lean_object* v___x_1648_, lean_object* v_e_1649_, lean_object* v_offset_1650_, lean_object* v_a_1651_, uint8_t v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_){
_start:
{
lean_object* v_key_1655_; lean_object* v_a_1657_; lean_object* v___y_1671_; lean_object* v___y_1676_; lean_object* v___x_1681_; 
lean_inc(v_offset_1650_);
lean_inc_ref(v_e_1649_);
v_key_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_1655_, 0, v_e_1649_);
lean_ctor_set(v_key_1655_, 1, v_offset_1650_);
v___x_1681_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsRange_spec__4_spec__5_spec__8___redArg(v_a_1651_, v_key_1655_);
if (lean_obj_tag(v___x_1681_) == 1)
{
lean_object* v_val_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
lean_dec_ref_known(v_key_1655_, 2);
lean_dec(v_offset_1650_);
lean_dec_ref(v_e_1649_);
v_val_1682_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_val_1682_);
lean_dec_ref_known(v___x_1681_, 1);
v___x_1683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1683_, 0, v_val_1682_);
lean_ctor_set(v___x_1683_, 1, v_a_1651_);
v___x_1684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1684_, 0, v___x_1683_);
lean_ctor_set(v___x_1684_, 1, v_a_1654_);
return v___x_1684_;
}
else
{
lean_dec(v___x_1681_);
switch(lean_ptr_tag(v_e_1649_))
{
case 1:
{
lean_object* v_fvarId_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v_fvarId_1685_ = lean_ctor_get(v_e_1649_, 0);
v___x_1686_ = lean_unsigned_to_nat(0u);
v___x_1687_ = lean_unsigned_to_nat(1u);
v___x_1688_ = lean_nat_sub(v___y_1645_, v___x_1687_);
v___x_1689_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg(v_xs_1647_, v_fvarId_1685_, v___x_1686_, v___x_1688_);
if (lean_obj_tag(v___x_1689_) == 1)
{
lean_object* v_val_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
lean_dec_ref_known(v_e_1649_, 1);
v_val_1690_ = lean_ctor_get(v___x_1689_, 0);
lean_inc(v_val_1690_);
lean_dec_ref_known(v___x_1689_, 1);
v___x_1691_ = lean_nat_add(v_offset_1650_, v_val_1690_);
lean_dec(v_val_1690_);
lean_dec(v_offset_1650_);
v___x_1692_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___redArg(v___x_1691_, v_a_1654_);
if (lean_ptr_tag(v___x_1692_) == 0)
{
lean_object* v_a_1693_; lean_object* v_a_1694_; lean_object* v___x_1695_; 
v_a_1693_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_a_1693_);
v_a_1694_ = lean_ctor_get(v___x_1692_, 1);
lean_inc(v_a_1694_);
lean_dec_ref_known(v___x_1692_, 2);
v___x_1695_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_a_1693_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1694_);
return v___x_1695_;
}
else
{
lean_object* v_a_1696_; lean_object* v_a_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1704_; 
lean_dec_ref_known(v_key_1655_, 2);
lean_dec_ref(v_a_1651_);
v_a_1696_ = lean_ctor_get(v___x_1692_, 0);
v_a_1697_ = lean_ctor_get(v___x_1692_, 1);
v_isSharedCheck_1704_ = !lean_is_exclusive(v___x_1692_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1699_ = v___x_1692_;
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_a_1697_);
lean_inc(v_a_1696_);
lean_dec(v___x_1692_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1704_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1702_; 
if (v_isShared_1700_ == 0)
{
v___x_1702_ = v___x_1699_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_a_1696_);
lean_ctor_set(v_reuseFailAlloc_1703_, 1, v_a_1697_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
else
{
lean_object* v___x_1705_; 
lean_dec(v___x_1689_);
lean_dec(v_offset_1650_);
v___x_1705_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1705_;
}
}
case 9:
{
lean_object* v___x_1706_; 
lean_dec(v_offset_1650_);
v___x_1706_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1706_;
}
case 2:
{
lean_object* v___x_1707_; 
lean_dec(v_offset_1650_);
v___x_1707_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1707_;
}
case 0:
{
lean_object* v___x_1708_; 
lean_dec(v_offset_1650_);
v___x_1708_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1708_;
}
case 4:
{
lean_object* v___x_1709_; 
lean_dec(v_offset_1650_);
v___x_1709_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1709_;
}
case 3:
{
lean_object* v___x_1710_; 
lean_dec(v_offset_1650_);
v___x_1710_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1710_;
}
default: 
{
uint8_t v___x_1711_; 
v___x_1711_ = l_Lean_Expr_hasFVar(v_e_1649_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1712_; 
lean_dec(v_offset_1650_);
v___x_1712_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1712_;
}
else
{
lean_object* v___x_1713_; 
v___x_1713_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(v___x_1648_, v_e_1649_);
if (lean_obj_tag(v___x_1713_) == 1)
{
lean_object* v_val_1714_; 
v_val_1714_ = lean_ctor_get(v___x_1713_, 0);
lean_inc(v_val_1714_);
lean_dec_ref_known(v___x_1713_, 1);
if (!lean_is_scalar(v_val_1714_))
{
lean_object* v_val_1717_; 
v_val_1717_ = lean_ctor_get(v_val_1714_, 0);
lean_inc(v_val_1717_);
lean_dec_ref_known(v_val_1714_, 1);
v___y_1676_ = v_val_1717_;
goto v___jp_1675_;
}
else
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1716_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__3(v___x_1715_);
v___y_1676_ = v___x_1716_;
goto v___jp_1675_;
}
}
else
{
lean_dec(v___x_1713_);
v_a_1657_ = v_a_1654_;
goto v___jp_1656_;
}
}
}
}
}
v___jp_1656_:
{
switch(lean_ptr_tag(v_e_1649_))
{
case 9:
{
lean_object* v___x_1658_; 
lean_dec(v_offset_1650_);
v___x_1658_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1657_);
return v___x_1658_;
}
case 2:
{
lean_object* v___x_1659_; 
lean_dec(v_offset_1650_);
v___x_1659_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1657_);
return v___x_1659_;
}
case 0:
{
lean_object* v___x_1660_; 
lean_dec(v_offset_1650_);
v___x_1660_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1657_);
return v___x_1660_;
}
case 1:
{
lean_object* v___x_1661_; 
lean_dec(v_offset_1650_);
v___x_1661_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1657_);
return v___x_1661_;
}
case 4:
{
lean_object* v___x_1662_; 
lean_dec(v_offset_1650_);
v___x_1662_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1657_);
return v___x_1662_;
}
case 3:
{
lean_object* v___x_1663_; 
lean_dec(v_offset_1650_);
v___x_1663_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1657_);
return v___x_1663_;
}
default: 
{
lean_object* v___x_1664_; 
v___x_1664_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0(v_minIndex_1643_, v___x_1644_, v___y_1645_, v_n_1646_, v_xs_1647_, v___x_1648_, v_e_1649_, v_offset_1650_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1657_);
if (lean_ptr_tag(v___x_1664_) == 0)
{
lean_object* v_a_1665_; lean_object* v_a_1666_; lean_object* v_fst_1667_; lean_object* v_snd_1668_; lean_object* v___x_1669_; 
v_a_1665_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_a_1665_);
v_a_1666_ = lean_ctor_get(v___x_1664_, 1);
lean_inc(v_a_1666_);
lean_dec_ref_known(v___x_1664_, 2);
v_fst_1667_ = lean_ctor_get(v_a_1665_, 0);
lean_inc(v_fst_1667_);
v_snd_1668_ = lean_ctor_get(v_a_1665_, 1);
lean_inc(v_snd_1668_);
lean_dec(v_a_1665_);
v___x_1669_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_fst_1667_, v_snd_1668_, v_a_1652_, v_a_1653_, v_a_1666_);
return v___x_1669_;
}
else
{
lean_dec_ref_known(v_key_1655_, 2);
return v___x_1664_;
}
}
}
}
v___jp_1670_:
{
lean_object* v_maxIndex_1672_; uint8_t v___x_1673_; 
v_maxIndex_1672_ = l_Lean_LocalDecl_index(v___y_1671_);
lean_dec_ref(v___y_1671_);
v___x_1673_ = lean_nat_dec_lt(v_maxIndex_1672_, v_minIndex_1643_);
lean_dec(v_maxIndex_1672_);
if (v___x_1673_ == 0)
{
v_a_1657_ = v_a_1654_;
goto v___jp_1656_;
}
else
{
lean_object* v___x_1674_; 
lean_dec(v_offset_1650_);
v___x_1674_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_save(v_key_1655_, v_e_1649_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
return v___x_1674_;
}
}
v___jp_1675_:
{
lean_object* v___x_1677_; 
v___x_1677_ = lean_local_ctx_find(v___x_1644_, v___y_1676_);
lean_dec(v___y_1676_);
if (!lean_is_scalar(v___x_1677_))
{
lean_object* v_val_1680_; 
v_val_1680_ = lean_ctor_get(v___x_1677_, 0);
lean_inc(v_val_1680_);
lean_dec_ref_known(v___x_1677_, 1);
v___y_1671_ = v_val_1680_;
goto v___jp_1670_;
}
else
{
lean_object* v___x_1678_; lean_object* v___x_1679_; 
v___x_1678_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1679_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(v___x_1678_);
v___y_1671_ = v___x_1679_;
goto v___jp_1670_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0___boxed(lean_object* v_minIndex_1718_, lean_object* v___x_1719_, lean_object* v___y_1720_, lean_object* v_n_1721_, lean_object* v_xs_1722_, lean_object* v___x_1723_, lean_object* v_e_1724_, lean_object* v_offset_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_){
_start:
{
uint8_t v_a_boxed_1730_; lean_object* v_res_1731_; 
v_a_boxed_1730_ = lean_unbox(v_a_1727_);
v_res_1731_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visitChild___at___00__private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0_spec__0(v_minIndex_1718_, v___x_1719_, v___y_1720_, v_n_1721_, v_xs_1722_, v___x_1723_, v_e_1724_, v_offset_1725_, v_a_1726_, v_a_boxed_1730_, v_a_1728_, v_a_1729_);
lean_dec_ref(v_a_1728_);
lean_dec_ref(v___x_1723_);
lean_dec_ref(v_xs_1722_);
lean_dec(v_n_1721_);
lean_dec(v___y_1720_);
lean_dec_ref(v___x_1719_);
lean_dec(v_minIndex_1718_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0___boxed(lean_object* v_minIndex_1732_, lean_object* v___x_1733_, lean_object* v___y_1734_, lean_object* v_n_1735_, lean_object* v_xs_1736_, lean_object* v___x_1737_, lean_object* v_e_1738_, lean_object* v_offset_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
uint8_t v_a_boxed_1744_; lean_object* v_res_1745_; 
v_a_boxed_1744_ = lean_unbox(v_a_1741_);
v_res_1745_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0(v_minIndex_1732_, v___x_1733_, v___y_1734_, v_n_1735_, v_xs_1736_, v___x_1737_, v_e_1738_, v_offset_1739_, v_a_1740_, v_a_boxed_1744_, v_a_1742_, v_a_1743_);
lean_dec_ref(v_a_1742_);
lean_dec_ref(v___x_1737_);
lean_dec_ref(v_xs_1736_);
lean_dec(v_n_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___x_1733_);
lean_dec(v_minIndex_1732_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsPrefix___lam__0(lean_object* v_e_1746_, lean_object* v___x_1747_, lean_object* v_lctx_1748_, lean_object* v___y_1749_, lean_object* v_n_1750_, lean_object* v_xs_1751_, lean_object* v_maxFVar_1752_, uint8_t v_debug_1753_, lean_object* v___x_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
lean_object* v___y_1758_; lean_object* v___y_1788_; lean_object* v___y_1789_; lean_object* v___y_1794_; lean_object* v___y_1795_; lean_object* v___y_1801_; lean_object* v___x_1820_; 
v___x_1820_ = lean_local_ctx_find(v_lctx_1748_, v___x_1754_);
if (!lean_is_scalar(v___x_1820_))
{
lean_object* v_val_1823_; 
v_val_1823_ = lean_ctor_get(v___x_1820_, 0);
lean_inc(v_val_1823_);
lean_dec_ref_known(v___x_1820_, 1);
v___y_1801_ = v_val_1823_;
goto v___jp_1800_;
}
else
{
lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1821_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1822_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(v___x_1821_);
v___y_1801_ = v___x_1822_;
goto v___jp_1800_;
}
v___jp_1757_:
{
switch(lean_ptr_tag(v_e_1746_))
{
case 9:
{
lean_object* v___x_1759_; 
lean_dec(v___y_1758_);
lean_dec(v___x_1747_);
v___x_1759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1759_, 0, v_e_1746_);
lean_ctor_set(v___x_1759_, 1, v___y_1756_);
return v___x_1759_;
}
case 2:
{
lean_object* v___x_1760_; 
lean_dec(v___y_1758_);
lean_dec(v___x_1747_);
v___x_1760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1760_, 0, v_e_1746_);
lean_ctor_set(v___x_1760_, 1, v___y_1756_);
return v___x_1760_;
}
case 0:
{
lean_object* v___x_1761_; 
lean_dec(v___y_1758_);
lean_dec(v___x_1747_);
v___x_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1761_, 0, v_e_1746_);
lean_ctor_set(v___x_1761_, 1, v___y_1756_);
return v___x_1761_;
}
case 1:
{
lean_object* v___x_1762_; 
lean_dec(v___y_1758_);
lean_dec(v___x_1747_);
v___x_1762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1762_, 0, v_e_1746_);
lean_ctor_set(v___x_1762_, 1, v___y_1756_);
return v___x_1762_;
}
case 4:
{
lean_object* v___x_1763_; 
lean_dec(v___y_1758_);
lean_dec(v___x_1747_);
v___x_1763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1763_, 0, v_e_1746_);
lean_ctor_set(v___x_1763_, 1, v___y_1756_);
return v___x_1763_;
}
case 3:
{
lean_object* v___x_1764_; 
lean_dec(v___y_1758_);
lean_dec(v___x_1747_);
v___x_1764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1764_, 0, v_e_1746_);
lean_ctor_set(v___x_1764_, 1, v___y_1756_);
return v___x_1764_;
}
default: 
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1765_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___closed__2);
lean_inc(v___x_1747_);
v___x_1766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1747_);
lean_ctor_set(v___x_1766_, 1, v___x_1765_);
v___x_1767_ = l___private_Lean_Meta_Sym_ReplaceS_0__Lean_Meta_Sym_visit___at___00Lean_Meta_Sym_abstractFVarsPrefix_spec__0(v___y_1758_, v_lctx_1748_, v___y_1749_, v_n_1750_, v_xs_1751_, v_maxFVar_1752_, v_e_1746_, v___x_1747_, v___x_1766_, v_debug_1753_, v___y_1755_, v___y_1756_);
lean_dec(v___y_1758_);
if (lean_ptr_tag(v___x_1767_) == 0)
{
lean_object* v_a_1768_; lean_object* v_a_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1777_; 
v_a_1768_ = lean_ctor_get(v___x_1767_, 0);
v_a_1769_ = lean_ctor_get(v___x_1767_, 1);
v_isSharedCheck_1777_ = !lean_is_exclusive(v___x_1767_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1771_ = v___x_1767_;
v_isShared_1772_ = v_isSharedCheck_1777_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_a_1769_);
lean_inc(v_a_1768_);
lean_dec(v___x_1767_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1777_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v_fst_1773_; lean_object* v___x_1775_; 
v_fst_1773_ = lean_ctor_get(v_a_1768_, 0);
lean_inc(v_fst_1773_);
lean_dec(v_a_1768_);
if (v_isShared_1772_ == 0)
{
lean_ctor_set(v___x_1771_, 0, v_fst_1773_);
v___x_1775_ = v___x_1771_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v_fst_1773_);
lean_ctor_set(v_reuseFailAlloc_1776_, 1, v_a_1769_);
v___x_1775_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
return v___x_1775_;
}
}
}
else
{
lean_object* v_a_1778_; lean_object* v_a_1779_; lean_object* v___x_1781_; uint8_t v_isShared_1782_; uint8_t v_isSharedCheck_1786_; 
v_a_1778_ = lean_ctor_get(v___x_1767_, 0);
v_a_1779_ = lean_ctor_get(v___x_1767_, 1);
v_isSharedCheck_1786_ = !lean_is_exclusive(v___x_1767_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1781_ = v___x_1767_;
v_isShared_1782_ = v_isSharedCheck_1786_;
goto v_resetjp_1780_;
}
else
{
lean_inc(v_a_1779_);
lean_inc(v_a_1778_);
lean_dec(v___x_1767_);
v___x_1781_ = lean_box(0);
v_isShared_1782_ = v_isSharedCheck_1786_;
goto v_resetjp_1780_;
}
v_resetjp_1780_:
{
lean_object* v___x_1784_; 
if (v_isShared_1782_ == 0)
{
v___x_1784_ = v___x_1781_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_a_1778_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_a_1779_);
v___x_1784_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
return v___x_1784_;
}
}
}
}
}
}
v___jp_1787_:
{
lean_object* v_maxIndex_1790_; uint8_t v___x_1791_; 
v_maxIndex_1790_ = l_Lean_LocalDecl_index(v___y_1789_);
lean_dec_ref(v___y_1789_);
v___x_1791_ = lean_nat_dec_lt(v_maxIndex_1790_, v___y_1788_);
lean_dec(v_maxIndex_1790_);
if (v___x_1791_ == 0)
{
v___y_1758_ = v___y_1788_;
goto v___jp_1757_;
}
else
{
lean_object* v___x_1792_; 
lean_dec(v___y_1788_);
lean_dec(v___x_1747_);
v___x_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1792_, 0, v_e_1746_);
lean_ctor_set(v___x_1792_, 1, v___y_1756_);
return v___x_1792_;
}
}
v___jp_1793_:
{
lean_object* v___x_1796_; 
v___x_1796_ = lean_local_ctx_find(v_lctx_1748_, v___y_1795_);
lean_dec(v___y_1795_);
if (!lean_is_scalar(v___x_1796_))
{
lean_object* v_val_1799_; 
v_val_1799_ = lean_ctor_get(v___x_1796_, 0);
lean_inc(v_val_1799_);
lean_dec_ref_known(v___x_1796_, 1);
v___y_1788_ = v___y_1794_;
v___y_1789_ = v_val_1799_;
goto v___jp_1787_;
}
else
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1797_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1798_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__0(v___x_1797_);
v___y_1788_ = v___y_1794_;
v___y_1789_ = v___x_1798_;
goto v___jp_1787_;
}
}
v___jp_1800_:
{
switch(lean_ptr_tag(v_e_1746_))
{
case 1:
{
lean_object* v_fvarId_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; 
lean_dec_ref(v___y_1801_);
v_fvarId_1802_ = lean_ctor_get(v_e_1746_, 0);
v___x_1803_ = lean_unsigned_to_nat(1u);
v___x_1804_ = lean_nat_sub(v___y_1749_, v___x_1803_);
v___x_1805_ = l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsPrefix_go___redArg(v_xs_1751_, v_fvarId_1802_, v___x_1747_, v___x_1804_);
if (lean_obj_tag(v___x_1805_) == 1)
{
lean_object* v_val_1806_; lean_object* v___x_1807_; 
lean_dec_ref_known(v_e_1746_, 1);
v_val_1806_ = lean_ctor_get(v___x_1805_, 0);
lean_inc(v_val_1806_);
lean_dec_ref_known(v___x_1805_, 1);
v___x_1807_ = l_Lean_Meta_Sym_Internal_mkBVarS___at___00Lean_Meta_Sym_abstractFVarsRange_spec__1___redArg(v_val_1806_, v___y_1756_);
return v___x_1807_;
}
else
{
lean_object* v___x_1808_; 
lean_dec(v___x_1805_);
v___x_1808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1808_, 0, v_e_1746_);
lean_ctor_set(v___x_1808_, 1, v___y_1756_);
return v___x_1808_;
}
}
case 9:
{
lean_object* v___x_1809_; 
lean_dec_ref(v___y_1801_);
lean_dec(v___x_1747_);
v___x_1809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1809_, 0, v_e_1746_);
lean_ctor_set(v___x_1809_, 1, v___y_1756_);
return v___x_1809_;
}
case 2:
{
lean_object* v___x_1810_; 
lean_dec_ref(v___y_1801_);
lean_dec(v___x_1747_);
v___x_1810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1810_, 0, v_e_1746_);
lean_ctor_set(v___x_1810_, 1, v___y_1756_);
return v___x_1810_;
}
case 0:
{
lean_object* v___x_1811_; 
lean_dec_ref(v___y_1801_);
lean_dec(v___x_1747_);
v___x_1811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1811_, 0, v_e_1746_);
lean_ctor_set(v___x_1811_, 1, v___y_1756_);
return v___x_1811_;
}
case 4:
{
lean_object* v___x_1812_; 
lean_dec_ref(v___y_1801_);
lean_dec(v___x_1747_);
v___x_1812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1812_, 0, v_e_1746_);
lean_ctor_set(v___x_1812_, 1, v___y_1756_);
return v___x_1812_;
}
case 3:
{
lean_object* v___x_1813_; 
lean_dec_ref(v___y_1801_);
lean_dec(v___x_1747_);
v___x_1813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1813_, 0, v_e_1746_);
lean_ctor_set(v___x_1813_, 1, v___y_1756_);
return v___x_1813_;
}
default: 
{
lean_object* v_minIndex_1814_; lean_object* v___x_1815_; 
v_minIndex_1814_ = l_Lean_LocalDecl_index(v___y_1801_);
lean_dec_ref(v___y_1801_);
v___x_1815_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_abstractFVarsRange_spec__2___redArg(v_maxFVar_1752_, v_e_1746_);
if (lean_obj_tag(v___x_1815_) == 1)
{
lean_object* v_val_1816_; 
v_val_1816_ = lean_ctor_get(v___x_1815_, 0);
lean_inc(v_val_1816_);
lean_dec_ref_known(v___x_1815_, 1);
if (!lean_is_scalar(v_val_1816_))
{
lean_object* v_val_1819_; 
v_val_1819_ = lean_ctor_get(v_val_1816_, 0);
lean_inc(v_val_1819_);
lean_dec_ref_known(v_val_1816_, 1);
v___y_1794_ = v_minIndex_1814_;
v___y_1795_ = v_val_1819_;
goto v___jp_1793_;
}
else
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1817_ = lean_obj_once(&l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3, &l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Sym_AbstractS_0__Lean_Meta_Sym_abstractFVarsCore___lam__0___closed__3);
v___x_1818_ = l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__3(v___x_1817_);
v___y_1794_ = v_minIndex_1814_;
v___y_1795_ = v___x_1818_;
goto v___jp_1793_;
}
}
else
{
lean_dec(v___x_1815_);
v___y_1758_ = v_minIndex_1814_;
goto v___jp_1757_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsPrefix___lam__0___boxed(lean_object* v_e_1824_, lean_object* v___x_1825_, lean_object* v_lctx_1826_, lean_object* v___y_1827_, lean_object* v_n_1828_, lean_object* v_xs_1829_, lean_object* v_maxFVar_1830_, lean_object* v_debug_1831_, lean_object* v___x_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_){
_start:
{
uint8_t v_debug_boxed_1835_; lean_object* v_res_1836_; 
v_debug_boxed_1835_ = lean_unbox(v_debug_1831_);
v_res_1836_ = l_Lean_Meta_Sym_abstractFVarsPrefix___lam__0(v_e_1824_, v___x_1825_, v_lctx_1826_, v___y_1827_, v_n_1828_, v_xs_1829_, v_maxFVar_1830_, v_debug_boxed_1835_, v___x_1832_, v___y_1833_, v___y_1834_);
lean_dec_ref(v___y_1833_);
lean_dec(v___x_1832_);
lean_dec_ref(v_maxFVar_1830_);
lean_dec_ref(v_xs_1829_);
lean_dec(v_n_1828_);
lean_dec(v___y_1827_);
lean_dec_ref(v_lctx_1826_);
return v_res_1836_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_abstractFVarsPrefix(lean_object* v_e_1837_, lean_object* v_n_1838_, lean_object* v_xs_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_){
_start:
{
uint8_t v___x_1847_; 
v___x_1847_ = l_Lean_Expr_hasFVar(v_e_1837_);
if (v___x_1847_ == 0)
{
uint8_t v_tag_1848_; 
lean_dec_ref(v_xs_1839_);
lean_dec(v_n_1838_);
v_tag_1848_ = 0;
struct lean_results_1 _res = {v_e_1837_, v_tag_1848_};
return _res;
}
else
{
uint8_t v___x_1849_; lean_object* v___y_1851_; lean_object* v___x_1875_; uint8_t v___x_1876_; 
v___x_1849_ = 0;
v___x_1875_ = lean_array_get_size(v_xs_1839_);
v___x_1876_ = lean_nat_dec_le(v_n_1838_, v___x_1875_);
if (v___x_1876_ == 0)
{
v___y_1851_ = v___x_1875_;
goto v___jp_1850_;
}
else
{
lean_inc(v_n_1838_);
v___y_1851_ = v_n_1838_;
goto v___jp_1850_;
}
v___jp_1850_:
{
lean_object* v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = lean_unsigned_to_nat(0u);
v___x_1853_ = lean_nat_dec_lt(v___x_1852_, v___y_1851_);
if (v___x_1853_ == 0)
{
uint8_t v_tag_1854_; 
lean_dec(v___y_1851_);
lean_dec_ref(v_xs_1839_);
lean_dec(v_n_1838_);
v_tag_1854_ = 0;
struct lean_results_1 _res = {v_e_1837_, v_tag_1854_};
return _res;
}
else
{
lean_object* v_lctx_1855_; lean_object* v___x_1856_; lean_object* v_maxFVar_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; uint8_t v_debug_1861_; lean_object* v___x_1862_; lean_object* v___f_1863_; lean_object* v___x_1864_; lean_object* v_env_1865_; lean_object* v___x_1866_; lean_object* v___y_1867_; uint8_t v___y_1868_; 
v_lctx_1855_ = lean_ctor_get(v_a_1842_, 2);
v___x_1856_ = lean_st_ref_get(v_a_1841_);
v_maxFVar_1857_ = lean_ctor_get(v___x_1856_, 1);
lean_inc_ref(v_maxFVar_1857_);
lean_dec(v___x_1856_);
v___x_1858_ = lean_array_fget_borrowed(v_xs_1839_, v___x_1852_);
v___x_1859_ = l_Lean_Expr_fvarId_x21(v___x_1858_);
v___x_1860_ = lean_st_ref_get(v_a_1841_);
v_debug_1861_ = lean_ctor_get_uint8(v___x_1860_, sizeof(void*)*13);
lean_dec(v___x_1860_);
v___x_1862_ = lean_box(v_debug_1861_);
lean_inc_ref(v_lctx_1855_);
v___f_1863_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_abstractFVarsPrefix___lam__0___boxed), 11, 9);
lean_closure_set(v___f_1863_, 0, v_e_1837_);
lean_closure_set(v___f_1863_, 1, v___x_1852_);
lean_closure_set(v___f_1863_, 2, v_lctx_1855_);
lean_closure_set(v___f_1863_, 3, v___y_1851_);
lean_closure_set(v___f_1863_, 4, v_n_1838_);
lean_closure_set(v___f_1863_, 5, v_xs_1839_);
lean_closure_set(v___f_1863_, 6, v_maxFVar_1857_);
lean_closure_set(v___f_1863_, 7, v___x_1862_);
lean_closure_set(v___f_1863_, 8, v___x_1859_);
v___x_1864_ = lean_st_ref_get(v_a_1845_);
v_env_1865_ = lean_ctor_get(v___x_1864_, 0);
lean_inc_ref(v_env_1865_);
lean_dec(v___x_1864_);
v___x_1866_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1866_, 0, v_env_1865_);
lean_ctor_set_uint8(v___x_1866_, sizeof(void*)*1, v___x_1849_);
lean_ctor_set_uint8(v___x_1866_, sizeof(void*)*1 + 1, v___x_1849_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_runShareCommonM___redArg(v___f_1863_, v___x_1866_, v_a_1841_);
v___y_1867_ = _res.v0;
v___y_1868_ = _res.v1;
}
if (v___y_1868_ == 0)
{
if (lean_obj_tag(v___y_1867_) == 0)
{
lean_object* v___x_1869_; 
lean_dec_ref_known(v___y_1867_, 1);
v___x_1869_ = lean_obj_once(&l_Lean_Meta_Sym_abstractFVarsRange___closed__2, &l_Lean_Meta_Sym_abstractFVarsRange___closed__2_once, _init_l_Lean_Meta_Sym_abstractFVarsRange___closed__2);
return l_panic___at___00Lean_Meta_Sym_abstractFVarsRange_spec__5(v___x_1869_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_);
}
else
{
lean_object* v_a_1872_; uint8_t v_tag_1873_; 
v_a_1872_ = lean_ctor_get(v___y_1867_, 0);
lean_inc(v_a_1872_);
lean_dec_ref_known(v___y_1867_, 1);
v_tag_1873_ = 0;
struct lean_results_1 _res = {v_a_1872_, v_tag_1873_};
return _res;
}
}
else
{
uint8_t v_tag_1874_; 
v_tag_1874_ = 1;
struct lean_results_1 _res = {v___y_1867_, v_tag_1874_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVarsPrefix___boxed(lean_object* v_e_1877_, lean_object* v_n_1878_, lean_object* v_xs_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_){
_start:
{
lean_object* v_res_1887_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_abstractFVarsPrefix(v_e_1877_, v_n_1878_, v_xs_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
v_res_1887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1887_, 0, _res.v0);
}
lean_dec(v_a_1885_);
lean_dec_ref(v_a_1884_);
lean_dec(v_a_1883_);
lean_dec_ref(v_a_1882_);
lean_dec(v_a_1881_);
lean_dec_ref(v_a_1880_);
return v_res_1887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_abstractFVars(lean_object* v_e_1888_, lean_object* v_xs_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_){
_start:
{
lean_object* v___x_1897_; 
v___x_1897_ = lean_unsigned_to_nat(0u);
return l_Lean_Meta_Sym_abstractFVarsRange(v_e_1888_, v___x_1897_, v_xs_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_abstractFVars___boxed(lean_object* v_e_1900_, lean_object* v_xs_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_){
_start:
{
lean_object* v_res_1909_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_abstractFVars(v_e_1900_, v_xs_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_);
v_res_1909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1909_, 0, _res.v0);
}
lean_dec(v_a_1907_);
lean_dec_ref(v_a_1906_);
lean_dec(v_a_1905_);
lean_dec_ref(v_a_1904_);
lean_dec(v_a_1903_);
lean_dec_ref(v_a_1902_);
return v_res_1909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__0(lean_object* v_x_1910_, uint8_t v_bi_1911_, lean_object* v_t_1912_, lean_object* v_b_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_){
_start:
{
lean_object* v___y_1922_; lean_object* v___x_1926_; uint8_t v_debug_1927_; 
v___x_1926_ = lean_st_ref_get(v___y_1915_);
v_debug_1927_ = lean_ctor_get_uint8(v___x_1926_, sizeof(void*)*13);
lean_dec(v___x_1926_);
if (v_debug_1927_ == 0)
{
v___y_1922_ = v___y_1915_;
goto v___jp_1921_;
}
else
{
lean_object* v___y_1928_; uint8_t v___y_1929_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_1912_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_);
v___y_1928_ = _res.v0;
v___y_1929_ = _res.v1;
}
if (v___y_1929_ == 0)
{
lean_object* v___y_1930_; uint8_t v___y_1931_; 
lean_dec(v___y_1928_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
lean_dec(v___y_1930_);
v___y_1922_ = v___y_1915_;
goto v___jp_1921_;
}
else
{
uint8_t v_tag_1932_; 
lean_dec_ref(v_b_1913_);
lean_dec_ref(v_t_1912_);
lean_dec(v_x_1910_);
v_tag_1932_ = 1;
struct lean_results_1 _res = {v___y_1930_, v_tag_1932_};
return _res;
}
}
else
{
uint8_t v_tag_1933_; 
lean_dec_ref(v_b_1913_);
lean_dec_ref(v_t_1912_);
lean_dec(v_x_1910_);
v_tag_1933_ = 1;
struct lean_results_1 _res = {v___y_1928_, v_tag_1933_};
return _res;
}
}
v___jp_1921_:
{
lean_object* v___x_1923_; 
v___x_1923_ = l_Lean_Expr_lam___override(v_x_1910_, v_t_1912_, v_b_1913_, v_bi_1911_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1923_, v___y_1922_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__0___boxed(lean_object* v_x_1934_, lean_object* v_bi_1935_, lean_object* v_t_1936_, lean_object* v_b_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_){
_start:
{
uint8_t v_bi_boxed_1945_; lean_object* v_res_1946_; 
v_bi_boxed_1945_ = lean_unbox(v_bi_1935_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__0(v_x_1934_, v_bi_boxed_1945_, v_t_1936_, v_b_1937_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
v_res_1946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1946_, 0, _res.v0);
}
lean_dec(v___y_1943_);
lean_dec_ref(v___y_1942_);
lean_dec(v___y_1941_);
lean_dec_ref(v___y_1940_);
lean_dec(v___y_1939_);
lean_dec_ref(v___y_1938_);
return v_res_1946_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___redArg(lean_object* v_xs_1947_, lean_object* v_i_1948_, lean_object* v_a_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v_zero_1957_; uint8_t v_isZero_1958_; 
v_zero_1957_ = lean_unsigned_to_nat(0u);
v_isZero_1958_ = lean_nat_dec_eq(v_i_1948_, v_zero_1957_);
if (v_isZero_1958_ == 1)
{
uint8_t v_tag_1959_; 
lean_dec(v_i_1948_);
lean_dec_ref(v_xs_1947_);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v_a_1949_, v_tag_1959_};
return _res;
}
else
{
lean_object* v_one_1960_; lean_object* v_n_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___y_1964_; uint8_t v___y_1965_; 
v_one_1960_ = lean_unsigned_to_nat(1u);
v_n_1961_ = lean_nat_sub(v_i_1948_, v_one_1960_);
lean_dec(v_i_1948_);
v___x_1962_ = lean_array_fget_borrowed(v_xs_1947_, v_n_1961_);
v___x_1963_ = l_Lean_Expr_fvarId_x21(v___x_1962_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_1963_, v___y_1952_, v___y_1954_, v___y_1955_);
v___y_1964_ = _res.v0;
v___y_1965_ = _res.v1;
}
if (v___y_1965_ == 0)
{
lean_object* v___x_1966_; lean_object* v___y_1967_; uint8_t v___y_1968_; 
v___x_1966_ = l_Lean_LocalDecl_type(v___y_1964_);
lean_inc_ref(v_xs_1947_);
lean_inc(v_n_1961_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_abstractFVarsPrefix(v___x_1966_, v_n_1961_, v_xs_1947_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v___y_1967_ = _res.v0;
v___y_1968_ = _res.v1;
}
if (v___y_1968_ == 0)
{
lean_object* v___x_1969_; uint8_t v___x_1970_; lean_object* v___y_1971_; uint8_t v___y_1972_; 
v___x_1969_ = l_Lean_LocalDecl_userName(v___y_1964_);
v___x_1970_ = l_Lean_LocalDecl_binderInfo(v___y_1964_);
lean_dec(v___y_1964_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkLambdaS___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__0(v___x_1969_, v___x_1970_, v___y_1967_, v_a_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v___y_1971_ = _res.v0;
v___y_1972_ = _res.v1;
}
if (v___y_1972_ == 0)
{
v_i_1948_ = v_n_1961_;
v_a_1949_ = v___y_1971_;
goto _start;
}
else
{
lean_dec(v_n_1961_);
lean_dec_ref(v_xs_1947_);
struct lean_results_1 _res = {v___y_1971_, v___y_1972_};
return _res;
}
}
else
{
lean_dec(v___y_1964_);
lean_dec(v_n_1961_);
lean_dec_ref(v_a_1949_);
lean_dec_ref(v_xs_1947_);
struct lean_results_1 _res = {v___y_1967_, v___y_1968_};
return _res;
}
}
else
{
uint8_t v_tag_1975_; 
lean_dec(v_n_1961_);
lean_dec_ref(v_a_1949_);
lean_dec_ref(v_xs_1947_);
v_tag_1975_ = 1;
struct lean_results_1 _res = {v___y_1964_, v_tag_1975_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___redArg___boxed(lean_object* v_xs_1976_, lean_object* v_i_1977_, lean_object* v_a_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_){
_start:
{
lean_object* v_res_1986_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___redArg(v_xs_1976_, v_i_1977_, v_a_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_);
v_res_1986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1986_, 0, _res.v0);
}
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
lean_dec(v___y_1982_);
lean_dec_ref(v___y_1981_);
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1979_);
return v_res_1986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkLambdaFVarsS(lean_object* v_xs_1987_, lean_object* v_e_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v___x_1996_; lean_object* v___y_1997_; uint8_t v___y_1998_; 
v___x_1996_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_xs_1987_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_abstractFVarsRange(v_e_1988_, v___x_1996_, v_xs_1987_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_);
v___y_1997_ = _res.v0;
v___y_1998_ = _res.v1;
}
if (v___y_1998_ == 0)
{
lean_object* v___x_1999_; 
v___x_1999_ = lean_array_get_size(v_xs_1987_);
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___redArg(v_xs_1987_, v___x_1999_, v___y_1997_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_);
}
else
{
lean_dec_ref(v_xs_1987_);
struct lean_results_1 _res = {v___y_1997_, v___y_1998_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkLambdaFVarsS___boxed(lean_object* v_xs_2002_, lean_object* v_e_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_){
_start:
{
lean_object* v_res_2011_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkLambdaFVarsS(v_xs_2002_, v_e_2003_, v_a_2004_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_);
v_res_2011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2011_, 0, _res.v0);
}
lean_dec(v_a_2009_);
lean_dec_ref(v_a_2008_);
lean_dec(v_a_2007_);
lean_dec_ref(v_a_2006_);
lean_dec(v_a_2005_);
lean_dec_ref(v_a_2004_);
return v_res_2011_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1(lean_object* v_xs_2012_, lean_object* v_n_2013_, lean_object* v_i_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___redArg(v_xs_2012_, v_i_2014_, v_a_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1___boxed(lean_object* v_xs_2026_, lean_object* v_n_2027_, lean_object* v_i_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v_res_2038_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkLambdaFVarsS_spec__1(v_xs_2026_, v_n_2027_, v_i_2028_, v_a_2029_, v_a_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_);
v_res_2038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2038_, 0, _res.v0);
}
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
lean_dec(v_n_2027_);
return v_res_2038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_mkForallFVarsS_spec__0(lean_object* v_x_2039_, uint8_t v_bi_2040_, lean_object* v_t_2041_, lean_object* v_b_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_){
_start:
{
lean_object* v___y_2051_; lean_object* v___x_2055_; uint8_t v_debug_2056_; 
v___x_2055_ = lean_st_ref_get(v___y_2044_);
v_debug_2056_ = lean_ctor_get_uint8(v___x_2055_, sizeof(void*)*13);
lean_dec(v___x_2055_);
if (v_debug_2056_ == 0)
{
v___y_2051_ = v___y_2044_;
goto v___jp_2050_;
}
else
{
lean_object* v___y_2057_; uint8_t v___y_2058_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_t_2041_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_);
v___y_2057_ = _res.v0;
v___y_2058_ = _res.v1;
}
if (v___y_2058_ == 0)
{
lean_object* v___y_2059_; uint8_t v___y_2060_; 
lean_dec(v___y_2057_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_b_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_);
v___y_2059_ = _res.v0;
v___y_2060_ = _res.v1;
}
if (v___y_2060_ == 0)
{
lean_dec(v___y_2059_);
v___y_2051_ = v___y_2044_;
goto v___jp_2050_;
}
else
{
uint8_t v_tag_2061_; 
lean_dec_ref(v_b_2042_);
lean_dec_ref(v_t_2041_);
lean_dec(v_x_2039_);
v_tag_2061_ = 1;
struct lean_results_1 _res = {v___y_2059_, v_tag_2061_};
return _res;
}
}
else
{
uint8_t v_tag_2062_; 
lean_dec_ref(v_b_2042_);
lean_dec_ref(v_t_2041_);
lean_dec(v_x_2039_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_2057_, v_tag_2062_};
return _res;
}
}
v___jp_2050_:
{
lean_object* v___x_2052_; 
v___x_2052_ = l_Lean_Expr_forallE___override(v_x_2039_, v_t_2041_, v_b_2042_, v_bi_2040_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2052_, v___y_2051_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_mkForallFVarsS_spec__0___boxed(lean_object* v_x_2063_, lean_object* v_bi_2064_, lean_object* v_t_2065_, lean_object* v_b_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
uint8_t v_bi_boxed_2074_; lean_object* v_res_2075_; 
v_bi_boxed_2074_ = lean_unbox(v_bi_2064_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_mkForallFVarsS_spec__0(v_x_2063_, v_bi_boxed_2074_, v_t_2065_, v_b_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_);
v_res_2075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2075_, 0, _res.v0);
}
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
return v_res_2075_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___redArg(lean_object* v_xs_2076_, lean_object* v_i_2077_, lean_object* v_a_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_){
_start:
{
lean_object* v_zero_2086_; uint8_t v_isZero_2087_; 
v_zero_2086_ = lean_unsigned_to_nat(0u);
v_isZero_2087_ = lean_nat_dec_eq(v_i_2077_, v_zero_2086_);
if (v_isZero_2087_ == 1)
{
uint8_t v_tag_2088_; 
lean_dec(v_i_2077_);
lean_dec_ref(v_xs_2076_);
v_tag_2088_ = 0;
struct lean_results_1 _res = {v_a_2078_, v_tag_2088_};
return _res;
}
else
{
lean_object* v_one_2089_; lean_object* v_n_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; 
v_one_2089_ = lean_unsigned_to_nat(1u);
v_n_2090_ = lean_nat_sub(v_i_2077_, v_one_2089_);
lean_dec(v_i_2077_);
v___x_2091_ = lean_array_fget_borrowed(v_xs_2076_, v_n_2090_);
v___x_2092_ = l_Lean_Expr_fvarId_x21(v___x_2091_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_2092_, v___y_2081_, v___y_2083_, v___y_2084_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
if (v___y_2094_ == 0)
{
lean_object* v___x_2095_; lean_object* v___y_2096_; uint8_t v___y_2097_; 
v___x_2095_ = l_Lean_LocalDecl_type(v___y_2093_);
lean_inc_ref(v_xs_2076_);
lean_inc(v_n_2090_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_abstractFVarsPrefix(v___x_2095_, v_n_2090_, v_xs_2076_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_);
v___y_2096_ = _res.v0;
v___y_2097_ = _res.v1;
}
if (v___y_2097_ == 0)
{
lean_object* v___x_2098_; uint8_t v___x_2099_; lean_object* v___y_2100_; uint8_t v___y_2101_; 
v___x_2098_ = l_Lean_LocalDecl_userName(v___y_2093_);
v___x_2099_ = l_Lean_LocalDecl_binderInfo(v___y_2093_);
lean_dec(v___y_2093_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkForallS___at___00Lean_Meta_Sym_mkForallFVarsS_spec__0(v___x_2098_, v___x_2099_, v___y_2096_, v_a_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_);
v___y_2100_ = _res.v0;
v___y_2101_ = _res.v1;
}
if (v___y_2101_ == 0)
{
v_i_2077_ = v_n_2090_;
v_a_2078_ = v___y_2100_;
goto _start;
}
else
{
lean_dec(v_n_2090_);
lean_dec_ref(v_xs_2076_);
struct lean_results_1 _res = {v___y_2100_, v___y_2101_};
return _res;
}
}
else
{
lean_dec(v___y_2093_);
lean_dec(v_n_2090_);
lean_dec_ref(v_a_2078_);
lean_dec_ref(v_xs_2076_);
struct lean_results_1 _res = {v___y_2096_, v___y_2097_};
return _res;
}
}
else
{
uint8_t v_tag_2104_; 
lean_dec(v_n_2090_);
lean_dec_ref(v_a_2078_);
lean_dec_ref(v_xs_2076_);
v_tag_2104_ = 1;
struct lean_results_1 _res = {v___y_2093_, v_tag_2104_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___redArg___boxed(lean_object* v_xs_2105_, lean_object* v_i_2106_, lean_object* v_a_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
lean_object* v_res_2115_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___redArg(v_xs_2105_, v_i_2106_, v_a_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v_res_2115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2115_, 0, _res.v0);
}
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
lean_dec(v___y_2109_);
lean_dec_ref(v___y_2108_);
return v_res_2115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkForallFVarsS(lean_object* v_xs_2116_, lean_object* v_e_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_){
_start:
{
lean_object* v___x_2125_; lean_object* v___y_2126_; uint8_t v___y_2127_; 
v___x_2125_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_xs_2116_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_abstractFVarsRange(v_e_2117_, v___x_2125_, v_xs_2116_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_, v_a_2122_, v_a_2123_);
v___y_2126_ = _res.v0;
v___y_2127_ = _res.v1;
}
if (v___y_2127_ == 0)
{
lean_object* v___x_2128_; 
v___x_2128_ = lean_array_get_size(v_xs_2116_);
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___redArg(v_xs_2116_, v___x_2128_, v___y_2126_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_, v_a_2122_, v_a_2123_);
}
else
{
lean_dec_ref(v_xs_2116_);
struct lean_results_1 _res = {v___y_2126_, v___y_2127_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkForallFVarsS___boxed(lean_object* v_xs_2131_, lean_object* v_e_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v_res_2140_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkForallFVarsS(v_xs_2131_, v_e_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_);
v_res_2140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2140_, 0, _res.v0);
}
lean_dec(v_a_2138_);
lean_dec_ref(v_a_2137_);
lean_dec(v_a_2136_);
lean_dec_ref(v_a_2135_);
lean_dec(v_a_2134_);
lean_dec_ref(v_a_2133_);
return v_res_2140_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1(lean_object* v_xs_2141_, lean_object* v_n_2142_, lean_object* v_i_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___redArg(v_xs_2141_, v_i_2143_, v_a_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1___boxed(lean_object* v_xs_2155_, lean_object* v_n_2156_, lean_object* v_i_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
lean_object* v_res_2167_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_Sym_mkForallFVarsS_spec__1(v_xs_2155_, v_n_2156_, v_i_2157_, v_a_2158_, v_a_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v_res_2167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2167_, 0, _res.v0);
}
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v_n_2156_);
return v_res_2167_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ReplaceS(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ReplaceS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_AbstractS(builtin);
}
#ifdef __cplusplus
}
#endif
