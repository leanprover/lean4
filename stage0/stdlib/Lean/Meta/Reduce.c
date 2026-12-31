// Lean compiler output
// Module: Lean.Meta.Reduce
// Imports: public import Lean.Meta.FunInfo import Init.Data.Range.Polymorphic.Iterators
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
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isExplicit(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___redArg(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__5 = (const lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__4_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__5_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__6_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__1(uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__7 = (const lean_object*)&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__0(uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_reduce___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduce___closed__0;
static lean_once_cell_t l_Lean_Meta_reduce___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduce___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduce(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__1(lean_object* v_msg_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_unsigned_to_nat(0u);
v___x_3_ = lean_panic_fn_borrowed(v___x_2_, v_msg_1_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___lam__0(lean_object* v_k_4_, lean_object* v___y_5_, lean_object* v_b_6_, lean_object* v_c_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_){
_start:
{
lean_object* v___x_13_; 
lean_inc(v___y_11_);
lean_inc_ref(v___y_10_);
lean_inc(v___y_9_);
lean_inc_ref(v___y_8_);
lean_inc(v___y_5_);
v___x_13_ = lean_apply_8(v_k_4_, v_b_6_, v_c_7_, v___y_5_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_13_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_13_);
lean_dec_ref(v___x_13_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___lam__0___boxed(lean_object* v_k_14_, lean_object* v___y_15_, lean_object* v_b_16_, lean_object* v_c_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v_res_23_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___lam__0(v_k_14_, v___y_15_, v_b_16_, v_c_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_);
v_res_23_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_23_, 0, _res.v0);
}
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec(v___y_15_);
return v_res_23_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg(lean_object* v_e_24_, lean_object* v_k_25_, uint8_t v_cleanupAnnotations_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v___f_33_; uint8_t v___x_34_; uint8_t v___x_35_; lean_object* v___x_36_; lean_object* v___y_37_; uint8_t v___y_38_; 
lean_inc(v___y_27_);
v___f_33_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_33_, 0, v_k_25_);
lean_closure_set(v___f_33_, 1, v___y_27_);
v___x_34_ = 1;
v___x_35_ = 0;
v___x_36_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_24_, v___x_34_, v___x_35_, v___x_34_, v___x_35_, v___x_36_, v___f_33_, v_cleanupAnnotations_26_, v___y_28_, v___y_29_, v___y_30_, v___y_31_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
struct lean_results_1 _res = {v___y_37_, v___y_38_};
return _res;
}
else
{
uint8_t v_tag_39_; 
v_tag_39_ = 1;
struct lean_results_1 _res = {v___y_37_, v_tag_39_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___boxed(lean_object* v_e_40_, lean_object* v_k_41_, lean_object* v_cleanupAnnotations_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_49_; lean_object* v_res_50_; 
v_cleanupAnnotations_boxed_49_ = lean_unbox(v_cleanupAnnotations_42_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg(v_e_40_, v_k_41_, v_cleanupAnnotations_boxed_49_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
v_res_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_50_, 0, _res.v0);
}
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_43_);
return v_res_50_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3(lean_object* v_00_u03b1_51_, lean_object* v_e_52_, lean_object* v_k_53_, uint8_t v_cleanupAnnotations_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg(v_e_52_, v_k_53_, v_cleanupAnnotations_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___boxed(lean_object* v_00_u03b1_63_, lean_object* v_e_64_, lean_object* v_k_65_, lean_object* v_cleanupAnnotations_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_73_; lean_object* v_res_74_; 
v_cleanupAnnotations_boxed_73_ = lean_unbox(v_cleanupAnnotations_66_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3(v_00_u03b1_63_, v_e_64_, v_k_65_, v_cleanupAnnotations_boxed_73_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v___y_71_);
lean_dec_ref(v___y_70_);
lean_dec(v___y_69_);
lean_dec_ref(v___y_68_);
lean_dec(v___y_67_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___redArg(lean_object* v_type_75_, lean_object* v_k_76_, uint8_t v_cleanupAnnotations_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
lean_object* v___f_84_; uint8_t v___x_85_; lean_object* v___x_86_; lean_object* v___y_87_; uint8_t v___y_88_; 
lean_inc(v___y_78_);
v___f_84_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_84_, 0, v_k_76_);
lean_closure_set(v___f_84_, 1, v___y_78_);
v___x_85_ = 0;
v___x_86_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_85_, v___x_86_, v_type_75_, v___f_84_, v_cleanupAnnotations_77_, v___x_85_, v___y_79_, v___y_80_, v___y_81_, v___y_82_);
v___y_87_ = _res.v0;
v___y_88_ = _res.v1;
}
if (v___y_88_ == 0)
{
struct lean_results_1 _res = {v___y_87_, v___y_88_};
return _res;
}
else
{
uint8_t v_tag_89_; 
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_87_, v_tag_89_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___redArg___boxed(lean_object* v_type_90_, lean_object* v_k_91_, lean_object* v_cleanupAnnotations_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_99_; lean_object* v_res_100_; 
v_cleanupAnnotations_boxed_99_ = lean_unbox(v_cleanupAnnotations_92_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___redArg(v_type_90_, v_k_91_, v_cleanupAnnotations_boxed_99_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4(lean_object* v_00_u03b1_101_, lean_object* v_type_102_, lean_object* v_k_103_, uint8_t v_cleanupAnnotations_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___redArg(v_type_102_, v_k_103_, v_cleanupAnnotations_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___boxed(lean_object* v_00_u03b1_113_, lean_object* v_type_114_, lean_object* v_k_115_, lean_object* v_cleanupAnnotations_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_123_; lean_object* v_res_124_; 
v_cleanupAnnotations_boxed_123_ = lean_unbox(v_cleanupAnnotations_116_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4(v_00_u03b1_113_, v_type_114_, v_k_115_, v_cleanupAnnotations_boxed_123_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
lean_dec(v___y_121_);
lean_dec_ref(v___y_120_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v___y_117_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___redArg(lean_object* v_a_125_, lean_object* v_x_126_){
_start:
{
if (!lean_is_scalar(v_x_126_))
{
lean_object* v_key_128_; lean_object* v_value_129_; lean_object* v_tail_130_; uint8_t v___x_131_; 
v_key_128_ = lean_ctor_get(v_x_126_, 0);
v_value_129_ = lean_ctor_get(v_x_126_, 1);
v_tail_130_ = lean_ctor_get(v_x_126_, 2);
v___x_131_ = lean_expr_eqv(v_key_128_, v_a_125_);
if (v___x_131_ == 0)
{
v_x_126_ = v_tail_130_;
goto _start;
}
else
{
lean_object* v___x_133_; 
lean_inc(v_value_129_);
v___x_133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_133_, 0, v_value_129_);
return v___x_133_;
}
}
else
{
lean_object* v___x_127_; 
v___x_127_ = lean_box(0);
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_134_, lean_object* v_x_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___redArg(v_a_134_, v_x_135_);
lean_dec(v_x_135_);
lean_dec_ref(v_a_134_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___redArg(lean_object* v_m_137_, lean_object* v_a_138_){
_start:
{
lean_object* v_buckets_139_; lean_object* v___x_140_; uint64_t v___x_141_; uint64_t v___x_142_; uint64_t v___x_143_; uint64_t v_fold_144_; uint64_t v___x_145_; uint64_t v___x_146_; uint64_t v___x_147_; size_t v___x_148_; size_t v___x_149_; size_t v___x_150_; size_t v___x_151_; size_t v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v_buckets_139_ = lean_ctor_get(v_m_137_, 1);
v___x_140_ = lean_array_get_size(v_buckets_139_);
v___x_141_ = l_Lean_Expr_hash(v_a_138_);
v___x_142_ = 32ULL;
v___x_143_ = lean_uint64_shift_right(v___x_141_, v___x_142_);
v_fold_144_ = lean_uint64_xor(v___x_141_, v___x_143_);
v___x_145_ = 16ULL;
v___x_146_ = lean_uint64_shift_right(v_fold_144_, v___x_145_);
v___x_147_ = lean_uint64_xor(v_fold_144_, v___x_146_);
v___x_148_ = lean_uint64_to_usize(v___x_147_);
v___x_149_ = lean_usize_of_nat(v___x_140_);
v___x_150_ = ((size_t)1ULL);
v___x_151_ = lean_usize_sub(v___x_149_, v___x_150_);
v___x_152_ = lean_usize_land(v___x_148_, v___x_151_);
v___x_153_ = lean_array_uget_borrowed(v_buckets_139_, v___x_152_);
v___x_154_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___redArg(v_a_138_, v___x_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___redArg___boxed(lean_object* v_m_155_, lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___redArg(v_m_155_, v_a_156_);
lean_dec_ref(v_a_156_);
lean_dec_ref(v_m_155_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__11___redArg(lean_object* v_a_158_, lean_object* v_b_159_, lean_object* v_x_160_){
_start:
{
if (!lean_is_scalar(v_x_160_))
{
lean_object* v_key_161_; lean_object* v_value_162_; lean_object* v_tail_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_175_; 
v_key_161_ = lean_ctor_get(v_x_160_, 0);
v_value_162_ = lean_ctor_get(v_x_160_, 1);
v_tail_163_ = lean_ctor_get(v_x_160_, 2);
v_isSharedCheck_175_ = !lean_is_exclusive(v_x_160_);
if (v_isSharedCheck_175_ == 0)
{
v___x_165_ = v_x_160_;
v_isShared_166_ = v_isSharedCheck_175_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_tail_163_);
lean_inc(v_value_162_);
lean_inc(v_key_161_);
lean_dec(v_x_160_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_175_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
uint8_t v___x_167_; 
v___x_167_ = lean_expr_eqv(v_key_161_, v_a_158_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_170_; 
v___x_168_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__11___redArg(v_a_158_, v_b_159_, v_tail_163_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 2, v___x_168_);
v___x_170_ = v___x_165_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v_key_161_);
lean_ctor_set(v_reuseFailAlloc_171_, 1, v_value_162_);
lean_ctor_set(v_reuseFailAlloc_171_, 2, v___x_168_);
v___x_170_ = v_reuseFailAlloc_171_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
return v___x_170_;
}
}
else
{
lean_object* v___x_173_; 
lean_dec(v_value_162_);
lean_dec(v_key_161_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 1, v_b_159_);
lean_ctor_set(v___x_165_, 0, v_a_158_);
v___x_173_ = v___x_165_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_a_158_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_b_159_);
lean_ctor_set(v_reuseFailAlloc_174_, 2, v_tail_163_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
else
{
lean_dec(v_b_159_);
lean_dec_ref(v_a_158_);
return v_x_160_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___redArg(lean_object* v_a_176_, lean_object* v_x_177_){
_start:
{
if (!lean_is_scalar(v_x_177_))
{
lean_object* v_key_179_; lean_object* v_tail_180_; uint8_t v___x_181_; 
v_key_179_ = lean_ctor_get(v_x_177_, 0);
v_tail_180_ = lean_ctor_get(v_x_177_, 2);
v___x_181_ = lean_expr_eqv(v_key_179_, v_a_176_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___redArg___boxed(lean_object* v_a_183_, lean_object* v_x_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___redArg(v_a_183_, v_x_184_);
lean_dec(v_x_184_);
lean_dec_ref(v_a_183_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11_spec__12___redArg(lean_object* v_x_187_, lean_object* v_x_188_){
_start:
{
if (!lean_is_scalar(v_x_188_))
{
lean_object* v_key_189_; lean_object* v_value_190_; lean_object* v_tail_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_214_; 
v_key_189_ = lean_ctor_get(v_x_188_, 0);
v_value_190_ = lean_ctor_get(v_x_188_, 1);
v_tail_191_ = lean_ctor_get(v_x_188_, 2);
v_isSharedCheck_214_ = !lean_is_exclusive(v_x_188_);
if (v_isSharedCheck_214_ == 0)
{
v___x_193_ = v_x_188_;
v_isShared_194_ = v_isSharedCheck_214_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_tail_191_);
lean_inc(v_value_190_);
lean_inc(v_key_189_);
lean_dec(v_x_188_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_214_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; uint64_t v___x_196_; uint64_t v___x_197_; uint64_t v___x_198_; uint64_t v_fold_199_; uint64_t v___x_200_; uint64_t v___x_201_; uint64_t v___x_202_; size_t v___x_203_; size_t v___x_204_; size_t v___x_205_; size_t v___x_206_; size_t v___x_207_; lean_object* v___x_208_; lean_object* v___x_210_; 
v___x_195_ = lean_array_get_size(v_x_187_);
v___x_196_ = l_Lean_Expr_hash(v_key_189_);
v___x_197_ = 32ULL;
v___x_198_ = lean_uint64_shift_right(v___x_196_, v___x_197_);
v_fold_199_ = lean_uint64_xor(v___x_196_, v___x_198_);
v___x_200_ = 16ULL;
v___x_201_ = lean_uint64_shift_right(v_fold_199_, v___x_200_);
v___x_202_ = lean_uint64_xor(v_fold_199_, v___x_201_);
v___x_203_ = lean_uint64_to_usize(v___x_202_);
v___x_204_ = lean_usize_of_nat(v___x_195_);
v___x_205_ = ((size_t)1ULL);
v___x_206_ = lean_usize_sub(v___x_204_, v___x_205_);
v___x_207_ = lean_usize_land(v___x_203_, v___x_206_);
v___x_208_ = lean_array_uget_borrowed(v_x_187_, v___x_207_);
lean_inc(v___x_208_);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 2, v___x_208_);
v___x_210_ = v___x_193_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v_key_189_);
lean_ctor_set(v_reuseFailAlloc_213_, 1, v_value_190_);
lean_ctor_set(v_reuseFailAlloc_213_, 2, v___x_208_);
v___x_210_ = v_reuseFailAlloc_213_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_object* v___x_211_; 
v___x_211_ = lean_array_uset(v_x_187_, v___x_207_, v___x_210_);
v_x_187_ = v___x_211_;
v_x_188_ = v_tail_191_;
goto _start;
}
}
}
else
{
return v_x_187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11___redArg(lean_object* v_i_215_, lean_object* v_source_216_, lean_object* v_target_217_){
_start:
{
lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_218_ = lean_array_get_size(v_source_216_);
v___x_219_ = lean_nat_dec_lt(v_i_215_, v___x_218_);
if (v___x_219_ == 0)
{
lean_dec_ref(v_source_216_);
lean_dec(v_i_215_);
return v_target_217_;
}
else
{
lean_object* v_xs_220_; lean_object* v_es_221_; lean_object* v___x_222_; lean_object* v_source_223_; lean_object* v_target_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
v_xs_220_ = lean_ensure_exclusive_array(v_source_216_);
v_es_221_ = lean_array_fget_borrowed(v_xs_220_, v_i_215_);
v___x_222_ = lean_box(0);
v_source_223_ = lean_array_fset_exclusive_no_dec(v_xs_220_, v_i_215_, v___x_222_);
v_target_224_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11_spec__12___redArg(v_target_217_, v_es_221_);
v___x_225_ = lean_unsigned_to_nat(1u);
v___x_226_ = lean_nat_add(v_i_215_, v___x_225_);
lean_dec(v_i_215_);
v_i_215_ = v___x_226_;
v_source_216_ = v_source_223_;
v_target_217_ = v_target_224_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10___redArg(lean_object* v_data_228_){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v_nbuckets_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_229_ = lean_array_get_size(v_data_228_);
v___x_230_ = lean_unsigned_to_nat(2u);
v_nbuckets_231_ = lean_nat_mul(v___x_229_, v___x_230_);
v___x_232_ = lean_unsigned_to_nat(0u);
v___x_233_ = lean_box(0);
v___x_234_ = lean_mk_array(v_nbuckets_231_, v___x_233_);
v___x_235_ = lean_array_propagate_mark(v_data_228_, v___x_234_);
v___x_236_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11___redArg(v___x_232_, v_data_228_, v___x_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6___redArg(lean_object* v_m_237_, lean_object* v_a_238_, lean_object* v_b_239_){
_start:
{
lean_object* v_size_240_; lean_object* v_buckets_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_284_; 
v_size_240_ = lean_ctor_get(v_m_237_, 0);
v_buckets_241_ = lean_ctor_get(v_m_237_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v_m_237_);
if (v_isSharedCheck_284_ == 0)
{
v___x_243_ = v_m_237_;
v_isShared_244_ = v_isSharedCheck_284_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_buckets_241_);
lean_inc(v_size_240_);
lean_dec(v_m_237_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_284_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_245_; uint64_t v___x_246_; uint64_t v___x_247_; uint64_t v___x_248_; uint64_t v_fold_249_; uint64_t v___x_250_; uint64_t v___x_251_; uint64_t v___x_252_; size_t v___x_253_; size_t v___x_254_; size_t v___x_255_; size_t v___x_256_; size_t v___x_257_; lean_object* v_bkt_258_; uint8_t v___x_259_; 
v___x_245_ = lean_array_get_size(v_buckets_241_);
v___x_246_ = l_Lean_Expr_hash(v_a_238_);
v___x_247_ = 32ULL;
v___x_248_ = lean_uint64_shift_right(v___x_246_, v___x_247_);
v_fold_249_ = lean_uint64_xor(v___x_246_, v___x_248_);
v___x_250_ = 16ULL;
v___x_251_ = lean_uint64_shift_right(v_fold_249_, v___x_250_);
v___x_252_ = lean_uint64_xor(v_fold_249_, v___x_251_);
v___x_253_ = lean_uint64_to_usize(v___x_252_);
v___x_254_ = lean_usize_of_nat(v___x_245_);
v___x_255_ = ((size_t)1ULL);
v___x_256_ = lean_usize_sub(v___x_254_, v___x_255_);
v___x_257_ = lean_usize_land(v___x_253_, v___x_256_);
v_bkt_258_ = lean_array_uget_borrowed(v_buckets_241_, v___x_257_);
v___x_259_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___redArg(v_a_238_, v_bkt_258_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; lean_object* v_size_x27_261_; lean_object* v___x_262_; lean_object* v_buckets_x27_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_260_ = lean_unsigned_to_nat(1u);
v_size_x27_261_ = lean_nat_add(v_size_240_, v___x_260_);
lean_dec(v_size_240_);
lean_inc(v_bkt_258_);
v___x_262_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_262_, 0, v_a_238_);
lean_ctor_set(v___x_262_, 1, v_b_239_);
lean_ctor_set(v___x_262_, 2, v_bkt_258_);
v_buckets_x27_263_ = lean_array_uset(v_buckets_241_, v___x_257_, v___x_262_);
v___x_264_ = lean_unsigned_to_nat(4u);
v___x_265_ = lean_nat_mul(v_size_x27_261_, v___x_264_);
v___x_266_ = lean_unsigned_to_nat(3u);
v___x_267_ = lean_nat_div(v___x_265_, v___x_266_);
lean_dec(v___x_265_);
v___x_268_ = lean_array_get_size(v_buckets_x27_263_);
v___x_269_ = lean_nat_dec_le(v___x_267_, v___x_268_);
lean_dec(v___x_267_);
if (v___x_269_ == 0)
{
lean_object* v_val_270_; lean_object* v___x_272_; 
v_val_270_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10___redArg(v_buckets_x27_263_);
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 1, v_val_270_);
lean_ctor_set(v___x_243_, 0, v_size_x27_261_);
v___x_272_ = v___x_243_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_size_x27_261_);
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
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 1, v_buckets_x27_263_);
lean_ctor_set(v___x_243_, 0, v_size_x27_261_);
v___x_275_ = v___x_243_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_size_x27_261_);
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
lean_object* v___x_277_; lean_object* v_buckets_x27_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_282_; 
lean_inc(v_bkt_258_);
v___x_277_ = lean_box(0);
v_buckets_x27_278_ = lean_array_uset(v_buckets_241_, v___x_257_, v___x_277_);
v___x_279_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__11___redArg(v_a_238_, v_b_239_, v_bkt_258_);
v___x_280_ = lean_array_uset(v_buckets_x27_278_, v___x_257_, v___x_279_);
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 1, v___x_280_);
v___x_282_ = v___x_243_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_size_240_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___x_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = l_Lean_maxRecDepthErrorMessage;
v___x_291_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
return v___x_291_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_292_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__3);
v___x_293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
return v___x_293_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_294_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__4);
v___x_295_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__2));
v___x_296_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v___x_294_);
return v___x_296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg(lean_object* v_ref_297_){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v_tag_301_; 
v___x_299_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___closed__5);
v___x_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_300_, 0, v_ref_297_);
lean_ctor_set(v___x_300_, 1, v___x_299_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___x_300_, v_tag_301_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg___boxed(lean_object* v_ref_302_, lean_object* v___y_303_){
_start:
{
lean_object* v_res_304_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg(v_ref_302_);
v_res_304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_304_, 0, _res.v0);
}
return v_res_304_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_305_ = lean_box(0);
v___x_306_ = l_Lean_interruptExceptionId;
v___x_307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_306_);
lean_ctor_set(v___x_307_, 1, v___x_305_);
return v___x_307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg(){
_start:
{
lean_object* v___x_309_; uint8_t v_tag_310_; 
v___x_309_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___closed__0);
v_tag_310_ = 1;
struct lean_results_1 _res = {v___x_309_, v_tag_310_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg___boxed(lean_object* v___y_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg();
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___redArg(lean_object* v_x_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_){
_start:
{
lean_object* v___y_321_; uint8_t v___y_325_; uint16_t v___y_326_; lean_object* v___y_327_; uint8_t v___y_328_; lean_object* v___y_329_; uint8_t v___y_330_; lean_object* v___y_331_; lean_object* v_toCold_336_; lean_object* v_currRecDepth_337_; lean_object* v_ref_338_; uint16_t v_optionFlags_339_; uint8_t v_suppressElabErrors_340_; uint8_t v_checkDeprecated_341_; uint8_t v_isRecordingDeps_342_; lean_object* v_maxRecDepth_343_; lean_object* v_cancelTk_x3f_344_; 
v_toCold_336_ = lean_ctor_get(v___y_317_, 0);
v_currRecDepth_337_ = lean_ctor_get(v___y_317_, 1);
v_ref_338_ = lean_ctor_get(v___y_317_, 2);
v_optionFlags_339_ = lean_ctor_get_uint16(v___y_317_, sizeof(void*)*3);
v_suppressElabErrors_340_ = lean_ctor_get_uint8(v___y_317_, sizeof(void*)*3 + 2);
v_checkDeprecated_341_ = lean_ctor_get_uint8(v___y_317_, sizeof(void*)*3 + 3);
v_isRecordingDeps_342_ = lean_ctor_get_uint8(v___y_317_, sizeof(void*)*3 + 4);
v_maxRecDepth_343_ = lean_ctor_get(v_toCold_336_, 3);
v_cancelTk_x3f_344_ = lean_ctor_get(v_toCold_336_, 10);
if (lean_obj_tag(v_cancelTk_x3f_344_) == 1)
{
lean_object* v_val_350_; uint8_t v___x_351_; 
v_val_350_ = lean_ctor_get(v_cancelTk_x3f_344_, 0);
v___x_351_ = l_IO_CancelToken_isSet(v_val_350_);
if (v___x_351_ == 0)
{
goto v___jp_345_;
}
else
{
lean_object* v___y_352_; uint8_t v___y_353_; uint8_t v_tag_354_; 
lean_dec_ref(v_x_313_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg();
v___y_352_ = _res.v0;
v___y_353_ = _res.v1;
}
v_tag_354_ = 1;
struct lean_results_1 _res = {v___y_352_, v_tag_354_};
return _res;
}
}
else
{
goto v___jp_345_;
}
v___jp_320_:
{
if (lean_ptr_tag(v___y_321_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_321_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_321_);
lean_dec_ref(v___y_321_);
return _res;
}
else
{
lean_object* v_a_322_; uint8_t v_tag_323_; 
v_a_322_ = lean_ctor_get(v___y_321_, 0);
lean_inc(v_a_322_);
lean_dec_ref_known(v___y_321_, 1);
v_tag_323_ = 1;
struct lean_results_1 _res = {v_a_322_, v_tag_323_};
return _res;
}
}
v___jp_324_:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_332_ = lean_unsigned_to_nat(1u);
v___x_333_ = lean_nat_add(v___y_329_, v___x_332_);
lean_inc_ref(v___y_331_);
v___x_334_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_334_, 0, v___y_331_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
lean_ctor_set(v___x_334_, 2, v___y_327_);
lean_ctor_set_uint16(v___x_334_, sizeof(void*)*3, v___y_326_);
lean_ctor_set_uint8(v___x_334_, sizeof(void*)*3 + 2, v___y_325_);
lean_ctor_set_uint8(v___x_334_, sizeof(void*)*3 + 3, v___y_330_);
lean_ctor_set_uint8(v___x_334_, sizeof(void*)*3 + 4, v___y_328_);
lean_inc(v___y_318_);
lean_inc(v___y_316_);
lean_inc_ref(v___y_315_);
lean_inc(v___y_314_);
v___x_335_ = lean_apply_6(v_x_313_, v___y_314_, v___y_315_, v___y_316_, v___x_334_, v___y_318_, lean_box(0));
v___y_321_ = v___x_335_;
goto v___jp_320_;
}
v___jp_345_:
{
lean_object* v___x_346_; uint8_t v___x_347_; 
v___x_346_ = lean_unsigned_to_nat(0u);
v___x_347_ = lean_nat_dec_eq(v_maxRecDepth_343_, v___x_346_);
if (v___x_347_ == 0)
{
uint8_t v___x_348_; 
v___x_348_ = lean_nat_dec_eq(v_currRecDepth_337_, v_maxRecDepth_343_);
if (v___x_348_ == 0)
{
lean_inc(v_ref_338_);
v___y_325_ = v_suppressElabErrors_340_;
v___y_326_ = v_optionFlags_339_;
v___y_327_ = v_ref_338_;
v___y_328_ = v_isRecordingDeps_342_;
v___y_329_ = v_currRecDepth_337_;
v___y_330_ = v_checkDeprecated_341_;
v___y_331_ = v_toCold_336_;
goto v___jp_324_;
}
else
{
lean_object* v___x_349_; 
lean_dec_ref(v_x_313_);
lean_inc(v_ref_338_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg(v_ref_338_);
v___x_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_349_, 0, _res.v0);
}
v___y_321_ = v___x_349_;
goto v___jp_320_;
}
}
else
{
lean_inc(v_ref_338_);
v___y_325_ = v_suppressElabErrors_340_;
v___y_326_ = v_optionFlags_339_;
v___y_327_ = v_ref_338_;
v___y_328_ = v_isRecordingDeps_342_;
v___y_329_ = v_currRecDepth_337_;
v___y_330_ = v_checkDeprecated_341_;
v___y_331_ = v_toCold_336_;
goto v___jp_324_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___redArg___boxed(lean_object* v_x_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
lean_object* v_res_362_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___redArg(v_x_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_);
v_res_362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_362_, 0, _res.v0);
}
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
return v_res_362_;
}
}
static lean_object* _init_l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__3(void){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_366_ = ((lean_object*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__2));
v___x_367_ = lean_unsigned_to_nat(14u);
v___x_368_ = lean_unsigned_to_nat(22u);
v___x_369_ = ((lean_object*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__1));
v___x_370_ = ((lean_object*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__0));
v___x_371_ = l_mkPanicMessageWithDecl(v___x_370_, v___x_369_, v___x_368_, v___x_367_, v___x_366_);
return v___x_371_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___redArg(uint8_t v_explicitOnly_372_, uint8_t v_skipTypes_373_, uint8_t v_skipProofs_374_, lean_object* v_upperBound_375_, lean_object* v_a_376_, uint8_t v_a_377_, lean_object* v_a_378_, lean_object* v_b_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_a_387_; uint8_t v___x_403_; 
v___x_403_ = lean_nat_dec_lt(v_a_378_, v_upperBound_375_);
if (v___x_403_ == 0)
{
uint8_t v_tag_404_; 
lean_dec(v_a_378_);
v_tag_404_ = 0;
struct lean_results_1 _res = {v_b_379_, v_tag_404_};
return _res;
}
else
{
lean_object* v_paramInfo_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v_paramInfo_405_ = lean_ctor_get(v_a_376_, 0);
v___x_406_ = lean_array_get_size(v_paramInfo_405_);
v___x_407_ = lean_nat_dec_lt(v_a_378_, v___x_406_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_408_ = lean_array_get_size(v_b_379_);
v___x_409_ = lean_nat_dec_lt(v_a_378_, v___x_408_);
if (v___x_409_ == 0)
{
v_a_387_ = v_b_379_;
goto v___jp_386_;
}
else
{
lean_object* v_xs_410_; lean_object* v_v_411_; lean_object* v___x_412_; lean_object* v_xs_x27_413_; lean_object* v___y_414_; uint8_t v___y_415_; 
v_xs_410_ = lean_ensure_exclusive_array(v_b_379_);
v_v_411_ = lean_array_fget_borrowed(v_xs_410_, v_a_378_);
v___x_412_ = lean_box(0);
v_xs_x27_413_ = lean_array_fset_exclusive_no_dec(v_xs_410_, v_a_378_, v___x_412_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_372_, v_skipTypes_373_, v_skipProofs_374_, v_v_411_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
if (v___y_415_ == 0)
{
lean_object* v___x_416_; 
v___x_416_ = lean_array_fset(v_xs_x27_413_, v_a_378_, v___y_414_);
v_a_387_ = v___x_416_;
goto v___jp_386_;
}
else
{
uint8_t v_tag_417_; 
lean_dec_ref(v_xs_x27_413_);
lean_dec(v_a_378_);
v_tag_417_ = 1;
struct lean_results_1 _res = {v___y_414_, v_tag_417_};
return _res;
}
}
}
else
{
if (v_explicitOnly_372_ == 0)
{
goto v___jp_392_;
}
else
{
if (v_a_377_ == 0)
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = lean_array_fget_borrowed(v_paramInfo_405_, v_a_378_);
v___x_419_ = l_Lean_Meta_ParamInfo_isExplicit(v___x_418_);
if (v___x_419_ == 0)
{
v_a_387_ = v_b_379_;
goto v___jp_386_;
}
else
{
goto v___jp_392_;
}
}
else
{
goto v___jp_392_;
}
}
}
}
v___jp_386_:
{
lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_388_ = lean_unsigned_to_nat(1u);
v___x_389_ = lean_nat_add(v_a_378_, v___x_388_);
lean_dec(v_a_378_);
v_a_378_ = v___x_389_;
v_b_379_ = v_a_387_;
goto _start;
}
v___jp_392_:
{
lean_object* v___x_393_; uint8_t v___x_394_; 
v___x_393_ = lean_array_get_size(v_b_379_);
v___x_394_ = lean_nat_dec_lt(v_a_378_, v___x_393_);
if (v___x_394_ == 0)
{
v_a_387_ = v_b_379_;
goto v___jp_386_;
}
else
{
lean_object* v_xs_395_; lean_object* v_v_396_; lean_object* v___x_397_; lean_object* v_xs_x27_398_; lean_object* v___y_399_; uint8_t v___y_400_; 
v_xs_395_ = lean_ensure_exclusive_array(v_b_379_);
v_v_396_ = lean_array_fget_borrowed(v_xs_395_, v_a_378_);
v___x_397_ = lean_box(0);
v_xs_x27_398_ = lean_array_fset_exclusive_no_dec(v_xs_395_, v_a_378_, v___x_397_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_372_, v_skipTypes_373_, v_skipProofs_374_, v_v_396_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
if (v___y_400_ == 0)
{
lean_object* v___x_401_; 
v___x_401_ = lean_array_fset(v_xs_x27_398_, v_a_378_, v___y_399_);
v_a_387_ = v___x_401_;
goto v___jp_386_;
}
else
{
uint8_t v_tag_402_; 
lean_dec_ref(v_xs_x27_398_);
lean_dec(v_a_378_);
v_tag_402_ = 1;
struct lean_results_1 _res = {v___y_399_, v_tag_402_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__0___boxed(lean_object* v_explicitOnly_425_, lean_object* v_skipTypes_426_, lean_object* v_skipProofs_427_, lean_object* v_a_428_, lean_object* v___x_429_, lean_object* v_xs_430_, lean_object* v_b_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
uint8_t v_explicitOnly_boxed_438_; uint8_t v_skipTypes_boxed_439_; uint8_t v_skipProofs_boxed_440_; uint8_t v_a_13208__boxed_441_; uint8_t v___x_13209__boxed_442_; lean_object* v_res_443_; 
v_explicitOnly_boxed_438_ = lean_unbox(v_explicitOnly_425_);
v_skipTypes_boxed_439_ = lean_unbox(v_skipTypes_426_);
v_skipProofs_boxed_440_ = lean_unbox(v_skipProofs_427_);
v_a_13208__boxed_441_ = lean_unbox(v_a_428_);
v___x_13209__boxed_442_ = lean_unbox(v___x_429_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__0(v_explicitOnly_boxed_438_, v_skipTypes_boxed_439_, v_skipProofs_boxed_440_, v_a_13208__boxed_441_, v___x_13209__boxed_442_, v_xs_430_, v_b_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
lean_dec(v___y_436_);
lean_dec_ref(v___y_435_);
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v_xs_430_);
return v_res_443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__1(uint8_t v_explicitOnly_444_, uint8_t v_skipTypes_445_, uint8_t v_skipProofs_446_, uint8_t v_a_447_, uint8_t v___x_448_, lean_object* v_xs_449_, lean_object* v_b_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v___y_457_; uint8_t v___y_458_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_444_, v_skipTypes_445_, v_skipProofs_446_, v_b_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v___y_457_ = _res.v0;
v___y_458_ = _res.v1;
}
if (v___y_458_ == 0)
{
uint8_t v___x_459_; 
v___x_459_ = 1;
return l_Lean_Meta_mkForallFVars(v_xs_449_, v___y_457_, v_a_447_, v___x_448_, v___x_448_, v___x_459_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
}
else
{
struct lean_results_1 _res = {v___y_457_, v___y_458_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__1___boxed(lean_object* v_explicitOnly_462_, lean_object* v_skipTypes_463_, lean_object* v_skipProofs_464_, lean_object* v_a_465_, lean_object* v___x_466_, lean_object* v_xs_467_, lean_object* v_b_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
uint8_t v_explicitOnly_boxed_475_; uint8_t v_skipTypes_boxed_476_; uint8_t v_skipProofs_boxed_477_; uint8_t v_a_13221__boxed_478_; uint8_t v___x_13222__boxed_479_; lean_object* v_res_480_; 
v_explicitOnly_boxed_475_ = lean_unbox(v_explicitOnly_462_);
v_skipTypes_boxed_476_ = lean_unbox(v_skipTypes_463_);
v_skipProofs_boxed_477_ = lean_unbox(v_skipProofs_464_);
v_a_13221__boxed_478_ = lean_unbox(v_a_465_);
v___x_13222__boxed_479_ = lean_unbox(v___x_466_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__1(v_explicitOnly_boxed_475_, v_skipTypes_boxed_476_, v_skipProofs_boxed_477_, v_a_13221__boxed_478_, v___x_13222__boxed_479_, v_xs_467_, v_b_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
lean_dec(v___y_469_);
lean_dec_ref(v_xs_467_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2(lean_object* v___x_483_, uint8_t v_explicitOnly_484_, uint8_t v_skipTypes_485_, uint8_t v_skipProofs_486_, lean_object* v_e_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_){
_start:
{
lean_object* v___y_495_; lean_object* v___y_496_; lean_object* v___y_500_; lean_object* v___y_506_; lean_object* v___y_507_; uint8_t v___y_508_; lean_object* v___y_517_; lean_object* v___y_518_; uint8_t v___y_519_; lean_object* v___y_520_; uint8_t v___y_532_; uint8_t v_a_533_; 
if (v_skipTypes_485_ == 0)
{
goto v___jp_569_;
}
else
{
lean_object* v___y_577_; uint8_t v___y_578_; 
lean_inc_ref(v_e_487_);
{
struct lean_results_1 _res = l_Lean_Meta_isType(v_e_487_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
if (v___y_578_ == 0)
{
uint8_t v___x_579_; 
v___x_579_ = lean_unbox(v___y_577_);
lean_dec(v___y_577_);
if (v___x_579_ == 0)
{
goto v___jp_569_;
}
else
{
uint8_t v_tag_580_; 
v_tag_580_ = 0;
struct lean_results_1 _res = {v_e_487_, v_tag_580_};
return _res;
}
}
else
{
uint8_t v_tag_581_; 
lean_dec_ref(v_e_487_);
v_tag_581_ = 1;
struct lean_results_1 _res = {v___y_577_, v_tag_581_};
return _res;
}
}
v___jp_494_:
{
lean_object* v___x_497_; uint8_t v_tag_498_; 
v___x_497_ = l_Lean_mkAppN(v___y_495_, v___y_496_);
lean_dec_ref(v___y_496_);
v_tag_498_ = 0;
struct lean_results_1 _res = {v___x_497_, v_tag_498_};
return _res;
}
v___jp_499_:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v_tag_504_; 
v___x_501_ = lean_unsigned_to_nat(1u);
v___x_502_ = lean_nat_add(v___y_500_, v___x_501_);
lean_dec(v___y_500_);
v___x_503_ = l_Lean_mkRawNatLit(v___x_502_);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_503_, v_tag_504_};
return _res;
}
v___jp_505_:
{
if (v___y_508_ == 0)
{
v___y_495_ = v___y_506_;
v___y_496_ = v___y_507_;
goto v___jp_494_;
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_509_ = lean_unsigned_to_nat(0u);
v___x_510_ = lean_array_get_borrowed(v___x_483_, v___y_507_, v___x_509_);
v___x_511_ = l_Lean_Expr_isRawNatLit(v___x_510_);
if (v___x_511_ == 0)
{
v___y_495_ = v___y_506_;
v___y_496_ = v___y_507_;
goto v___jp_494_;
}
else
{
lean_object* v___x_512_; 
lean_inc(v___x_510_);
lean_dec_ref(v___y_507_);
lean_dec_ref(v___y_506_);
v___x_512_ = l_Lean_Expr_rawNatLit_x3f(v___x_510_);
if (!lean_is_scalar(v___x_512_))
{
lean_object* v_val_515_; 
v_val_515_ = lean_ctor_get(v___x_512_, 0);
lean_inc(v_val_515_);
lean_dec_ref_known(v___x_512_, 1);
v___y_500_ = v_val_515_;
goto v___jp_499_;
}
else
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_obj_once(&l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__3, &l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__3_once, _init_l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__3);
v___x_514_ = l_panic___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__1(v___x_513_);
v___y_500_ = v___x_514_;
goto v___jp_499_;
}
}
}
}
v___jp_516_:
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___y_523_; uint8_t v___y_524_; 
v___x_521_ = lean_array_get_size(v___y_520_);
v___x_522_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___redArg(v_explicitOnly_484_, v_skipTypes_485_, v_skipProofs_486_, v___x_521_, v___y_517_, v___y_519_, v___x_522_, v___y_520_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
lean_dec_ref(v___y_517_);
if (v___y_524_ == 0)
{
lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_525_ = ((lean_object*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__6));
v___x_526_ = l_Lean_Expr_isConstOf(v___y_518_, v___x_525_);
if (v___x_526_ == 0)
{
v___y_506_ = v___y_518_;
v___y_507_ = v___y_523_;
v___y_508_ = v___y_519_;
goto v___jp_505_;
}
else
{
lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_527_ = lean_array_get_size(v___y_523_);
v___x_528_ = lean_unsigned_to_nat(1u);
v___x_529_ = lean_nat_dec_eq(v___x_527_, v___x_528_);
v___y_506_ = v___y_518_;
v___y_507_ = v___y_523_;
v___y_508_ = v___x_529_;
goto v___jp_505_;
}
}
else
{
uint8_t v_tag_530_; 
lean_dec_ref(v___y_518_);
v_tag_530_ = 1;
struct lean_results_1 _res = {v___y_523_, v_tag_530_};
return _res;
}
}
v___jp_531_:
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___f_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___f_545_; lean_object* v___x_546_; 
v___x_534_ = lean_box(v_explicitOnly_484_);
v___x_535_ = lean_box(v_skipTypes_485_);
v___x_536_ = lean_box(v_skipProofs_486_);
v___x_537_ = lean_box(v_a_533_);
v___x_538_ = lean_box(v___y_532_);
v___f_539_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__0___boxed), 13, 5);
lean_closure_set(v___f_539_, 0, v___x_534_);
lean_closure_set(v___f_539_, 1, v___x_535_);
lean_closure_set(v___f_539_, 2, v___x_536_);
lean_closure_set(v___f_539_, 3, v___x_537_);
lean_closure_set(v___f_539_, 4, v___x_538_);
v___x_540_ = lean_box(v_explicitOnly_484_);
v___x_541_ = lean_box(v_skipTypes_485_);
v___x_542_ = lean_box(v_skipProofs_486_);
v___x_543_ = lean_box(v_a_533_);
v___x_544_ = lean_box(v___y_532_);
v___f_545_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__1___boxed), 13, 5);
lean_closure_set(v___f_545_, 0, v___x_540_);
lean_closure_set(v___f_545_, 1, v___x_541_);
lean_closure_set(v___f_545_, 2, v___x_542_);
lean_closure_set(v___f_545_, 3, v___x_543_);
lean_closure_set(v___f_545_, 4, v___x_544_);
v___x_546_ = lean_whnf(v_e_487_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
if (lean_ptr_tag(v___x_546_) == 0)
{
lean_object* v_a_547_; 
v_a_547_ = lean_ctor_get(v___x_546_, 0);
switch(lean_obj_tag(v_a_547_))
{
case 5:
{
lean_object* v___x_548_; lean_object* v___y_549_; uint8_t v___y_550_; 
lean_inc_ref(v_a_547_);
lean_dec_ref_known(v___x_546_, 1);
lean_dec_ref(v___f_545_);
lean_dec_ref(v___f_539_);
v___x_548_ = l_Lean_Expr_getAppFn(v_a_547_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_484_, v_skipTypes_485_, v_skipProofs_486_, v___x_548_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
if (v___y_550_ == 0)
{
lean_object* v___x_551_; lean_object* v___y_552_; uint8_t v___y_553_; 
v___x_551_ = l_Lean_Expr_getAppNumArgs(v_a_547_);
lean_inc(v___x_551_);
lean_inc(v___y_549_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v___y_549_, v___x_551_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
uint8_t v___x_554_; 
v___x_554_ = l_Lean_Expr_isApp(v_a_547_);
if (v___x_554_ == 0)
{
lean_object* v___x_555_; 
lean_dec(v___x_551_);
lean_dec_ref_known(v_a_547_, 2);
v___x_555_ = ((lean_object*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___closed__7));
v___y_517_ = v___y_552_;
v___y_518_ = v___y_549_;
v___y_519_ = v_a_533_;
v___y_520_ = v___x_555_;
goto v___jp_516_;
}
else
{
lean_object* v___x_556_; 
v___x_556_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_551_, v_a_547_);
lean_dec_ref_known(v_a_547_, 2);
lean_dec(v___x_551_);
v___y_517_ = v___y_552_;
v___y_518_ = v___y_549_;
v___y_519_ = v_a_533_;
v___y_520_ = v___x_556_;
goto v___jp_516_;
}
}
else
{
uint8_t v_tag_557_; 
lean_dec(v___x_551_);
lean_dec(v___y_549_);
lean_dec_ref_known(v_a_547_, 2);
v_tag_557_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_557_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_547_, 2);
struct lean_results_1 _res = {v___y_549_, v___y_550_};
return _res;
}
}
case 6:
{
lean_inc_ref(v_a_547_);
lean_dec_ref_known(v___x_546_, 1);
lean_dec_ref(v___f_545_);
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__3___redArg(v_a_547_, v___f_539_, v_a_533_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
}
case 7:
{
lean_inc_ref(v_a_547_);
lean_dec_ref_known(v___x_546_, 1);
lean_dec_ref(v___f_539_);
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__4___redArg(v_a_547_, v___f_545_, v_a_533_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
}
case 11:
{
lean_object* v_typeName_562_; lean_object* v_idx_563_; lean_object* v_struct_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
lean_inc_ref(v_a_547_);
lean_dec_ref_known(v___x_546_, 1);
lean_dec_ref(v___f_545_);
lean_dec_ref(v___f_539_);
v_typeName_562_ = lean_ctor_get(v_a_547_, 0);
lean_inc(v_typeName_562_);
v_idx_563_ = lean_ctor_get(v_a_547_, 1);
lean_inc(v_idx_563_);
v_struct_564_ = lean_ctor_get(v_a_547_, 2);
lean_inc_ref(v_struct_564_);
lean_dec_ref_known(v_a_547_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_484_, v_skipTypes_485_, v_skipProofs_486_, v_struct_564_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v___x_567_; uint8_t v_tag_568_; 
v___x_567_ = l_Lean_mkProj(v_typeName_562_, v_idx_563_, v___y_565_);
v_tag_568_ = 0;
struct lean_results_1 _res = {v___x_567_, v_tag_568_};
return _res;
}
else
{
lean_dec(v_idx_563_);
lean_dec(v_typeName_562_);
struct lean_results_1 _res = {v___y_565_, v___y_566_};
return _res;
}
}
default: 
{
lean_dec_ref(v___f_545_);
lean_dec_ref(v___f_539_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_546_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_546_);
lean_dec_ref(v___x_546_);
return _res;
}
}
}
else
{
lean_dec_ref(v___f_545_);
lean_dec_ref(v___f_539_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_546_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_546_);
lean_dec_ref(v___x_546_);
return _res;
}
}
v___jp_569_:
{
uint8_t v___x_570_; 
v___x_570_ = 1;
if (v_skipProofs_486_ == 0)
{
v___y_532_ = v___x_570_;
v_a_533_ = v_skipProofs_486_;
goto v___jp_531_;
}
else
{
lean_object* v___y_571_; uint8_t v___y_572_; 
lean_inc_ref(v_e_487_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_e_487_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
if (v___y_572_ == 0)
{
uint8_t v___x_573_; 
v___x_573_ = lean_unbox(v___y_571_);
if (v___x_573_ == 0)
{
uint8_t v___x_574_; 
v___x_574_ = lean_unbox(v___y_571_);
lean_dec(v___y_571_);
v___y_532_ = v___x_570_;
v_a_533_ = v___x_574_;
goto v___jp_531_;
}
else
{
uint8_t v_tag_575_; 
lean_dec(v___y_571_);
v_tag_575_ = 0;
struct lean_results_1 _res = {v_e_487_, v_tag_575_};
return _res;
}
}
else
{
uint8_t v_tag_576_; 
lean_dec_ref(v_e_487_);
v_tag_576_ = 1;
struct lean_results_1 _res = {v___y_571_, v_tag_576_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___boxed(lean_object* v___x_582_, lean_object* v_explicitOnly_583_, lean_object* v_skipTypes_584_, lean_object* v_skipProofs_585_, lean_object* v_e_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
uint8_t v_explicitOnly_boxed_593_; uint8_t v_skipTypes_boxed_594_; uint8_t v_skipProofs_boxed_595_; lean_object* v_res_596_; 
v_explicitOnly_boxed_593_ = lean_unbox(v_explicitOnly_583_);
v_skipTypes_boxed_594_ = lean_unbox(v_skipTypes_584_);
v_skipProofs_boxed_595_ = lean_unbox(v_skipProofs_585_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2(v___x_582_, v_explicitOnly_boxed_593_, v_skipTypes_boxed_594_, v_skipProofs_boxed_595_, v_e_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec(v___y_591_);
lean_dec_ref(v___y_590_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___x_582_);
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(uint8_t v_explicitOnly_597_, uint8_t v_skipTypes_598_, uint8_t v_skipProofs_599_, lean_object* v_e_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___f_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_607_ = l_Lean_instInhabitedExpr;
v___x_608_ = lean_box(v_explicitOnly_597_);
v___x_609_ = lean_box(v_skipTypes_598_);
v___x_610_ = lean_box(v_skipProofs_599_);
lean_inc_ref(v_e_600_);
v___f_611_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__2___boxed), 11, 5);
lean_closure_set(v___f_611_, 0, v___x_607_);
lean_closure_set(v___f_611_, 1, v___x_608_);
lean_closure_set(v___f_611_, 2, v___x_609_);
lean_closure_set(v___f_611_, 3, v___x_610_);
lean_closure_set(v___f_611_, 4, v_e_600_);
v___x_612_ = lean_st_ref_get(v_a_601_);
v___x_613_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___redArg(v___x_612_, v_e_600_);
lean_dec(v___x_612_);
if (!lean_is_scalar(v___x_613_))
{
lean_object* v_val_620_; uint8_t v_tag_621_; 
lean_dec_ref(v___f_611_);
lean_dec_ref(v_e_600_);
v_val_620_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_val_620_);
lean_dec_ref_known(v___x_613_, 1);
v_tag_621_ = 0;
struct lean_results_1 _res = {v_val_620_, v_tag_621_};
return _res;
}
else
{
lean_object* v___y_614_; uint8_t v___y_615_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___redArg(v___f_611_, v_a_601_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
v___y_614_ = _res.v0;
v___y_615_ = _res.v1;
}
if (v___y_615_ == 0)
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v_tag_619_; 
v___x_616_ = lean_st_ref_take(v_a_601_);
lean_inc(v___y_614_);
v___x_617_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6___redArg(v___x_616_, v_e_600_, v___y_614_);
v___x_618_ = lean_st_ref_put(v_a_601_, v___x_617_);
v_tag_619_ = 0;
struct lean_results_1 _res = {v___y_614_, v_tag_619_};
return _res;
}
else
{
lean_dec_ref(v_e_600_);
struct lean_results_1 _res = {v___y_614_, v___y_615_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___lam__0(uint8_t v_explicitOnly_622_, uint8_t v_skipTypes_623_, uint8_t v_skipProofs_624_, uint8_t v_a_625_, uint8_t v___x_626_, lean_object* v_xs_627_, lean_object* v_b_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
lean_object* v___y_635_; uint8_t v___y_636_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_622_, v_skipTypes_623_, v_skipProofs_624_, v_b_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
if (v___y_636_ == 0)
{
uint8_t v___x_637_; 
v___x_637_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_xs_627_, v___y_635_, v_a_625_, v___x_626_, v_a_625_, v___x_626_, v___x_637_, v___y_630_, v___y_631_, v___y_632_, v___y_633_);
}
else
{
struct lean_results_1 _res = {v___y_635_, v___y_636_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit___boxed(lean_object* v_explicitOnly_640_, lean_object* v_skipTypes_641_, lean_object* v_skipProofs_642_, lean_object* v_e_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
uint8_t v_explicitOnly_boxed_650_; uint8_t v_skipTypes_boxed_651_; uint8_t v_skipProofs_boxed_652_; lean_object* v_res_653_; 
v_explicitOnly_boxed_650_ = lean_unbox(v_explicitOnly_640_);
v_skipTypes_boxed_651_ = lean_unbox(v_skipTypes_641_);
v_skipProofs_boxed_652_ = lean_unbox(v_skipProofs_642_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_boxed_650_, v_skipTypes_boxed_651_, v_skipProofs_boxed_652_, v_e_643_, v_a_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_);
v_res_653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_653_, 0, _res.v0);
}
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_a_644_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___redArg___boxed(lean_object* v_explicitOnly_654_, lean_object* v_skipTypes_655_, lean_object* v_skipProofs_656_, lean_object* v_upperBound_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_b_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
uint8_t v_explicitOnly_boxed_668_; uint8_t v_skipTypes_boxed_669_; uint8_t v_skipProofs_boxed_670_; uint8_t v_a_13249__boxed_671_; lean_object* v_res_672_; 
v_explicitOnly_boxed_668_ = lean_unbox(v_explicitOnly_654_);
v_skipTypes_boxed_669_ = lean_unbox(v_skipTypes_655_);
v_skipProofs_boxed_670_ = lean_unbox(v_skipProofs_656_);
v_a_13249__boxed_671_ = lean_unbox(v_a_659_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___redArg(v_explicitOnly_boxed_668_, v_skipTypes_boxed_669_, v_skipProofs_boxed_670_, v_upperBound_657_, v_a_658_, v_a_13249__boxed_671_, v_a_660_, v_b_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_);
v_res_672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_672_, 0, _res.v0);
}
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v_a_658_);
lean_dec(v_upperBound_657_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0(lean_object* v_00_u03b2_673_, lean_object* v_m_674_, lean_object* v_a_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___redArg(v_m_674_, v_a_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0___boxed(lean_object* v_00_u03b2_677_, lean_object* v_m_678_, lean_object* v_a_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0(v_00_u03b2_677_, v_m_678_, v_a_679_);
lean_dec_ref(v_a_679_);
lean_dec_ref(v_m_678_);
return v_res_680_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2(uint8_t v_explicitOnly_681_, uint8_t v_skipTypes_682_, uint8_t v_skipProofs_683_, lean_object* v_upperBound_684_, lean_object* v_a_685_, uint8_t v_a_686_, lean_object* v_inst_687_, lean_object* v_R_688_, lean_object* v_a_689_, lean_object* v_b_690_, lean_object* v_c_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___redArg(v_explicitOnly_681_, v_skipTypes_682_, v_skipProofs_683_, v_upperBound_684_, v_a_685_, v_a_686_, v_a_689_, v_b_690_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2___boxed(lean_object** _args){
lean_object* v_explicitOnly_700_ = _args[0];
lean_object* v_skipTypes_701_ = _args[1];
lean_object* v_skipProofs_702_ = _args[2];
lean_object* v_upperBound_703_ = _args[3];
lean_object* v_a_704_ = _args[4];
lean_object* v_a_705_ = _args[5];
lean_object* v_inst_706_ = _args[6];
lean_object* v_R_707_ = _args[7];
lean_object* v_a_708_ = _args[8];
lean_object* v_b_709_ = _args[9];
lean_object* v_c_710_ = _args[10];
lean_object* v___y_711_ = _args[11];
lean_object* v___y_712_ = _args[12];
lean_object* v___y_713_ = _args[13];
lean_object* v___y_714_ = _args[14];
lean_object* v___y_715_ = _args[15];
lean_object* v___y_716_ = _args[16];
_start:
{
uint8_t v_explicitOnly_boxed_717_; uint8_t v_skipTypes_boxed_718_; uint8_t v_skipProofs_boxed_719_; uint8_t v_a_13640__boxed_720_; lean_object* v_res_721_; 
v_explicitOnly_boxed_717_ = lean_unbox(v_explicitOnly_700_);
v_skipTypes_boxed_718_ = lean_unbox(v_skipTypes_701_);
v_skipProofs_boxed_719_ = lean_unbox(v_skipProofs_702_);
v_a_13640__boxed_720_ = lean_unbox(v_a_705_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__2(v_explicitOnly_boxed_717_, v_skipTypes_boxed_718_, v_skipProofs_boxed_719_, v_upperBound_703_, v_a_704_, v_a_13640__boxed_720_, v_inst_706_, v_R_707_, v_a_708_, v_b_709_, v_c_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec(v___y_711_);
lean_dec_ref(v_a_704_);
lean_dec(v_upperBound_703_);
return v_res_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6(lean_object* v_00_u03b1_722_, lean_object* v_ref_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___redArg(v_ref_723_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6___boxed(lean_object* v_00_u03b1_729_, lean_object* v_ref_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__6(v_00_u03b1_729_, v_ref_730_, v___y_731_, v___y_732_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
return v_res_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7(lean_object* v_00_u03b1_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7___boxed(lean_object* v_00_u03b1_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
lean_object* v_res_745_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5_spec__7(v_00_u03b1_741_, v___y_742_, v___y_743_);
v_res_745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_745_, 0, _res.v0);
}
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
return v_res_745_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5(lean_object* v_00_u03b1_746_, lean_object* v_x_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___redArg(v_x_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5___boxed(lean_object* v_00_u03b1_756_, lean_object* v_x_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v_res_764_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__5(v_00_u03b1_756_, v_x_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
v_res_764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_764_, 0, _res.v0);
}
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
return v_res_764_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6(lean_object* v_00_u03b2_765_, lean_object* v_m_766_, lean_object* v_a_767_, lean_object* v_b_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6___redArg(v_m_766_, v_a_767_, v_b_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0(lean_object* v_00_u03b2_770_, lean_object* v_a_771_, lean_object* v_x_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___redArg(v_a_771_, v_x_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_774_, lean_object* v_a_775_, lean_object* v_x_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__0_spec__0(v_00_u03b2_774_, v_a_775_, v_x_776_);
lean_dec(v_x_776_);
lean_dec_ref(v_a_775_);
return v_res_777_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9(lean_object* v_00_u03b2_778_, lean_object* v_a_779_, lean_object* v_x_780_){
_start:
{
uint8_t v___x_781_; 
v___x_781_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___redArg(v_a_779_, v_x_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9___boxed(lean_object* v_00_u03b2_782_, lean_object* v_a_783_, lean_object* v_x_784_){
_start:
{
uint8_t v_res_785_; lean_object* v_r_786_; 
v_res_785_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__9(v_00_u03b2_782_, v_a_783_, v_x_784_);
lean_dec(v_x_784_);
lean_dec_ref(v_a_783_);
v_r_786_ = lean_box(v_res_785_);
return v_r_786_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10(lean_object* v_00_u03b2_787_, lean_object* v_data_788_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10___redArg(v_data_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__11(lean_object* v_00_u03b2_790_, lean_object* v_a_791_, lean_object* v_b_792_, lean_object* v_x_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__11___redArg(v_a_791_, v_b_792_, v_x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11(lean_object* v_00_u03b2_795_, lean_object* v_i_796_, lean_object* v_source_797_, lean_object* v_target_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11___redArg(v_i_796_, v_source_797_, v_target_798_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_800_, lean_object* v_x_801_, lean_object* v_x_802_){
_start:
{
lean_object* v___x_803_; 
v___x_803_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit_spec__6_spec__10_spec__11_spec__12___redArg(v_x_801_, v_x_802_);
return v___x_803_;
}
}
static lean_object* _init_l_Lean_Meta_reduce___closed__0(void){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_804_ = lean_box(0);
v___x_805_ = lean_unsigned_to_nat(16u);
v___x_806_ = lean_mk_array(v___x_805_, v___x_804_);
return v___x_806_;
}
}
static lean_object* _init_l_Lean_Meta_reduce___closed__1(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_807_ = lean_obj_once(&l_Lean_Meta_reduce___closed__0, &l_Lean_Meta_reduce___closed__0_once, _init_l_Lean_Meta_reduce___closed__0);
v___x_808_ = lean_unsigned_to_nat(0u);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
lean_ctor_set(v___x_809_, 1, v___x_807_);
return v___x_809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduce(lean_object* v_e_810_, uint8_t v_explicitOnly_811_, uint8_t v_skipTypes_812_, uint8_t v_skipProofs_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___y_821_; uint8_t v___y_822_; 
v___x_819_ = lean_obj_once(&l_Lean_Meta_reduce___closed__1, &l_Lean_Meta_reduce___closed__1_once, _init_l_Lean_Meta_reduce___closed__1);
v___x_820_ = lean_st_mk_ref(v___x_819_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Reduce_0__Lean_Meta_reduce_visit(v_explicitOnly_811_, v_skipTypes_812_, v_skipProofs_813_, v_e_810_, v___x_820_, v_a_814_, v_a_815_, v_a_816_, v_a_817_);
v___y_821_ = _res.v0;
v___y_822_ = _res.v1;
}
if (v___y_822_ == 0)
{
lean_object* v___x_823_; uint8_t v_tag_824_; 
v___x_823_ = lean_st_ref_get(v___x_820_);
lean_dec(v___x_820_);
lean_dec(v___x_823_);
v_tag_824_ = 0;
struct lean_results_1 _res = {v___y_821_, v_tag_824_};
return _res;
}
else
{
lean_dec(v___x_820_);
struct lean_results_1 _res = {v___y_821_, v___y_822_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduce___boxed(lean_object* v_e_825_, lean_object* v_explicitOnly_826_, lean_object* v_skipTypes_827_, lean_object* v_skipProofs_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
uint8_t v_explicitOnly_boxed_834_; uint8_t v_skipTypes_boxed_835_; uint8_t v_skipProofs_boxed_836_; lean_object* v_res_837_; 
v_explicitOnly_boxed_834_ = lean_unbox(v_explicitOnly_826_);
v_skipTypes_boxed_835_ = lean_unbox(v_skipTypes_827_);
v_skipProofs_boxed_836_ = lean_unbox(v_skipProofs_828_);
{
struct lean_results_1 _res = l_Lean_Meta_reduce(v_e_825_, v_explicitOnly_boxed_834_, v_skipTypes_boxed_835_, v_skipProofs_boxed_836_, v_a_829_, v_a_830_, v_a_831_, v_a_832_);
v_res_837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_837_, 0, _res.v0);
}
lean_dec(v_a_832_);
lean_dec_ref(v_a_831_);
lean_dec(v_a_830_);
lean_dec_ref(v_a_829_);
return v_res_837_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceAll(lean_object* v_e_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_){
_start:
{
uint8_t v___x_844_; 
v___x_844_ = 0;
return l_Lean_Meta_reduce(v_e_838_, v___x_844_, v___x_844_, v___x_844_, v_a_839_, v_a_840_, v_a_841_, v_a_842_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceAll___boxed(lean_object* v_e_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_){
_start:
{
lean_object* v_res_853_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceAll(v_e_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
lean_dec(v_a_851_);
lean_dec_ref(v_a_850_);
lean_dec(v_a_849_);
lean_dec_ref(v_a_848_);
return v_res_853_;
}
}
lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Reduce(builtin);
}
#ifdef __cplusplus
}
#endif
